package net.maswag.falcaun.oracle;

import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.Alphabets;
import net.automatalib.automaton.fsa.impl.CompactDFA;
import net.automatalib.automaton.transducer.impl.CompactMealy;
import net.automatalib.word.Word;
import net.maswag.falcaun.PartialMealySUL;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.EnumSource;
import org.junit.jupiter.params.provider.MethodSource;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.*;

class AdmissibleWordDecoderTest {
    private static final Alphabet<String> ALPHABET = Alphabets.fromArray("a", "b", "c");
    private static final Alphabet<String> AXBY = Alphabets.fromArray("a", "b", "x", "y");

    /**
     * The representations of the same language
     */
    enum Representation {
        PARTIAL_DFA, COMPLETE_DFA, RULE;

        AdmissibleLanguage<String> of(CompactMealy<String, Double> mealy) {
            AdmissibleLanguage<String> dfa = new DFAAdmissibleLanguage<>(PartialMealySUL.domain(mealy, this == COMPLETE_DFA));
            return this == RULE ? dfa::enabledInputs : dfa;
        }
    }

    private static Stream<Arguments> representationsAndModes() {
        return Arrays.stream(Representation.values()).flatMap(r -> Arrays.stream(LengthMode.values()).map(m -> Arguments.of(r, m)));
    }

    private static Word<String> word(String word) {
        return Word.fromSymbols(word.split(""));
    }

    /**
     * Constructs a partial Mealy machine such that the maximal defined words are the given ones.
     */
    static CompactMealy<String, Double> tree(Alphabet<String> alphabet, String... maximalWords) {
        CompactMealy<String, Double> mealy = new CompactMealy<>(alphabet);
        mealy.addInitialState();
        for (String maximal : maximalWords) {
            Integer state = mealy.getInitialState();
            for (String input : maximal.split("")) {
                if (mealy.getSuccessor(state, input) == null) {
                    mealy.addTransition(state, input, mealy.addState(), 1.0);
                }
                state = mealy.getSuccessor(state, input);
            }
        }
        return mealy;
    }

    /**
     * Returns the words that should be constructed, by the definition.
     */
    static Set<Word<String>> candidates(AdmissibleLanguage<String> language, List<Word<String>> words, int length, LengthMode mode) {
        return words.stream().filter(w -> !w.isEmpty() && language.isAdmissible(w))
                .filter(w -> w.length() == length
                        || (mode == LengthMode.BOUNDED && w.length() < length && language.enabledInputs(w).isEmpty()))
                .collect(Collectors.toSet());
    }

    private static List<List<Integer>> genes(int length, int... values) {
        List<List<Integer>> result = List.of(List.of());
        for (int i = 0; i < length; i++) {
            result = result.stream().flatMap(prefix -> Arrays.stream(values).mapToObj(value -> {
                List<Integer> extended = new ArrayList<>(prefix);
                extended.add(value);
                return extended;
            })).toList();
        }
        return result;
    }

    @ParameterizedTest
    @MethodSource("representationsAndModes")
    void theConstructedWordsAreExactlyTheCandidates(Representation representation, LengthMode mode) {
        // The robot has a branch (a, c), a forced input (b after a), and a dead end (after c)
        AdmissibleLanguage<String> language = representation.of(PartialMealySUL.robot(ALPHABET));
        AdmissibleWordDecoder decoder = new AdmissibleWordDecoder(language, ALPHABET, mode);
        assertFalse(decoder.isUnrestricted());
        for (int length = 1; length <= 5; length++) {
            Set<Word<String>> expected = candidates(language, AdmissibleLanguageTest.words(length), length, mode);
            assertFalse(expected.isEmpty());
            assertTrue(decoder.hasCandidate(length));
            assertEquals(expected.size() == 1, decoder.isForced(length));
            Set<Word<String>> decoded = new HashSet<>();
            for (List<Integer> genes : genes(length, 0, 1, 2)) {
                Word<String> word = decoder.decode(genes, length);
                decoded.add(word);
                assertEquals(word, decoder.decode(decoder.encode(word, length), length));
            }
            assertEquals(expected, decoded);
            // Any integer is a valid gene
            for (List<Integer> genes : genes(length, Integer.MIN_VALUE, -1, Integer.MAX_VALUE)) {
                assertTrue(expected.contains(decoder.decode(genes, length)));
            }
            Random random = new Random(0);
            Set<Word<String>> sampled = new HashSet<>();
            for (int i = 0; i < 300; i++) {
                sampled.add(decoder.sample(random, length));
            }
            assertEquals(expected, sampled);
        }
    }

    @ParameterizedTest
    @EnumSource(Representation.class)
    void exactLengthExcludesTheInputsToTheDeadEnds(Representation representation) {
        AdmissibleLanguage<String> language = representation.of(PartialMealySUL.robot(ALPHABET));
        AdmissibleWordDecoder exact = new AdmissibleWordDecoder(language, ALPHABET, LengthMode.EXACT);
        AdmissibleWordDecoder bounded = new AdmissibleWordDecoder(language, ALPHABET, LengthMode.BOUNDED);
        assertEquals(List.of("a"), exact.eligibleInputs(Word.epsilon(), 2));
        assertEquals(List.of("a", "c"), bounded.eligibleInputs(Word.epsilon(), 2));
        // The dead end is eligible as the last input
        assertEquals(List.of("a", "c"), exact.eligibleInputs(word("ab"), 3));
        assertEquals(List.of("a"), exact.eligibleInputs(word("ab"), 4));
        // The word ends at the given length
        assertEquals(List.of(), exact.eligibleInputs(word("ab"), 2));
        assertEquals(List.of(), bounded.eligibleInputs(word("ab"), 2));
    }

    @ParameterizedTest
    @MethodSource("representationsAndModes")
    void noWordWithoutCandidates(Representation representation, LengthMode mode) {
        AdmissibleWordDecoder axby = new AdmissibleWordDecoder(representation.of(tree(AXBY, "ax", "by")), AXBY, mode);
        CompactMealy<String, Double> empty = new CompactMealy<>(ALPHABET);
        empty.addInitialState();
        AdmissibleWordDecoder onlyEpsilon = new AdmissibleWordDecoder(representation.of(empty), ALPHABET, mode);
        List<Arguments> impossible = new ArrayList<>(List.of(Arguments.of(onlyEpsilon, 3), Arguments.of(axby, 0), Arguments.of(axby, -1)));
        if (mode == LengthMode.EXACT) {
            impossible.add(Arguments.of(axby, 3));
        } else {
            assertEquals(word("ax"), axby.decode(List.of(), 3));
        }
        for (Arguments arguments : impossible) {
            AdmissibleWordDecoder decoder = (AdmissibleWordDecoder) arguments.get()[0];
            int length = (Integer) arguments.get()[1];
            assertFalse(decoder.hasCandidate(length));
            assertFalse(decoder.isForced(length));
            assertNull(decoder.decode(List.of(0, 1, 2), length));
            assertNull(decoder.sample(new Random(0), length));
        }
    }

    @ParameterizedTest
    @MethodSource("representationsAndModes")
    void replacementChangesTheFollowingInputs(Representation representation, LengthMode mode) {
        AdmissibleWordDecoder decoder = new AdmissibleWordDecoder(representation.of(tree(AXBY, "ax", "by")), AXBY, mode);
        assertEquals(word("by"), decoder.replace(word("ax"), 0, "b", 2));
        assertEquals(word("ax"), decoder.replace(word("by"), 0, "a", 2));
        assertEquals(List.of(1, 0), decoder.encode(word("by"), 2));
        assertThrows(IllegalArgumentException.class, () -> decoder.encode(word("ay"), 2));
    }

    @Test
    void replacementKeepsTheIndicesOfTheFollowingInputs() {
        // After "a", "c" is the second of two inputs. After "b", it is the third of three inputs.
        AdmissibleWordDecoder decoder = new AdmissibleWordDecoder(
                Representation.RULE.of(tree(ALPHABET, "aba", "aca", "acb", "ba", "bb", "bca", "c")), ALPHABET, LengthMode.BOUNDED);
        assertEquals(word("bb"), decoder.replace(word("aca"), 0, "b", 3));
        assertEquals(word("aba"), decoder.replace(word("ba"), 0, "a", 3));
        // The index is wrapped
        assertEquals(word("aba"), decoder.replace(word("bca"), 0, "a", 3));
        // The word becomes shorter or longer. The missing indices are 0.
        assertEquals(word("c"), decoder.replace(word("acb"), 0, "c", 3));
        assertEquals(word("aba"), decoder.replace(word("c"), 0, "a", 3));
    }

    @Test
    void unrestrictedReplacementChangesOneInput() {
        for (LengthMode mode : LengthMode.values()) {
            AdmissibleWordDecoder decoder = new AdmissibleWordDecoder(AdmissibleLanguage.unrestricted(ALPHABET), ALPHABET, mode);
            assertTrue(decoder.isUnrestricted());
            assertEquals(word("aca"), decoder.replace(word("aba"), 1, "c", 3));
            // The genes are the indices in the alphabet, and the random numbers are drawn as indices in the alphabet
            assertEquals(word("cab"), decoder.decode(List.of(2, 0, 1), 3));
            Random expected = new Random(1);
            Word<String> sampled = decoder.sample(new Random(1), 10);
            sampled.forEach(input -> assertEquals(ALPHABET.getSymbol(expected.nextInt(3)), input));
            assertEquals(10, sampled.length());
        }
    }

    @Test
    void onlyTheConfiguredInputsAreChosenInTheirOrder() {
        // The order of the enabled inputs is not the order of the configured inputs
        AdmissibleLanguage<String> language = prefix -> List.of("c", "z", "b", "a");
        AdmissibleWordDecoder decoder = new AdmissibleWordDecoder(language, List.of("b", "c"), LengthMode.EXACT);
        assertEquals(List.of("b", "c"), decoder.eligibleInputs(Word.epsilon(), 2));
        assertEquals(word("cb"), decoder.decode(List.of(1, 0), 2));
    }

    @ParameterizedTest
    @EnumSource(Representation.class)
    void longExactWords(Representation representation) {
        CompactMealy<String, Double> mealy = new CompactMealy<>(ALPHABET);
        int state = mealy.addInitialState();
        mealy.addTransition(state, "a", state, 1.0);
        // A dead end at each step
        mealy.addTransition(state, "b", mealy.addState(), 1.0);
        // The rule is slower because its states are the prefixes
        int length = representation == Representation.RULE ? 4_096 : 100_000;
        AdmissibleWordDecoder decoder = new AdmissibleWordDecoder(representation.of(mealy), ALPHABET, LengthMode.EXACT);
        assertTrue(decoder.hasCandidate(length));
        Word<String> word = decoder.decode(List.of(), length);
        assertEquals(length, word.length());
        assertEquals(Set.of("a"), Set.copyOf(word.asList()));
    }

    @Test
    void lookaheadIsCached() {
        AtomicInteger calls = new AtomicInteger();
        // Every word is admissible, but the decoder does not know it
        AdmissibleLanguage<String> rule = prefix -> {
            calls.incrementAndGet();
            return ALPHABET;
        };
        AdmissibleWordDecoder decoder = new AdmissibleWordDecoder(rule, ALPHABET, LengthMode.EXACT);
        Word<String> word = decoder.sample(new Random(0), 30);
        assertEquals(30, word.length());
        assertTrue(calls.get() < 5_000, "The lookahead visited " + calls + " prefixes");
        calls.set(0);
        decoder.encode(word, 30);
        assertEquals(0, calls.get());

        // Without the lookahead, the rule is called only for the visited prefixes
        AdmissibleWordDecoder bounded = new AdmissibleWordDecoder(rule, ALPHABET, LengthMode.BOUNDED);
        assertEquals(30, bounded.sample(new Random(0), 30).length());
        assertEquals(30, calls.get());

        // The number of the prefixes is exponential, but the number of the states of the DFA is not
        CompactDFA<String> dfa = PartialMealySUL.domain(PartialMealySUL.robot(ALPHABET), true);
        AdmissibleWordDecoder states = new AdmissibleWordDecoder(new DFAAdmissibleLanguage<>(dfa), ALPHABET, LengthMode.EXACT);
        assertEquals(1000, states.sample(new Random(0), 1000).length());
    }
}
