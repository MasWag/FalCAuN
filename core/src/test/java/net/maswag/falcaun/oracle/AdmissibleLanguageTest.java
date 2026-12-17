package net.maswag.falcaun.oracle;

import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.Alphabets;
import net.automatalib.automaton.fsa.DFA;
import net.automatalib.automaton.fsa.impl.CompactDFA;
import net.automatalib.util.automaton.Automata;
import net.automatalib.util.automaton.fsa.DFAs;
import net.automatalib.word.Word;
import net.maswag.falcaun.PartialMealySUL;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import java.util.ArrayList;
import java.util.List;
import java.util.Set;

import static org.junit.jupiter.api.Assertions.*;

class AdmissibleLanguageTest {
    private static final Alphabet<String> ALPHABET = Alphabets.fromArray("a", "b", "c");

    private static Word<String> word(String... symbols) {
        return Word.fromSymbols(symbols);
    }

    /**
     * Returns all the words whose length is at most {@code maxLength}, in the order of their lengths.
     */
    static List<Word<String>> words(int maxLength) {
        List<Word<String>> result = new ArrayList<>(List.of(Word.epsilon()));
        for (int i = 0; result.get(i).length() < maxLength; i++) {
            for (String symbol : ALPHABET) {
                result.add(result.get(i).append(symbol));
            }
        }
        return result;
    }

    @Test
    void unrestricted() {
        AdmissibleLanguage<String> language = AdmissibleLanguage.unrestricted(ALPHABET);
        assertTrue(language.isUnrestricted(ALPHABET));
        for (Word<String> word : words(3)) {
            assertTrue(language.isAdmissible(word));
            assertSame(word, language.longestAdmissiblePrefix(word));
            assertEquals(Set.copyOf(ALPHABET), Set.copyOf(language.enabledInputs(word)));
        }
    }

    @Test
    void unrestrictedOverASmallerAlphabet() {
        AdmissibleLanguage<String> language = AdmissibleLanguage.unrestricted(List.of("a"));
        assertTrue(language.isAdmissible(word("a", "a")));
        assertTrue(language.isUnrestricted(List.of("a")));
        assertFalse(language.isUnrestricted(ALPHABET));
        assertFalse(language.isAdmissible(word("c")));
        assertEquals(word("a"), language.longestAdmissiblePrefix(word("a", "c", "a")));
    }

    @Test
    void lambda() {
        // No letter is repeated
        AdmissibleLanguage<String> language = prefix ->
                ALPHABET.stream().filter(a -> !prefix.asList().contains(a)).toList();
        assertFalse(language.isUnrestricted(ALPHABET));
        assertTrue(language.isAdmissible(Word.epsilon()));
        assertTrue(language.isAdmissible(word("b", "a", "c")));
        assertFalse(language.isAdmissible(word("b", "a", "b", "c")));
        assertEquals(word("b", "a"), language.longestAdmissiblePrefix(word("b", "a", "b", "c")));
        assertEquals(List.of("a", "c"), language.getLocalInputs(word("b")));
        assertTrue(language.enabledInputs(word("a", "b", "c")).isEmpty());
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    void partialAndCompleteDFA(boolean complete) {
        CompactDFA<String> dfa = PartialMealySUL.domain(PartialMealySUL.robot(ALPHABET), complete);
        AdmissibleLanguage<String> language = new DFAAdmissibleLanguage<>(dfa);
        assertFalse(language.isUnrestricted(ALPHABET));
        // A rejecting sink state is not an admissible continuation
        assertEquals(Set.of("a", "c"), Set.copyOf(language.enabledInputs(Word.epsilon())));
        assertEquals(Set.of("b"), Set.copyOf(language.enabledInputs(word("a"))));
        // No available continuation
        assertTrue(language.enabledInputs(word("a", "b", "c")).isEmpty());
        // Not admissible prefixes
        assertTrue(language.enabledInputs(word("b")).isEmpty());
        assertTrue(language.enabledInputs(word("b", "a")).isEmpty());
        assertEquals(word("a"), language.longestAdmissiblePrefix(word("a", "a", "b")));
        assertEquals(Word.epsilon(), language.longestAdmissiblePrefix(word("b", "a", "b")));

        // The same language by the other constructor and by the default methods
        DFA<?, String> view = dfa;
        AdmissibleLanguage<String> explicit = new DFAAdmissibleLanguage<>(view, ALPHABET);
        AdmissibleLanguage<String> defaults = language::enabledInputs;
        for (Word<String> word : words(5)) {
            assertEquals(dfa.accepts(word), language.isAdmissible(word), word.toString());
            for (AdmissibleLanguage<String> other : List.of(explicit, defaults)) {
                assertEquals(language.longestAdmissiblePrefix(word), other.longestAdmissiblePrefix(word));
                assertEquals(Set.copyOf(language.enabledInputs(word)), Set.copyOf(other.enabledInputs(word)));
            }
        }
    }

    @Test
    void unreachableStatesAreIgnored() {
        CompactDFA<String> dfa = PartialMealySUL.domain(PartialMealySUL.robot(ALPHABET), true);
        // An unreachable rejecting state with an accepting successor
        int unreachable = dfa.addState(false);
        dfa.addTransition(unreachable, "a", dfa.getInitialState());
        assertFalse(DFAs.isPrefixClosed(dfa, ALPHABET));
        assertTrue(new DFAAdmissibleLanguage<>(dfa).isAdmissible(word("a", "b")));
    }

    @Test
    void laterModificationsOfTheDFAAreIgnored() {
        CompactDFA<String> dfa = PartialMealySUL.domain(PartialMealySUL.robot(ALPHABET), false);
        AdmissibleLanguage<String> language = new DFAAdmissibleLanguage<>(dfa);
        dfa.addTransition(dfa.getInitialState(), "b", dfa.getInitialState());
        assertFalse(language.isAdmissible(word("b")));
    }

    @Test
    void unknownInputsAreNotAdmissible() {
        AdmissibleLanguage<String> language =
                new DFAAdmissibleLanguage<>(PartialMealySUL.domain(PartialMealySUL.robot(ALPHABET), false));
        assertEquals(word("a"), language.longestAdmissiblePrefix(word("a", "z", "b")));
        assertTrue(language.enabledInputs(word("z")).isEmpty());
    }

    @Test
    void nonPrefixClosedLanguage() {
        // { epsilon, aa }
        CompactDFA<String> dfa = new CompactDFA<>(ALPHABET);
        int q0 = dfa.addInitialState(true);
        int q1 = dfa.addState(false);
        int q2 = dfa.addState(true);
        dfa.addTransition(q0, "a", q1);
        dfa.addTransition(q1, "a", q2);
        assertThrows(IllegalArgumentException.class, () -> new DFAAdmissibleLanguage<>(dfa));
    }

    @Test
    void languageWithoutTheEmptyWord() {
        CompactDFA<String> empty = new CompactDFA<>(ALPHABET);
        assertThrows(IllegalArgumentException.class, () -> new DFAAdmissibleLanguage<>(empty));
        int q0 = empty.addInitialState(false);
        assertThrows(IllegalArgumentException.class, () -> new DFAAdmissibleLanguage<>(empty));
        // { a }
        empty.addTransition(q0, "a", empty.addState(true));
        assertThrows(IllegalArgumentException.class, () -> new DFAAdmissibleLanguage<>(empty));
    }

    @Test
    void languageOnlyWithTheEmptyWord() {
        CompactDFA<String> dfa = new CompactDFA<>(ALPHABET);
        dfa.addInitialState(true);
        AdmissibleLanguage<String> language = new DFAAdmissibleLanguage<>(dfa);
        assertTrue(language.isAdmissible(Word.epsilon()));
        assertTrue(language.enabledInputs(Word.epsilon()).isEmpty());
        assertEquals(Word.epsilon(), language.longestAdmissiblePrefix(word("a", "b")));
    }

    @Test
    void stateCoverOfTheDFAIsAdmissible() {
        CompactDFA<String> dfa = PartialMealySUL.domain(PartialMealySUL.robot(ALPHABET), false);
        AdmissibleLanguage<String> language = new DFAAdmissibleLanguage<>(dfa);
        assertTrue(Automata.stateCover(dfa, ALPHABET).stream().allMatch(language::isAdmissible));
    }
}
