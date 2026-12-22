package net.maswag.falcaun.oracle;

import de.learnlib.mapper.MappedSUL;
import de.learnlib.oracle.PropertyOracle;
import de.learnlib.query.DefaultQuery;
import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.Alphabets;
import net.automatalib.automaton.transducer.impl.CompactMealy;
import net.automatalib.word.Word;
import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import net.maswag.falcaun.PartialMealySUL;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.TemporalLogic;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.EnumSource;
import org.junit.jupiter.params.provider.MethodSource;
import org.mockito.AdditionalAnswers;
import org.mockito.Mockito;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import static net.maswag.falcaun.abstraction.SignalDiscretizer.UNDEFINED_OUTPUT;
import static org.junit.jupiter.api.Assertions.*;

/**
 * Tests that the equivalence oracles construct, prefetch, and evaluate only nonempty admissible words.
 */
@Timeout(60)
class AdmissibleEQOracleTest {
    private static final int LENGTH = 5;
    private static final int TESTS = 120;
    private static final Alphabet<String> ALPHABET = Alphabets.fromArray("a", "b", "c");
    private static final InputMapper INPUT_MAPPER = new ScalarInputMapper(0.0, 1.0, 2.0);
    private static final List<Map<Character, Double>> OUTPUT_MAPPER =
            Collections.singletonList(Map.of('a', 1.5, 'b', 3.5));
    private static final List<Character> LARGEST = Collections.singletonList('c');
    private static final NumericSULMapper MAPPER =
            new NumericSULMapper(INPUT_MAPPER, LARGEST, OUTPUT_MAPPER, new SimpleSignalMapper());
    private static final TemporalLogic.STLCost COST =
            new STLFactory().parse("[] (output(0) <= 3.5)", INPUT_MAPPER, OUTPUT_MAPPER, LARGEST);

    enum Kind {
        HILL_CLIMBING, HILL_CLIMBING_RESET, SIMULATED_ANNEALING, MUTATE_SELECT, STEADY_STATE_GA, GENERATIONAL_GA;

        RobustnessGuidedEQOracle create(RobustnessOracle oracle, int length) {
            Random random = new Random(3);
            PropertyOracle.MealyPropertyOracle<String, String, String> property = neverDisproved();
            return switch (this) {
                case HILL_CLIMBING -> new HillClimbingEQOracle(oracle, length, random, TESTS, 3, 4, false, property);
                case HILL_CLIMBING_RESET -> new HillClimbingEQOracle(oracle, length, random, TESTS, 3, 4, true, property);
                case SIMULATED_ANNEALING -> new SAEQOracle(oracle, length, random, TESTS, 3, 4, false, 0.5, property);
                case MUTATE_SELECT -> new MutateSelectEQOracle(oracle, length, random, TESTS, 3, 4, false, 3);
                case STEADY_STATE_GA -> new GAEQOracle(oracle, length, TESTS, GASelectionKind.Tournament, 10, 0.5, 0.5, property, random, GAKind.STEADY_STATE);
                case GENERATIONAL_GA -> new GAEQOracle(oracle, length, TESTS, GASelectionKind.Tournament, 10, 0.5, 0.5, property, random, GAKind.GENERATIONAL);
            };
        }

        boolean isGA() {
            return this == STEADY_STATE_GA || this == GENERATIONAL_GA;
        }
    }

    @SuppressWarnings("unchecked")
    private static PropertyOracle.MealyPropertyOracle<String, String, String> neverDisproved() {
        return Mockito.mock(PropertyOracle.MealyPropertyOracle.class);
    }

    private static Stream<Arguments> kindsAndSettings() {
        return Arrays.stream(Kind.values()).flatMap(kind -> Arrays.stream(LengthMode.values()).flatMap(mode ->
                Stream.of(false, true).map(terminating -> Arguments.of(kind, mode, terminating))));
    }

    private static Word<String> word(String word) {
        return Word.fromSymbols(word.split(""));
    }

    private static String abstraction(double output) {
        return output <= 1.5 ? "a" : output <= 3.5 ? "b" : "c";
    }

    /**
     * A partial Mealy machine with branches of two and three inputs, a forced suffix, loops, and dead ends of various
     * depths. The output of b is 2.0.
     */
    private static CompactMealy<String, Double> branching() {
        CompactMealy<String, Double> mealy = new CompactMealy<>(ALPHABET);
        int start = mealy.addInitialState();
        int three = mealy.addState();
        int forced = mealy.addState();
        int end = mealy.addState();
        mealy.addTransition(start, "a", three, 1.0);
        mealy.addTransition(start, "c", forced, 1.2);
        mealy.addTransition(three, "a", three, 0.5);
        mealy.addTransition(three, "b", start, 2.0);
        mealy.addTransition(three, "c", end, 3.0);
        mealy.addTransition(forced, "b", three, 2.0);
        return mealy;
    }

    private static DFAAdmissibleLanguage<String> language(PartialMealySUL sul) {
        return new DFAAdmissibleLanguage<>(PartialMealySUL.domain(sul.getMealy(), true));
    }

    /**
     * Constructs the exact hypothesis, i.e., the sink completion of the system.
     */
    private static CompactMealy<String, String> exactHypothesis(CompactMealy<String, Double> mealy, Map<String, Double> terminating) {
        Alphabet<String> alphabet = mealy.getInputAlphabet();
        CompactMealy<String, String> result = new CompactMealy<>(alphabet);
        mealy.getStates().forEach(s -> result.addState());
        result.setInitialState(mealy.getInitialState());
        int sink = result.addState();
        for (String input : alphabet) {
            result.addTransition(sink, input, sink, UNDEFINED_OUTPUT);
            for (Integer s : mealy.getStates()) {
                Double output = mealy.getOutput(s, input);
                result.addTransition(s, input, output == null || output.equals(terminating.get(input)) ? sink : mealy.getSuccessor(s, input),
                        output == null ? UNDEFINED_OUTPUT : abstraction(output));
            }
        }
        return result;
    }

    /**
     * An over-restrictive hypothesis: no input is enabled.
     */
    private static CompactMealy<String, String> nothingEnabled(Alphabet<String> alphabet) {
        CompactMealy<String, String> result = new CompactMealy<>(alphabet);
        int state = result.addInitialState();
        alphabet.forEach(input -> result.addTransition(state, input, state, UNDEFINED_OUTPUT));
        return result;
    }

    /**
     * The calls of a {@link RobustnessOracle} in their order
     */
    private record Calls(RobustnessOracle oracle, List<Word<String>> evaluated, List<List<Word<String>>> prefetched,
                         List<Integer> prefetchedAt) {
        Set<Word<String>> all() {
            Set<Word<String>> result = new HashSet<>(evaluated);
            prefetched.forEach(result::addAll);
            return result;
        }
    }

    /**
     * Records the calls because {@link RobustnessOracle#prefetch} silently ignores the words not admissible.
     */
    @SuppressWarnings("unchecked")
    private static Calls record(RobustnessOracle oracle) {
        Calls calls = new Calls(Mockito.mock(RobustnessOracle.class, AdditionalAnswers.delegatesTo(oracle)),
                new ArrayList<>(), new ArrayList<>(), new ArrayList<>());
        Mockito.doAnswer(invocation -> {
            DefaultQuery<String, Word<String>> query = invocation.getArgument(0);
            calls.evaluated.add(query.getInput());
            return oracle.processQueryWithCost(query);
        }).when(calls.oracle).processQueryWithCost(Mockito.any());
        Mockito.doAnswer(invocation -> {
            calls.prefetched.add(List.copyOf((Collection<Word<String>>) invocation.getArgument(0)));
            calls.prefetchedAt.add(calls.evaluated.size());
            oracle.prefetch(invocation.getArgument(0));
            return null;
        }).when(calls.oracle).prefetch(Mockito.any());
        return calls;
    }

    @ParameterizedTest
    @MethodSource("kindsAndSettings")
    void onlyCandidatesAreEvaluated(Kind kind, LengthMode mode, boolean terminating) {
        List<List<Word<String>>> evaluated = new ArrayList<>();
        for (int parallelism : new int[]{1, 4}) {
            Map<String, Double> termination = terminating ? Map.of("b", 2.0) : Map.of();
            PartialMealySUL sul = new PartialMealySUL(branching(), termination, Set.of());
            AdmissibleLanguage<String> language = language(sul);
            Set<Word<String>> candidates =
                    AdmissibleWordDecoderTest.candidates(language, AdmissibleLanguageTest.words(LENGTH), LENGTH, mode);
            try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, language)) {
                memOracle.setParallelism(parallelism);
                Calls calls = record(memOracle.registerCostFunction(COST));
                RobustnessGuidedEQOracle eqOracle = kind.create(calls.oracle, LENGTH);
                eqOracle.setLengthMode(mode);
                // Twice, for the samples and the population kept by the oracles
                for (int i = 0; i < 2; i++) {
                    assertNull(eqOracle.findCounterExample(exactHypothesis(sul.getMealy(), termination), ALPHABET));
                }
                assertEquals(List.of(), sul.getViolations());
                assertTrue(calls.evaluated.size() >= 2 * TESTS);
                assertTrue(candidates.containsAll(calls.all()), calls.all().toString());
                // The shorter words without any continuation are tested only with the bounded length
                assertEquals(mode == LengthMode.BOUNDED, calls.all().stream().anyMatch(w -> w.length() < LENGTH));
                assertEquals(parallelism > 1, !calls.prefetched.isEmpty());
                if (kind.isGA()) {
                    // The evaluated words are the prefetched ones
                    for (int i = 0; i < calls.prefetched.size(); i++) {
                        int from = calls.prefetchedAt.get(i);
                        assertEquals(calls.prefetched.get(i), calls.evaluated.subList(from, from + calls.prefetched.get(i).size()));
                    }
                }
                evaluated.add(calls.evaluated);
            }
        }
        // The parallel execution does not change the search
        assertEquals(evaluated.get(0), evaluated.get(1));
    }

    @ParameterizedTest
    @EnumSource(Kind.class)
    void overRestrictiveHypothesisIsRefuted(Kind kind) {
        PartialMealySUL sul = new PartialMealySUL(branching(), Map.of(), Set.of());
        try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, language(sul))) {
            Calls calls = record(memOracle.registerCostFunction(COST));
            DefaultQuery<String, Word<String>> cex = kind.create(calls.oracle, LENGTH).findCounterExample(nothingEnabled(ALPHABET), ALPHABET);
            assertNotNull(cex);
            assertTrue(calls.evaluated.contains(cex.getInput()));
            assertTrue(language(sul).isAdmissible(cex.getInput()));
            assertEquals(sul.totalizedOutput(cex.getInput(), AdmissibleEQOracleTest::abstraction), cex.getOutput());
        }
    }

    @ParameterizedTest
    @EnumSource(Kind.class)
    void noEvaluationWithoutCandidates(Kind kind) {
        CompactMealy<String, Double> empty = new CompactMealy<>(ALPHABET);
        empty.addInitialState();
        for (CompactMealy<String, Double> mealy : List.of(empty, AdmissibleWordDecoderTest.tree(ALPHABET, "ab", "ca"))) {
            PartialMealySUL sul = new PartialMealySUL(mealy, Map.of(), Set.of());
            try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, language(sul))) {
                Calls calls = record(memOracle.registerCostFunction(COST));
                RobustnessGuidedEQOracle eqOracle = kind.create(calls.oracle, LENGTH);
                eqOracle.setLengthMode(LengthMode.EXACT);
                assertNull(eqOracle.findCounterExample(nothingEnabled(ALPHABET), ALPHABET));
                assertEquals(Set.of(), calls.all());
                assertEquals(0, sul.getExecutionCount());
            }
        }
    }

    @ParameterizedTest
    @EnumSource(Kind.class)
    void forcedLanguage(Kind kind) {
        PartialMealySUL sul = new PartialMealySUL(AdmissibleWordDecoderTest.tree(ALPHABET, "abc"), Map.of(), Set.of());
        try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, language(sul))) {
            Calls calls = record(memOracle.registerCostFunction(COST));
            RobustnessGuidedEQOracle eqOracle = kind.create(calls.oracle, LENGTH);
            CompactMealy<String, String> hypothesis = exactHypothesis(sul.getMealy(), Map.of());
            assertNull(eqOracle.findCounterExample(hypothesis, ALPHABET));
            assertNull(eqOracle.findCounterExample(hypothesis, ALPHABET));
            assertEquals(Set.of(word("abc")), calls.all());
            if (!kind.isGA()) {
                // The neighborhood is empty, so the word is not tested repeatedly
                assertEquals(2, calls.evaluated.size());
            }
            assertEquals(1, sul.getExecutionCount());
        }
    }

    private static HillClimbingEQOracle hillClimbing(NumericMembershipOracle memOracle, Alphabet<String> alphabet, int length, LengthMode mode, Random random) {
        HillClimbingEQOracle result = new HillClimbingEQOracle(memOracle.registerCostFunction(COST), length, random, 10, 2, 1, false);
        result.setLengthMode(mode);
        result.symbolList = List.copyOf(alphabet);
        return result;
    }

    /**
     * Compares the whole neighborhood of each word with the definition, and checks that all the words are connected.
     */
    @ParameterizedTest
    @EnumSource(LengthMode.class)
    void neighborhoodsCoverAllTheCandidates(LengthMode mode) {
        PartialMealySUL sul = new PartialMealySUL(branching(), Map.of(), Set.of());
        AdmissibleLanguage<String> language = language(sul);
        Set<Word<String>> candidates =
                AdmissibleWordDecoderTest.candidates(language, AdmissibleLanguageTest.words(LENGTH), LENGTH, mode);
        try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, language)) {
            HillClimbingEQOracle oracle = hillClimbing(memOracle, ALPHABET, LENGTH, mode, new Random(0));
            for (Word<String> origin : candidates) {
                List<Word<String>> neighbors = oracle.neighborhoodStream(origin).toList();
                assertEquals(neighbors.size(), Set.copyOf(neighbors).size());
                assertFalse(neighbors.contains(origin));
                // All the pairs of the first changed index and the new input
                Set<Word<String>> expected = candidates.stream().flatMap(w -> {
                    int common = w.longestCommonPrefix(origin).length();
                    return common < Math.min(w.length(), origin.length()) ? Stream.of(w.prefix(common + 1)) : Stream.empty();
                }).collect(Collectors.toSet());
                assertEquals(expected, neighbors.stream()
                        .map(w -> w.prefix(w.longestCommonPrefix(origin).length() + 1)).collect(Collectors.toSet()));

                Set<Word<String>> reached = new HashSet<>(Set.of(origin));
                List<Word<String>> queue = new ArrayList<>(reached);
                for (int i = 0; i < queue.size(); i++) {
                    oracle.neighborhoodStream(queue.get(i)).filter(reached::add).forEach(queue::add);
                }
                assertEquals(candidates, reached);
            }
        }
    }

    @ParameterizedTest
    @EnumSource(LengthMode.class)
    void theFirstDecisionCanBeChanged(LengthMode mode) {
        Alphabet<String> alphabet = Alphabets.fromArray("a", "b", "x", "y");
        CompactMealy<String, Double> mealy = AdmissibleWordDecoderTest.tree(alphabet, "ax", "by");
        Map<Character, Double> inputs = Map.of('a', 0.0, 'b', 1.0, 'x', 2.0, 'y', 3.0);
        NumericSULMapper mapper = new NumericSULMapper(new ScalarInputMapper(inputs), List.of('y'), OUTPUT_MAPPER, new SimpleSignalMapper());
        PartialMealySUL sul = new PartialMealySUL(mealy, Map.of(), Set.of());
        try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, mapper, language(sul))) {
            HillClimbingEQOracle oracle = hillClimbing(memOracle, alphabet, 2, mode, new Random(0));
            assertEquals(List.of(word("by")), oracle.createNextGeneration(List.of(word("ax"))));
            assertEquals(List.of(word("ax")), oracle.createNextGeneration(List.of(word("by"))));

            MutateSelectEQOracle mutation =
                    new MutateSelectEQOracle(memOracle.registerCostFunction(COST), 2, new Random(0), 10, 2, 1, false, 1);
            mutation.setLengthMode(mode);
            mutation.symbolList = List.copyOf(alphabet);
            assertEquals(word("by"), mutation.mutateWord(word("ax"), mutation.symbolList));
        }
    }

    @ParameterizedTest
    @EnumSource(LengthMode.class)
    void repeatedMutationsAreAdmissible(LengthMode mode) {
        PartialMealySUL sul = new PartialMealySUL(branching(), Map.of(), Set.of());
        AdmissibleLanguage<String> language = language(sul);
        Set<Word<String>> candidates =
                AdmissibleWordDecoderTest.candidates(language, AdmissibleLanguageTest.words(LENGTH), LENGTH, mode);
        try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, language)) {
            for (int changeSize = 0; changeSize <= 4; changeSize++) {
                MutateSelectEQOracle oracle = new MutateSelectEQOracle(memOracle.registerCostFunction(COST), LENGTH,
                        new Random(changeSize), 10, 2, 1, false, changeSize);
                oracle.setLengthMode(mode);
                oracle.symbolList = List.copyOf(ALPHABET);
                Set<Word<String>> reached = new HashSet<>();
                Word<String> word = candidates.iterator().next();
                for (int i = 0; i < 1000; i++) {
                    Word<String> mutated = oracle.mutateWord(word, oracle.symbolList);
                    assertTrue(candidates.contains(mutated), mutated.toString());
                    if (changeSize <= 1) {
                        assertEquals(changeSize == 0, mutated.equals(word));
                    }
                    word = mutated;
                    reached.add(word);
                }
                assertEquals(changeSize == 0 ? 1 : candidates.size(), reached.size());
            }
        }
    }

    /**
     * The neighborhood without a restricted language consists of the words with one different letter.
     */
    @Test
    void unrestrictedNeighborhoodHasSingleLetterMutations() {
        PartialMealySUL sul = new PartialMealySUL(branching(), Map.of(), Set.of());
        try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER)) {
            HillClimbingEQOracle oracle = hillClimbing(memOracle, ALPHABET, 4, LengthMode.BOUNDED, new Random(5));
            Word<String> origin = word("acba");
            // The same shuffles as before: the indices, and then all the letters for each index
            Random random = new Random(5);
            List<Word<String>> expected = new ArrayList<>();
            List<Integer> indices = new ArrayList<>(List.of(0, 1, 2, 3));
            Collections.shuffle(indices, random);
            for (int index : indices) {
                List<String> letters = new ArrayList<>(ALPHABET);
                Collections.shuffle(letters, random);
                for (String letter : letters) {
                    List<String> changed = new ArrayList<>(origin.asList());
                    if (!letter.equals(changed.set(index, letter))) {
                        expected.add(Word.fromList(changed));
                    }
                }
            }
            assertEquals(8, expected.size());
            assertEquals(expected, oracle.neighborhoodStream(origin).toList());
        }
    }

    /**
     * The samples kept for the next hypothesis must not be used if the alphabet is changed.
     */
    @ParameterizedTest
    @EnumSource(Kind.class)
    void theAlphabetCanBeChanged(Kind kind) {
        for (boolean restricted : new boolean[]{false, true}) {
            for (List<List<String>> alphabets : List.of(List.of(List.of("a"), List.of("a", "b")),
                    List.of(List.of("a"), List.of("c")), List.of(List.of("c"), List.of("a", "b")))) {
                CompactMealy<String, Double> mealy = new CompactMealy<>(ALPHABET);
                int state = mealy.addInitialState();
                ALPHABET.forEach(input -> mealy.addTransition(state, input, state, 1.0));
                PartialMealySUL sul = new PartialMealySUL(mealy, Map.of(), Set.of());
                AdmissibleLanguage<String> language = restricted ? prefix -> ALPHABET : AdmissibleLanguage.unrestricted(ALPHABET);
                try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, language)) {
                    Calls calls = record(memOracle.registerCostFunction(COST));
                    RobustnessGuidedEQOracle eqOracle = kind.create(calls.oracle, 3);
                    CompactMealy<String, String> hypothesis = exactHypothesis(mealy, Map.of());
                    assertNull(eqOracle.findCounterExample(hypothesis, alphabets.get(0)));
                    calls.evaluated.clear();
                    assertNull(eqOracle.findCounterExample(hypothesis, alphabets.get(1)));
                    Set<String> used = calls.evaluated.stream().flatMap(Word::stream).collect(Collectors.toSet());
                    assertEquals(Set.copyOf(alphabets.get(1)), used);
                }
            }
        }
    }

    private static List<Word<String>> testWords(AdmissibleWordsEQOracle oracle) {
        return oracle.generateTestWords(nothingEnabled(ALPHABET), ALPHABET).toList();
    }

    @Test
    void completeExplorationOfTheAdmissibleWords() {
        PartialMealySUL sul = new PartialMealySUL(PartialMealySUL.robot(ALPHABET), Map.of(), Set.of());
        try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, language(sul))) {
            assertEquals(Stream.of("ab", "c", "aba", "abc", "abab").map(AdmissibleEQOracleTest::word).toList(),
                    testWords(AdmissibleWordsEQOracle.completeExploration(memOracle, 2, 4, 1)));
            // The empty word is not tested, and the order of the bounds does not matter, as in LearnLib
            assertEquals(Stream.of("a", "c", "ab").map(AdmissibleEQOracleTest::word).toList(),
                    testWords(AdmissibleWordsEQOracle.completeExploration(memOracle, 2, 0, 1)));
            assertEquals(List.of(), testWords(AdmissibleWordsEQOracle.completeExploration(memOracle, 0, 0, 1)));
            for (int batchSize : new int[]{1, 3}) {
                AdmissibleWordsEQOracle oracle = AdmissibleWordsEQOracle.completeExploration(memOracle, 1, 4, batchSize);
                assertNull(oracle.findCounterExample(exactHypothesis(sul.getMealy(), Map.of()), ALPHABET));
                assertEquals(word("a"), oracle.findCounterExample(nothingEnabled(ALPHABET), ALPHABET).getInput());
            }
            assertEquals(List.of(), sul.getViolations());
        }
    }

    @Test
    void completeExplorationIsLazy() {
        // Too many words to enumerate
        PartialMealySUL sul = new PartialMealySUL(branching(), Map.of(), Set.of());
        try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, language(sul))) {
            AdmissibleWordsEQOracle oracle = AdmissibleWordsEQOracle.completeExploration(memOracle, 100, 200, 2);
            assertNotNull(oracle.findCounterExample(nothingEnabled(ALPHABET), ALPHABET));
            assertEquals(2, sul.getExecutionCount());
        }
    }

    @Test
    void randomWordsAreAdmissibleAndDistinct() {
        PartialMealySUL sul = new PartialMealySUL(branching(), Map.of(), Set.of());
        AdmissibleLanguage<String> language = language(sul);
        try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, language)) {
            List<Word<String>> words = testWords(AdmissibleWordsEQOracle.randomWords(memOracle, 3, LENGTH, 5000, new Random(0), 8));
            assertEquals(words.size(), Set.copyOf(words).size());
            Set<Word<String>> expected = new HashSet<>();
            for (int length = 3; length <= LENGTH; length++) {
                expected.addAll(AdmissibleWordDecoderTest.candidates(language, AdmissibleLanguageTest.words(length), length, LengthMode.BOUNDED));
            }
            // "ac" is shorter than the minimum length, but it has no continuation
            assertTrue(expected.contains(word("ac")));
            assertEquals(expected, Set.copyOf(words));
            assertEquals(1, testWords(AdmissibleWordsEQOracle.randomWords(memOracle, 3, 3, 1, new Random(0), 8)).size());
        }
    }

    @Test
    void generatorsWithOnlyTheEmptyWord() {
        CompactMealy<String, Double> empty = new CompactMealy<>(ALPHABET);
        empty.addInitialState();
        PartialMealySUL sul = new PartialMealySUL(empty, Map.of(), Set.of());
        try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, language(sul))) {
            assertEquals(List.of(), testWords(AdmissibleWordsEQOracle.completeExploration(memOracle, 0, 3, 1)));
            assertEquals(List.of(), testWords(AdmissibleWordsEQOracle.randomWords(memOracle, 0, 3, 100, new Random(0), 1)));
            assertNull(new AdmissibleRandomWalkEQOracle(new MappedSUL<>(MAPPER, sul), language(sul), 0.1, 100, new Random(0))
                    .findCounterExample(nothingEnabled(ALPHABET), ALPHABET));
            assertEquals(0, sul.getExecutionCount());
        }
    }

    @Test
    void fixedWordsAreTruncated() {
        for (int parallelism : new int[]{1, 4}) {
            PartialMealySUL sul = new PartialMealySUL(PartialMealySUL.robot(ALPHABET), Map.of(), Set.of());
            try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, language(sul))) {
                memOracle.setParallelism(parallelism);
                MealyFixedSetEQOracle oracle = new MealyFixedSetEQOracle(memOracle);
                oracle.addAll(Stream.of("bab", "aab", "acc", "abca", "cc").map(AdmissibleEQOracleTest::word).toList());
                assertEquals(Stream.of("a", "abc", "c").map(AdmissibleEQOracleTest::word).toList(),
                        oracle.generateTestWords(nothingEnabled(ALPHABET), ALPHABET).toList());
                assertEquals(3, oracle.getEvaluateCount());
                assertEquals(List.of(), sul.getViolations());
            }
        }
    }

    /**
     * The language contains all the words over the given inputs, but not all the fixed words.
     */
    @Test
    void fixedWordsWithOtherInputsAreTruncated() {
        PartialMealySUL sul = new PartialMealySUL(branching(), Map.of(), Set.of());
        try (NumericMembershipOracle memOracle = new NumericMembershipOracle(sul, MAPPER, AdmissibleLanguage.unrestricted(List.of("a")))) {
            MealyFixedSetEQOracle oracle = new MealyFixedSetEQOracle(memOracle);
            oracle.addAll(List.of(word("ab"), word("b")));
            assertEquals(List.of(word("a")), oracle.generateTestWords(nothingEnabled(ALPHABET), List.of("a")).toList());
        }
    }

    /**
     * An admissible transition not defined in the hypothesis is a counterexample.
     */
    @Test
    void randomWalkWithPartialHypothesis() {
        PartialMealySUL sul = new PartialMealySUL(AdmissibleWordDecoderTest.tree(ALPHABET, "ab"), Map.of(), Set.of());
        CompactMealy<String, String> hypothesis = new CompactMealy<>(ALPHABET);
        hypothesis.addTransition(hypothesis.addInitialState(), "a", hypothesis.addState(), "a");
        DefaultQuery<String, Word<String>> cex = new AdmissibleRandomWalkEQOracle(
                new MappedSUL<>(MAPPER, sul), language(sul), 0.0, 10, new Random(0)).findCounterExample(hypothesis, ALPHABET);
        assertNotNull(cex);
        assertEquals(word("ab"), cex.getInput());
        assertEquals(sul.totalizedOutput(word("ab"), AdmissibleEQOracleTest::abstraction), cex.getOutput());
        assertEquals(List.of(word("ab")), sul.getExecuted());
    }

    @Test
    void randomWalkChoosesOnlyTheEnabledInputs() {
        for (double restartProbability : new double[]{0.0, 0.3, 1.0}) {
            PartialMealySUL sul = new PartialMealySUL(branching(), Map.of(), Set.of());
            AdmissibleLanguage<String> language = language(sul);
            AdmissibleRandomWalkEQOracle oracle = new AdmissibleRandomWalkEQOracle(
                    new MappedSUL<>(MAPPER, sul), language, restartProbability, 500, new Random(0));
            assertNull(oracle.findCounterExample(exactHypothesis(sul.getMealy(), Map.of()), ALPHABET));
            assertEquals(List.of(), sul.getViolations());
            assertEquals(500, sul.getExecuted().stream().mapToInt(Word::length).sum());
            assertTrue(sul.getExecuted().stream().allMatch(w -> !w.isEmpty() && language.isAdmissible(w)));
            if (restartProbability == 0.0) {
                // The walks restart only at the dead ends
                List<Word<String>> walks = sul.getExecuted();
                assertTrue(walks.size() > 1);
                assertTrue(walks.subList(0, walks.size() - 1).stream().allMatch(w -> language.enabledInputs(w).isEmpty()));
            } else if (restartProbability == 1.0) {
                assertEquals(500, sul.getExecutionCount());
            }
        }
        PartialMealySUL sul = new PartialMealySUL(branching(), Map.of(), Set.of());
        DefaultQuery<String, Word<String>> cex = new AdmissibleRandomWalkEQOracle(new MappedSUL<>(MAPPER, sul), language(sul), 0.3, 500, new Random(0))
                .findCounterExample(nothingEnabled(ALPHABET), ALPHABET);
        assertNotNull(cex);
        assertEquals(1, cex.getInput().length());
        assertEquals(sul.totalizedOutput(cex.getInput(), AdmissibleEQOracleTest::abstraction), cex.getOutput());
    }
}
