package net.maswag.falcaun.verification;

import de.learnlib.query.DefaultQuery;
import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.Alphabets;
import net.automatalib.automaton.fsa.impl.CompactDFA;
import net.automatalib.automaton.transducer.MealyMachine;
import net.automatalib.automaton.transducer.impl.CompactMealy;
import net.automatalib.word.Word;
import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import net.maswag.falcaun.PartialMealySUL;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.oracle.AdmissibleLanguage;
import net.maswag.falcaun.oracle.BestObservation;
import net.maswag.falcaun.oracle.DFAAdmissibleLanguage;
import net.maswag.falcaun.oracle.GAKind;
import net.maswag.falcaun.oracle.GASelectionKind;
import net.maswag.falcaun.oracle.LengthMode;
import net.maswag.falcaun.oracle.MealyFixedSetEQOracle;
import net.maswag.falcaun.oracle.NumericMembershipOracle;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import net.maswag.falcaun.temporal.AdaptiveSTLList;
import net.maswag.falcaun.temporal.AdaptiveSTLUpdater;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.StaticSTLList;
import net.maswag.falcaun.temporal.TemporalLogic;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.EnumSource;
import org.junit.jupiter.params.provider.MethodSource;

import java.io.ByteArrayOutputStream;
import java.nio.charset.StandardCharsets;
import java.time.Duration;
import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.function.Consumer;
import java.util.stream.Stream;

import static net.maswag.falcaun.abstraction.SignalDiscretizer.UNDEFINED_OUTPUT;
import static org.junit.jupiter.api.Assertions.*;

/**
 * End-to-end tests of {@link NumericSULVerifier} with a restricted {@link AdmissibleLanguage} and with systems that
 * terminate early.
 */
class AdmissibleVerifierTest {
    private static final int LENGTH = 4;
    private static final Alphabet<String> ALPHABET = Alphabets.fromArray("a", "b", "c");
    private static final InputMapper INPUT_MAPPER = new ScalarInputMapper(0.0, 1.0, 2.0);
    private static final List<Map<Character, Double>> OUTPUT_MAPPER =
            Collections.singletonList(Map.of('a', 1.5, 'b', 3.5));
    private static final List<Character> LARGEST = Collections.singletonList('c');
    private static final NumericSULMapper MAPPER =
            new NumericSULMapper(INPUT_MAPPER, LARGEST, OUTPUT_MAPPER, new SimpleSignalMapper());
    /**
     * Violated by finishing (c)
     */
    private static final TemporalLogic.STLCost NEVER_FINISHED = parse("[] (output(0) <= 3.5)");
    /**
     * Satisfied by all the admissible words. The robot can finish only at the beginning or after placing (b).
     */
    private static final TemporalLogic.STLCost FINISH_AFTER_PLACE = parse("[] ((output(0) <= 1.5) -> (X (output(0) <= 3.5)))");
    /**
     * Satisfied by all the admissible words. This is on the inputs only: the robot never grasps twice.
     */
    private static final TemporalLogic.STLCost NO_DOUBLE_GRASP = parse("[] ((input(0) == 0.0) -> (X (input(0) > 0.0)))");

    private static final TemporalLogic.STLCost TAUTOLOGY = parse("[] ((output(0) <= 3.5) || (output(0) > 1.5))");

    private static TemporalLogic.STLCost parse(String formula) {
        return new STLFactory().parse(formula, INPUT_MAPPER, OUTPUT_MAPPER, LARGEST);
    }

    private static PartialMealySUL robot(Map<String, Double> terminating) {
        return new PartialMealySUL(PartialMealySUL.robot(ALPHABET), terminating, Set.of());
    }

    private static AdmissibleLanguage<String> language(PartialMealySUL sul) {
        return new DFAAdmissibleLanguage<>(PartialMealySUL.domain(sul.getMealy(), true));
    }

    private static AdaptiveSTLUpdater<List<Double>> properties(boolean adaptive, TemporalLogic.STLCost... properties) {
        return adaptive ? new AdaptiveSTLList<>(Arrays.asList(properties), LENGTH) : new StaticSTLList<>(Arrays.asList(properties));
    }

    private static Stream<Arguments> adaptiveAndParallelism() {
        return Stream.of(false, true).flatMap(adaptive -> Stream.of(1, 4).map(k -> Arguments.of(adaptive, k)));
    }

    /**
     * Checks that a counterexample is confirmed by an execution of only available inputs.
     */
    private static void checkConfirmed(PartialMealySUL sul, VerificationResult.Counterexample<List<Double>> cex) {
        assertTrue(cex.confirmed());
        assertFalse(cex.abstractInput().isEmpty());
        assertTrue(language(sul).isAdmissible(cex.abstractInput()), cex.abstractInput().toString());
        assertFalse(cex.sutOutput().asList().contains(UNDEFINED_OUTPUT));
        assertEquals(cex.abstractInput().length(), cex.sutOutput().length());
        assertEquals(cex.abstractInput().length(), cex.hypothesisOutput().length());
    }

    @ParameterizedTest
    @MethodSource("adaptiveAndParallelism")
    void onlyAdmissibleBehaviorIsVerified(boolean adaptive, int parallelism) throws Exception {
        PartialMealySUL sul = robot(Map.of());
        List<TemporalLogic.STLCost> satisfied = List.of(FINISH_AFTER_PLACE, NO_DOUBLE_GRASP);
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0,
                properties(adaptive, NEVER_FINISHED, FINISH_AFTER_PLACE, NO_DOUBLE_GRASP), MAPPER, language(sul))) {
            verifier.setParallelism(parallelism);
            verifier.addCornerCaseEQOracle(LENGTH, 1);
            verifier.addRandomWordEQOracle(1, LENGTH, 100, new Random(0), 8);
            verifier.addWpMethodEQOracle(1);

            VerificationResult<List<Double>> result = verifier.run();
            assertEquals(List.of(), sul.getViolations());
            assertEquals(List.of(NEVER_FINISHED), result.falsified());
            assertEquals(Set.copyOf(satisfied), Set.copyOf(result.unresolved()));
            // The learned model is exact, so there is no candidate for the satisfied properties
            assertEquals(1, result.counterexamples().size());
            checkConfirmed(sul, result.counterexamples().get(0));
            // The three states of the robot. The finished state is the sink state.
            assertEquals(3, result.statistics().hypothesisStates());

            // The exported model has only the executable behavior
            ByteArrayOutputStream etf = new ByteArrayOutputStream();
            verifier.writeETFLearnedMealy(etf);
            assertFalse(etf.toString(StandardCharsets.UTF_8).contains(UNDEFINED_OUTPUT));
        }
    }

    /**
     * The same robot without the admissible language: the simulator rejects the unavailable inputs.
     */
    @Test
    void withoutTheLanguageTheExecutionFails() throws Exception {
        PartialMealySUL sul = robot(Map.of());
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, properties(false, NEVER_FINISHED), MAPPER)) {
            assertTrue(verifier.getAdmissibleLanguage().isUnrestricted(ALPHABET));
            assertEquals(VerificationResult.TerminationReason.EXECUTION_FAILURE, verifier.run().reason());
        }
    }

    @ParameterizedTest
    @MethodSource("adaptiveAndParallelism")
    void terminatingSystemIsVerified(boolean adaptive, int parallelism) throws Exception {
        // The robot terminates by placing an object. It cannot finish after that.
        PartialMealySUL sul = robot(Map.of("b", 2.0));
        TemporalLogic.STLCost neverFinishedLater = parse("X ([] (output(0) <= 3.5))");
        TemporalLogic.STLCost neverPlaced = parse("[] (output(0) <= 1.5)");
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0,
                properties(adaptive, neverFinishedLater, neverPlaced), MAPPER, language(sul))) {
            verifier.setParallelism(parallelism);
            verifier.addCornerCaseEQOracle(LENGTH, 1);
            verifier.addWpMethodEQOracle(1);

            VerificationResult<List<Double>> result = verifier.run();
            assertEquals(List.of(), sul.getViolations());
            assertEquals(List.of(neverPlaced), result.falsified());
            assertEquals(List.of(neverFinishedLater), result.unresolved());
            result.confirmedCounterexamples().forEach(cex -> checkConfirmed(sul, cex));
        }
    }

    /**
     * Verifies a property only with the initial hypothesis, which has one state and may be wrong.
     */
    private static VerificationResult.Counterexample<List<Double>> candidateOfInitialHypothesis(
            PartialMealySUL sul, TemporalLogic.STLCost property) throws Exception {
        StaticSTLList<List<Double>> withoutTesting = new StaticSTLList<>(property) {
            @Override
            public DefaultQuery<String, Word<String>> findCounterExample(MealyMachine<?, String, ?, String> hypothesis,
                                                                         Collection<? extends String> inputs) {
                return null;
            }
        };
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, withoutTesting, MAPPER)) {
            VerificationResult<List<Double>> result = verifier.run();
            assertEquals(1, result.statistics().hypothesisStates());
            assertEquals(1, result.counterexamples().size());
            assertEquals(result.counterexamples().get(0).confirmed() ? List.of() : List.of(property), result.unresolved());
            assertEquals(List.of(), sul.getViolations());
            return result.counterexamples().get(0);
        }
    }

    @Test
    void candidateInvalidatedByTheTerminationIsUnconfirmed() throws Exception {
        // No input is executed after "c", while the initial hypothesis finishes twice
        PartialMealySUL sul = new PartialMealySUL(loop(), Map.of("c", 5.0), Set.of());
        var cex = candidateOfInitialHypothesis(sul, parse("[] ((output(0) > 3.5) -> (X (output(0) <= 3.5)))"));
        assertFalse(cex.confirmed());
        assertFalse(cex.agreesWithHypothesis());
        assertEquals(cex.abstractInput().length(), cex.sutOutput().length());
        assertEquals(UNDEFINED_OUTPUT, cex.sutOutput().lastSymbol());
    }

    @Test
    void confirmedCandidateHasOnlyTheExecutedInputs() throws Exception {
        // The second input always terminates the system with 5.0, while the initial hypothesis repeats the first outputs
        CompactMealy<String, Double> mealy = new CompactMealy<>(ALPHABET);
        int first = mealy.addInitialState();
        int second = mealy.addState();
        mealy.addTransition(first, "a", second, 1.0);
        mealy.addTransition(first, "b", second, 2.0);
        mealy.addTransition(first, "c", second, 1.0);
        ALPHABET.forEach(input -> mealy.addTransition(second, input, second, 5.0));
        PartialMealySUL sul = new PartialMealySUL(mealy, Map.of("a", 5.0, "b", 5.0, "c", 5.0), Set.of());
        // The hypothesis violates this by the third input, but the SUL violates it by the second input
        var cex = candidateOfInitialHypothesis(sul, parse("(X (output(0) <= 3.5)) && (X (X (output(0) <= 1.5)))"));
        checkConfirmed(sul, cex);
        assertEquals(2, cex.abstractInput().length());
        assertEquals("c", cex.sutOutput().lastSymbol());
    }

    /**
     * Constructs a Mealy machine with one state such that all the inputs are available.
     */
    private static CompactMealy<String, Double> loop() {
        CompactMealy<String, Double> mealy = new CompactMealy<>(ALPHABET);
        int state = mealy.addInitialState();
        mealy.addTransition(state, "a", state, 1.0);
        mealy.addTransition(state, "b", state, 2.0);
        mealy.addTransition(state, "c", state, 5.0);
        return mealy;
    }

    @ParameterizedTest
    @MethodSource("adaptiveAndParallelism")
    void robustnessGuidedOraclesSupportTermination(boolean adaptive, int parallelism) throws Exception {
        PartialMealySUL sul = new PartialMealySUL(loop(), Map.of("b", 2.0), Set.of());
        // Violated only by finishing (c) as the third or later input
        TemporalLogic.STLCost property = parse("X (X ([] (output(0) <= 3.5)))");
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, properties(adaptive, property), MAPPER)) {
            verifier.setParallelism(parallelism);
            verifier.addHillClimbingEQOracleAll(LENGTH, new Random(0), 100, 5, 5, false);
            verifier.addGAEQOracleAll(LENGTH, 100, GASelectionKind.Tournament, 10, 0.5, 0.25);
            VerificationResult<List<Double>> result = verifier.run();
            assertEquals(List.of(), sul.getViolations());
            assertEquals(List.of(property), result.falsified());
            assertFalse(result.counterexamples().get(0).sutOutput().asList().contains(UNDEFINED_OUTPUT));
        }
    }

    @Test
    void languageOnlyWithTheEmptyWord() throws Exception {
        CompactDFA<String> dfa = new CompactDFA<>(ALPHABET);
        dfa.addInitialState(true);
        PartialMealySUL sul = robot(Map.of());
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, properties(true, NEVER_FINISHED), MAPPER,
                new DFAAdmissibleLanguage<>(dfa))) {
            verifier.addCornerCaseEQOracle(LENGTH, 1);
            VerificationResult<List<Double>> result = verifier.run();
            assertTrue(result.counterexamples().isEmpty());
            assertEquals(List.of(NEVER_FINISHED), result.unresolved());
            assertEquals(0, sul.getExecutionCount());
        }
    }

    /**
     * The equivalence oracles constructing only admissible words
     */
    enum Generator {
        HILL_CLIMBING(v -> v.addHillClimbingEQOracleAll(LENGTH, new Random(0), 100, 5, 5, false)),
        SIMULATED_ANNEALING(v -> v.addSAEQOracleAll(LENGTH, new Random(0), 100, 5, 5, false, 0.9)),
        MUTATE_SELECT(v -> v.addMutateSelectEQOracle(NEVER_FINISHED, LENGTH, new Random(0), 100, 5, 5, 2, false)),
        STEADY_STATE_GA(v -> v.addGAEQOracleAll(LENGTH, 100, GASelectionKind.Tournament, 10, 0.5, 0.25)),
        GENERATIONAL_GA(v -> v.addGAEQOracleAll(LENGTH, 100, GASelectionKind.Tournament, 10, 0.5, 0.25, GAKind.GENERATIONAL)),
        RANDOM_WORDS(v -> v.addRandomWordEQOracle(1, LENGTH, 100, new Random(0), 8)),
        RANDOM_WALK(v -> v.addRandomWalkEQOracle(0.2, 100, new Random(0))),
        COMPLETE_EXPLORATION(v -> v.addCompleteExplorationEQOracle(1, LENGTH, 8)),
        CORNER_CASE(v -> v.addCornerCaseEQOracle(LENGTH, 1));

        private final Consumer<NumericSULVerifier> adder;

        Generator(Consumer<NumericSULVerifier> adder) {
            this.adder = adder;
        }
    }

    private static final Set<Generator> ROBUSTNESS_GUIDED = Set.of(Generator.HILL_CLIMBING, Generator.SIMULATED_ANNEALING,
            Generator.MUTATE_SELECT, Generator.STEADY_STATE_GA, Generator.GENERATIONAL_GA);

    private static Stream<Arguments> generators() {
        return Arrays.stream(Generator.values()).flatMap(g -> Stream.of(false, true).flatMap(terminating ->
                Stream.of(1, 4).map(k -> Arguments.of(g, terminating, k))))
                .filter(arguments -> !(arguments.get()[0] == Generator.RANDOM_WALK && (Boolean) arguments.get()[1]));
    }

    /**
     * Each equivalence oracle works alone with a restricted language, with and without the early termination.
     */
    @ParameterizedTest
    @MethodSource("generators")
    void equivalenceOraclesSupportRestrictedLanguages(Generator generator, boolean terminating, int parallelism) throws Exception {
        PartialMealySUL sul = robot(terminating ? Map.of("b", 2.0) : Map.of());
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0,
                properties(true, NEVER_FINISHED, FINISH_AFTER_PLACE, NO_DOUBLE_GRASP), MAPPER, language(sul))) {
            verifier.setParallelism(parallelism);
            generator.adder.accept(verifier);
            VerificationResult<List<Double>> result = verifier.run();
            assertEquals(VerificationResult.TerminationReason.EQUIVALENCE_TESTING_EXHAUSTED, result.reason());
            assertEquals(List.of(), sul.getViolations());
            assertTrue(sul.getExecuted().stream().allMatch(language(sul)::isAdmissible));
            assertEquals(List.of(NEVER_FINISHED), result.falsified());
            result.confirmedCounterexamples().forEach(cex -> checkConfirmed(sul, cex));
        }
    }

    /**
     * The best observed inputs are executable also with a restricted language.
     */
    @ParameterizedTest
    @MethodSource("generators")
    void bestObservedInputsAreAdmissible(Generator generator, boolean terminating, int parallelism) throws Exception {
        PartialMealySUL sul = robot(terminating ? Map.of("b", 2.0) : Map.of());
        AdmissibleLanguage<String> language = language(sul);
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0,
                properties(false, NEVER_FINISHED, FINISH_AFTER_PLACE, NO_DOUBLE_GRASP), MAPPER, language)) {
            verifier.setParallelism(parallelism);
            generator.adder.accept(verifier);
            verifier.run();
            BestObservedInputs best = verifier.getBestObservedInputs();
            assertEquals(3, best.targets().size());
            assertEquals(List.of(), best.otherCosts());
            List<BestObservation> observed = best.targets().stream().map(BestObservedInputs.Entry::observation)
                    .filter(observation -> observation.scoreCount() > 0).toList();
            assertEquals(ROBUSTNESS_GUIDED.contains(generator), !observed.isEmpty());
            for (BestObservation observation : observed) {
                Word<String> executed = observation.executedInput().orElseThrow();
                assertTrue(language.isAdmissible(executed), executed.toString());
                assertTrue(language.isAdmissible(observation.requestedInput().orElse(executed)));
                assertTrue(terminating || observation.requestedInput().isEmpty());
                assertTrue(sul.getExecuted().stream().anyMatch(executed::isPrefixOf));
            }
        }
    }

    @ParameterizedTest
    @EnumSource(value = Generator.class, names = {"HILL_CLIMBING", "SIMULATED_ANNEALING", "MUTATE_SELECT", "STEADY_STATE_GA", "GENERATIONAL_GA"})
    void lengthModeIsUsedByTheOraclesAddedLater(Generator generator) throws Exception {
        // Only "ab", "c", and their prefixes are admissible, so no word has the length 4
        CompactMealy<String, Double> mealy = new CompactMealy<>(ALPHABET);
        int start = mealy.addInitialState();
        int holding = mealy.addState();
        int end = mealy.addState();
        mealy.addTransition(start, "a", holding, 1.0);
        mealy.addTransition(holding, "b", end, 2.0);
        mealy.addTransition(start, "c", end, 1.0);
        for (LengthMode mode : LengthMode.values()) {
            PartialMealySUL sul = new PartialMealySUL(mealy, Map.of(), Set.of());
            try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, properties(false, TAUTOLOGY), MAPPER, language(sul))) {
                verifier.setLengthMode(mode);
                generator.adder.accept(verifier);
                verifier.run();
                assertEquals(List.of(), sul.getViolations());
                assertEquals(mode == LengthMode.BOUNDED, verifier.getEqEvaluationCount() > 0);
            }
        }
    }

    /**
     * The initial hypothesis is over-restrictive: it has one state, so placing (b) is never enabled. It is refuted by an
     * admissible word. In contrast, the refined hypothesis is over-permissive: it identifies the finished state with the
     * empty one. Only the inputs not enabled distinguish them, and they are tested by the Wp-method without executing
     * them.
     */
    @ParameterizedTest
    @EnumSource(value = Generator.class, names = {"CORNER_CASE"}, mode = EnumSource.Mode.EXCLUDE)
    void boundariesAreRefined(Generator generator) throws Exception {
        for (boolean wpMethod : new boolean[]{false, true}) {
            PartialMealySUL sul = robot(Map.of());
            try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, properties(false, TAUTOLOGY), MAPPER, language(sul))) {
                generator.adder.accept(verifier);
                if (wpMethod) {
                    verifier.addWpMethodEQOracle(1);
                }
                assertEquals(wpMethod ? 3 : 2, verifier.run().statistics().hypothesisStates());
                assertEquals(List.of(), sul.getViolations());
            }
        }
    }

    private static BlackBoxVerifier<List<Double>> blackBoxVerifier(NumericMembershipOracle memOracle) {
        AdaptiveSTLUpdater<List<Double>> properties = properties(false, TAUTOLOGY);
        properties.setMemOracle(memOracle);
        return new BlackBoxVerifier<>(memOracle, null, properties, ALPHABET);
    }

    private static List<Word<String>> cornerCases(NumericMembershipOracle memOracle, int length, int minStep) {
        MealyFixedSetEQOracle oracle = assertInstanceOf(MealyFixedSetEQOracle.class,
                blackBoxVerifier(memOracle).addCornerCaseEQOracle(length, minStep));
        return oracle.generateTestWords(null, ALPHABET).toList();
    }

    /**
     * The corner cases truncated during the construction are the same as those truncated after it.
     */
    @Test
    void cornerCasesAreTheTruncatedWords() {
        PartialMealySUL sul = robot(Map.of());
        try (NumericMembershipOracle restricted = new NumericMembershipOracle(sul, MAPPER, language(sul));
             NumericMembershipOracle unrestricted = new NumericMembershipOracle(sul, MAPPER)) {
            for (int length = 1; length <= 7; length++) {
                for (int minStep = 1; minStep <= length; minStep++) {
                    List<Word<String>> expected = cornerCases(unrestricted, length, minStep).stream()
                            .map(language(sul)::longestAdmissiblePrefix).filter(w -> !w.isEmpty()).distinct().toList();
                    assertEquals(expected, cornerCases(restricted, length, minStep));
                }
            }
        }
    }

    /**
     * The minimum step is often given by {@code length / 2}, which is 0 for the length 1.
     */
    @Test
    void cornerCasesWithTheMinimumStepZero() {
        PartialMealySUL sul = robot(Map.of());
        try (NumericMembershipOracle restricted = new NumericMembershipOracle(sul, MAPPER, language(sul));
             NumericMembershipOracle unrestricted = new NumericMembershipOracle(sul, MAPPER)) {
            assertTimeoutPreemptively(Duration.ofSeconds(2), () -> {
                for (int length = 1; length <= 3; length++) {
                    assertEquals(cornerCases(unrestricted, length, 1), cornerCases(unrestricted, length, 0));
                    assertEquals(cornerCases(restricted, length, 1), cornerCases(restricted, length, 0));
                }
            });
        }
    }

    @Test
    void cornerCasesArePrunedDuringTheConstruction() {
        AtomicInteger calls = new AtomicInteger();
        // Only the empty word and "a" are admissible
        AdmissibleLanguage<String> language = prefix -> {
            calls.incrementAndGet();
            return prefix.isEmpty() ? List.of("a") : List.of();
        };
        try (NumericMembershipOracle memOracle = new NumericMembershipOracle(robot(Map.of()), MAPPER, language)) {
            // 3^30 words without the pruning
            assertEquals(List.of(Word.fromLetter("a")), cornerCases(memOracle, 30, 1));
            assertTrue(calls.get() < 1_000, calls.toString());
        }
    }

    @Test
    void languageUnrestrictedOnlyOverAPartOfTheAlphabet() throws Exception {
        PartialMealySUL sul = new PartialMealySUL(loop(), Map.of(), Set.of());
        AdmissibleLanguage<String> language = AdmissibleLanguage.unrestricted(List.of("a", "b"));
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, properties(false, NEVER_FINISHED), MAPPER, language)) {
            for (Generator generator : Generator.values()) {
                generator.adder.accept(verifier);
            }
            assertEquals(List.of(NEVER_FINISHED), verifier.run().unresolved());
            assertTrue(sul.getExecuted().stream().allMatch(language::isAdmissible));
        }
    }

    /**
     * The step-wise SUL with the caches does not tell the termination.
     */
    @Test
    void randomWalkWithTerminationIsRejected() throws Exception {
        PartialMealySUL sul = robot(Map.of("b", 2.0));
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, properties(false, NEVER_FINISHED), MAPPER)) {
            assertThrows(UnsupportedOperationException.class, () -> verifier.addRandomWalkEQOracle(0.1, 10, new Random(0)));
        }
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, properties(false, NEVER_FINISHED), MAPPER, language(sul))) {
            assertThrows(UnsupportedOperationException.class, () -> verifier.addRandomWalkEQOracle(0.1, 10, new Random(0)));
        }
    }
}
