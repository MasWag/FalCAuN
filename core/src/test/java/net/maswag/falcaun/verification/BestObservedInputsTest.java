package net.maswag.falcaun.verification;

import de.learnlib.exception.SULException;
import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.Alphabets;
import net.automatalib.automaton.transducer.impl.CompactMealy;
import net.automatalib.word.Word;
import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import net.maswag.falcaun.CountingNumericSUL;
import net.maswag.falcaun.ForkableCountingSUL;
import net.maswag.falcaun.NumericSUL;
import net.maswag.falcaun.PartialMealySUL;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.oracle.BestObservation;
import net.maswag.falcaun.oracle.BestObservation.Status;
import net.maswag.falcaun.oracle.LoggingRobustnessOracle.Consumed;
import net.maswag.falcaun.oracle.StopDisprovedEQOracle;
import net.maswag.falcaun.signal.IOSignal;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import net.maswag.falcaun.temporal.AdaptiveSTLList;
import net.maswag.falcaun.temporal.AdaptiveSTLUpdater;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.StaticSTLList;
import net.maswag.falcaun.temporal.TemporalLogic;
import net.maswag.falcaun.verification.VerificationResult.TerminationReason;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;
import org.junit.jupiter.params.provider.ValueSource;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.OptionalDouble;
import java.util.Random;
import java.util.Set;
import java.util.function.Function;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.*;

/**
 * End-to-end tests of {@link NumericSULVerifier#getBestObservedInputs()}.
 */
class BestObservedInputsTest {
    private static final int LENGTH = RobustnessSearch.LENGTH;
    private static final InputMapper INPUT_MAPPER = new ScalarInputMapper(0.0, 1.0, 2.0);
    private static final List<Map<Character, Double>> OUTPUT_MAPPER =
            Collections.singletonList(Map.of('a', 1.5, 'b', 3.5, 'c', 100.0));
    private static final List<Character> LARGEST = Collections.singletonList('d');
    private static final NumericSULMapper MAPPER =
            new NumericSULMapper(INPUT_MAPPER, LARGEST, OUTPUT_MAPPER, new SimpleSignalMapper());
    /**
     * Violated when the running sum modulo 5 is 4, e.g., by "c c"
     */
    private static final TemporalLogic.STLCost VIOLATED = parse("[] (output(0) <= 3.5)");
    /**
     * Never violated. The robustness is always positive.
     */
    private static final TemporalLogic.STLCost SATISFIED = parse("[] (output(0) <= 100.0)");

    private static TemporalLogic.STLCost parse(String formula) {
        return new STLFactory().parse(formula, INPUT_MAPPER, OUTPUT_MAPPER, LARGEST);
    }

    private static NumericSULVerifier verifier(NumericSUL sul, AdaptiveSTLUpdater<List<Double>> properties) {
        return new NumericSULVerifier(sul, 1.0, properties, MAPPER);
    }

    private static NumericSULVerifier verifier(TemporalLogic.STLCost... properties) {
        return verifier(new ForkableCountingSUL(5.0, 0, null), new StaticSTLList<>(Arrays.asList(properties)));
    }

    /**
     * Computes the lowest score of the reference log.
     */
    private static BestObservation expected(List<Consumed> log) {
        Consumed best = null;
        for (Consumed consumed : log) {
            if (best == null || consumed.robustness() < best.robustness()) {
                best = consumed;
            }
        }
        if (best == null) {
            return new BestObservation(0, Status.NO_VALID_SCORE, OptionalDouble.empty(), Optional.empty(), Optional.empty());
        }
        Status status = best.robustness() == Double.POSITIVE_INFINITY ? Status.POSITIVE_INFINITY
                : best.robustness() == Double.NEGATIVE_INFINITY ? Status.NEGATIVE_INFINITY : Status.FINITE;
        return new BestObservation(log.size(), status, OptionalDouble.of(best.robustness()), Optional.of(best.executed()),
                best.executed().equals(best.requested()) ? Optional.empty() : Optional.of(best.requested()));
    }

    private static List<String> ids(List<BestObservedInputs.Entry> entries) {
        return entries.stream().map(BestObservedInputs.Entry::id).toList();
    }

    private static List<Optional<String>> formulas(List<BestObservedInputs.Entry> entries) {
        return entries.stream().map(BestObservedInputs.Entry::formulaText).toList();
    }

    private static Optional<String> text(TemporalLogic<List<Double>> formula) {
        return Optional.of(formula.toString());
    }

    private static void add(NumericSULVerifier verifier, RobustnessSearch search, Function<IOSignal<List<Double>>, Double> cost,
                            int property, List<Consumed> log) {
        search.addTo(verifier, cost, verifier.getProperties().list().get(property), log);
    }

    private static Stream<Arguments> searchesAndParallelism() {
        return Stream.of(RobustnessSearch.values()).flatMap(search -> Stream.of(1, 4).map(k -> Arguments.of(search, k)));
    }

    @ParameterizedTest
    @MethodSource("searchesAndParallelism")
    void observationsEqualTheReferenceLog(RobustnessSearch search, int parallelism) throws Exception {
        TemporalLogic.STLCost unscheduled = parse("[] (output(0) <= 1.5)");
        List<Consumed> violatedLog = new ArrayList<>();
        List<Consumed> satisfiedLog = new ArrayList<>();
        try (NumericSULVerifier verifier = verifier(VIOLATED, unscheduled, SATISFIED)) {
            verifier.setParallelism(parallelism);
            add(verifier, search, VIOLATED, 0, violatedLog);
            add(verifier, search, SATISFIED, 2, satisfiedLog);
            // Another search for the same property, given as another instance of the formula
            add(verifier, RobustnessSearch.HILL_CLIMBING, parse("[] (output(0) <= 100.0)"), 2, satisfiedLog);

            VerificationResult<List<Double>> result = verifier.run();
            assertTrue(result.statistics().learningRounds() > 1);
            BestObservedInputs best = verifier.getBestObservedInputs();
            assertEquals(List.of("property-0", "property-1", "property-2"), ids(best.targets()));
            assertEquals(List.of(text(VIOLATED), text(unscheduled), text(SATISFIED)), formulas(best.targets()));
            assertEquals(List.of(), best.otherCosts());
            assertEquals(expected(violatedLog), best.targets().get(0).observation());
            assertEquals(expected(List.of()), best.targets().get(1).observation());
            // The observation is available for the unresolved property
            assertTrue(result.unresolved().contains(SATISFIED));
            assertFalse(satisfiedLog.isEmpty());
            assertEquals(expected(satisfiedLog), best.targets().get(2).observation());
            assertTrue(best.targets().get(2).observation().robustness().orElseThrow() > 0);
        }
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 4})
    void strengthenedFormulasAreNotTheOriginalProperty(int parallelism) throws Exception {
        TemporalLogic.STLCost original = parse("<> (output(0) <= 100.0)");
        AdaptiveSTLList<List<Double>> properties = new AdaptiveSTLList<>(List.of(original), LENGTH);
        List<TemporalLogic<List<Double>>> scheduled = List.copyOf(properties.getSTLProperties());
        // The original property is not the first one in the list
        assertEquals(2, scheduled.size());
        assertEquals(original, scheduled.get(1));
        assertEquals(List.of(original), properties.getInitialSTLProperties());
        try (NumericSULVerifier verifier = verifier(new ForkableCountingSUL(5.0, 0, null), properties)) {
            verifier.setParallelism(parallelism);
            List<List<Consumed>> logs = List.of(new ArrayList<>(), new ArrayList<>());
            for (int i = 0; i < scheduled.size(); i++) {
                // Only the instances in the list are known to the verifier
                add(verifier, RobustnessSearch.HILL_CLIMBING, scheduled.get(i), i, logs.get(i));
            }
            verifier.run();
            BestObservedInputs best = verifier.getBestObservedInputs();
            assertEquals(List.of(text(original)), formulas(best.targets()));
            assertEquals(expected(logs.get(1)), best.targets().get(0).observation());
            assertEquals(List.of("cost-0"), ids(best.otherCosts()));
            assertEquals(List.of(text(scheduled.get(0))), formulas(best.otherCosts()));
            assertEquals(expected(logs.get(0)), best.otherCosts().get(0).observation());
            // The strengthened formula has a lower score
            assertTrue(best.otherCosts().get(0).observation().robustness().orElseThrow()
                    < best.targets().get(0).observation().robustness().orElseThrow());
        }
    }

    @Test
    void schedulingAllThePropertiesKeepsTheOriginalOnesSeparate() throws Exception {
        TemporalLogic.STLCost original = parse("<> (output(0) <= 100.0)");
        AdaptiveSTLList<List<Double>> properties = new AdaptiveSTLList<>(List.of(original, VIOLATED, original), LENGTH);
        try (NumericSULVerifier verifier = verifier(new ForkableCountingSUL(5.0, 0, null), properties)) {
            verifier.addHillClimbingEQOracleAll(LENGTH, new Random(0), 40, 4, 2, false);
            VerificationResult<List<Double>> result = verifier.run();
            BestObservedInputs best = verifier.getBestObservedInputs();
            // The duplicate is the same property
            assertEquals(List.of("property-0", "property-1"), ids(best.targets()));
            assertEquals(List.of(text(original), text(VIOLATED)), formulas(best.targets()));
            assertEquals(Status.FINITE, best.targets().get(0).observation().status());
            // This property is falsified by model checking before its search starts, so it has no score
            assertEquals(List.of(VIOLATED), result.falsified());
            assertEquals(Status.NO_VALID_SCORE, best.targets().get(1).observation().status());
            assertEquals(List.of(text(SATISFIED)), formulas(best.otherCosts()));
        }
    }

    @Test
    void strengthenedFormulaEqualToAnotherOriginalPropertyIsThatProperty() throws Exception {
        // "[] (output(0) <= 100.0)" is also the strengthened formula of the first property
        AdaptiveSTLList<List<Double>> properties =
                new AdaptiveSTLList<>(List.of(parse("<> (output(0) <= 100.0)"), SATISFIED), LENGTH);
        List<Consumed> log = new ArrayList<>();
        try (NumericSULVerifier verifier = verifier(new ForkableCountingSUL(5.0, 0, null), properties)) {
            int index = properties.getSTLProperties().indexOf(SATISFIED);
            add(verifier, RobustnessSearch.HILL_CLIMBING, properties.getSTLProperties().get(index), index, log);
            verifier.run();
            BestObservedInputs best = verifier.getBestObservedInputs();
            assertEquals(Status.NO_VALID_SCORE, best.targets().get(0).observation().status());
            assertEquals(expected(log), best.targets().get(1).observation());
            assertEquals(List.of(), best.otherCosts());
        }
    }

    @Test
    void customCostsAreSeparated() throws Exception {
        // The same values as those of the original property, but not declared to be it
        Function<IOSignal<List<Double>>, Double> same = SATISFIED::apply;
        Function<IOSignal<List<Double>>, Double> shifted = signal -> SATISFIED.apply(signal) - 1000;
        List<Consumed> sameLog = new ArrayList<>();
        List<Consumed> shiftedLog = new ArrayList<>();
        try (NumericSULVerifier verifier = verifier(SATISFIED)) {
            add(verifier, RobustnessSearch.HILL_CLIMBING, same, 0, sameLog);
            add(verifier, RobustnessSearch.MUTATE_SELECT, shifted, 0, shiftedLog);
            add(verifier, RobustnessSearch.STEADY_STATE_GA, same, 0, sameLog);
            verifier.run();
            BestObservedInputs best = verifier.getBestObservedInputs();
            assertEquals(1, best.targets().size());
            assertEquals(Status.NO_VALID_SCORE, best.targets().get(0).observation().status());
            assertEquals(List.of("cost-0", "cost-1"), ids(best.otherCosts()));
            assertEquals(List.of(Optional.empty(), Optional.empty()), formulas(best.otherCosts()));
            assertEquals(expected(sameLog), best.otherCosts().get(0).observation());
            assertEquals(expected(shiftedLog), best.otherCosts().get(1).observation());
            assertTrue(best.otherCosts().get(1).observation().robustness().orElseThrow() < 0);
        }
    }

    /**
     * The example in site/docs/best-observed-inputs.md
     */
    @Test
    void documentedExample() throws Exception {
        List<Map<Character, Double>> outputMapper = List.of(Map.of('a', 3.0, 'b', 100.0));
        List<Character> largest = List.of('c');
        TemporalLogic.STLCost property = new STLFactory().parse("[] (output(0) <= 100.0)", INPUT_MAPPER, outputMapper, largest);
        NumericSULMapper mapper = new NumericSULMapper(INPUT_MAPPER, largest, outputMapper, new SimpleSignalMapper());
        try (NumericSULVerifier verifier = new NumericSULVerifier(new CountingNumericSUL(), 1.0, new StaticSTLList<>(List.of(property)), mapper)) {
            verifier.addHillClimbingEQOracleAll(4, new Random(0), 100, 5, 5, false);
            assertEquals(List.of(property), verifier.run().unresolved());
            BestObservation best = verifier.getBestObservedInputs().targets().get(0).observation();
            assertEquals(Status.FINITE, best.status());
            assertEquals(92.0, best.robustness().orElseThrow());
            assertEquals(Word.fromSymbols("c", "c", "c", "c"), best.executedInput().orElseThrow());
            assertEquals(Optional.empty(), best.requestedInput());
        }
    }

    @Test
    void ltlPropertiesAreReportedWithoutScores() throws Exception {
        try (NumericSULVerifier verifier = verifier(new ForkableCountingSUL(5.0, 0, null),
                new StopDisprovedEQOracle.StaticLTLList<>(List.of("[] (output == \"a\")", "[] (output == \"b\")")))) {
            BestObservedInputs best = verifier.getBestObservedInputs();
            assertEquals(List.of("property-0", "property-1"), ids(best.targets()));
            assertEquals(List.of(Optional.empty(), Optional.empty()), formulas(best.targets()));
            assertTrue(best.targets().stream().allMatch(entry -> entry.observation().status() == Status.NO_VALID_SCORE));
        }
    }

    @ParameterizedTest
    @MethodSource("searchesAndParallelism")
    void earlyTerminationIsReportedWithTheExecutedInputs(RobustnessSearch search, int parallelism) throws Exception {
        // The system terminates by "c", which has the largest output
        Alphabet<String> alphabet = Alphabets.fromArray("a", "b", "c");
        CompactMealy<String, Double> mealy = new CompactMealy<>(alphabet);
        int state = mealy.addInitialState();
        mealy.addTransition(state, "a", state, 1.0);
        mealy.addTransition(state, "b", state, 2.0);
        mealy.addTransition(state, "c", state, 5.0);
        PartialMealySUL sul = new PartialMealySUL(mealy, Map.of("c", 5.0), Set.of());
        List<Consumed> log = new ArrayList<>();
        try (NumericSULVerifier verifier = verifier(sul, new StaticSTLList<>(SATISFIED))) {
            verifier.setParallelism(parallelism);
            add(verifier, search, SATISFIED, 0, log);
            verifier.run();
            BestObservation best = verifier.getBestObservedInputs().targets().get(0).observation();
            assertEquals(expected(log), best);
            assertEquals(95.0, best.robustness().orElseThrow());
            Word<String> executed = best.executedInput().orElseThrow();
            assertEquals("c", executed.lastSymbol());
            assertFalse(executed.prefix(-1).asList().contains("c"));
            best.requestedInput().ifPresent(requested -> assertTrue(executed.isPrefixOf(requested) && !executed.equals(requested)));
            assertEquals(List.of(), sul.getViolations());
        }
    }

    @Test
    void observationsAreKeptAfterATimeout() throws Exception {
        List<Consumed> log = new ArrayList<>();
        List<Consumed> skipped = new ArrayList<>();
        try (NumericSULVerifier verifier = verifier(SATISFIED)) {
            add(verifier, RobustnessSearch.HILL_CLIMBING, SATISFIED, 0, log);
            // The next search is always skipped
            verifier.setTimeout(0);
            add(verifier, RobustnessSearch.HILL_CLIMBING, SATISFIED, 0, skipped);
            assertEquals(TerminationReason.TIMEOUT, verifier.run().reason());
            assertFalse(log.isEmpty());
            assertEquals(List.of(), skipped);
            assertEquals(expected(log), verifier.getBestObservedInputs().targets().get(0).observation());
        }
    }

    /**
     * Returns a cost function running an action when it receives the given number of scores.
     */
    private static Function<IOSignal<List<Double>>, Double> costWithAction(int calls, Runnable action) {
        int[] count = {0};
        return signal -> {
            if (++count[0] == calls) {
                action.run();
            }
            return SATISFIED.apply(signal);
        };
    }

    @Test
    void observationsAreKeptAfterAFailureOfTheSUL() throws Exception {
        List<Consumed> log = new ArrayList<>();
        boolean[] failing = {false};
        ForkableCountingSUL sul = new ForkableCountingSUL(5.0, 0, null) {
            @Override
            public IOSignal<List<Double>> execute(Word<List<Double>> input) throws InterruptedException {
                if (failing[0]) {
                    throw new SULException(new IllegalStateException("simulator error"));
                }
                return super.execute(input);
            }
        };
        try (NumericSULVerifier verifier = verifier(sul, new StaticSTLList<>(SATISFIED))) {
            add(verifier, RobustnessSearch.HILL_CLIMBING, costWithAction(5 * LENGTH, () -> failing[0] = true), 0, log);
            assertEquals(TerminationReason.EXECUTION_FAILURE, verifier.run().reason());
            assertFalse(log.isEmpty());
            assertEquals(expected(log), verifier.getBestObservedInputs().otherCosts().get(0).observation());
        }
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 4})
    void observationsAreKeptAfterAnInterruption(int parallelism) throws Exception {
        List<Consumed> log = new ArrayList<>();
        try (NumericSULVerifier verifier = verifier(SATISFIED)) {
            verifier.setParallelism(parallelism);
            add(verifier, RobustnessSearch.HILL_CLIMBING, costWithAction(5 * LENGTH, Thread.currentThread()::interrupt), 0, log);
            try {
                assertEquals(TerminationReason.EXECUTION_FAILURE, verifier.run().reason());
            } finally {
                assertTrue(Thread.interrupted());
            }
            assertFalse(log.isEmpty());
            assertEquals(expected(log), verifier.getBestObservedInputs().otherCosts().get(0).observation());
        }
    }

    @Test
    void observationsAreKeptAfterAnException() throws Exception {
        List<Consumed> log = new ArrayList<>();
        try (NumericSULVerifier verifier = verifier(SATISFIED)) {
            add(verifier, RobustnessSearch.HILL_CLIMBING, costWithAction(5 * LENGTH, () -> {
                throw new IllegalStateException("wrong cost function");
            }), 0, log);
            assertThrows(IllegalStateException.class, verifier::run);
            assertFalse(log.isEmpty());
            assertEquals(expected(log), verifier.getBestObservedInputs().otherCosts().get(0).observation());
        }
    }

    @Test
    void snapshotsAreImmutableAndEachRunStartsFromScratch() throws Exception {
        List<Consumed> log = new ArrayList<>();
        try (NumericSULVerifier verifier = verifier(SATISFIED)) {
            add(verifier, RobustnessSearch.HILL_CLIMBING, SATISFIED, 0, log);
            BestObservedInputs before = verifier.getBestObservedInputs();
            assertEquals(expected(List.of()), before.targets().get(0).observation());
            verifier.run();
            BestObservedInputs after = verifier.getBestObservedInputs();
            assertEquals(expected(log), after.targets().get(0).observation());
            assertEquals(after, verifier.getBestObservedInputs());
            assertEquals(expected(List.of()), before.targets().get(0).observation());
            assertThrows(UnsupportedOperationException.class, () -> after.targets().clear());

            // The learning algorithm cannot be started again, but the former observations are already discarded
            assertThrows(IllegalStateException.class, verifier::run);
            assertEquals(before, verifier.getBestObservedInputs());
            assertEquals(expected(log), after.targets().get(0).observation());
        }
    }

    @Test
    void repeatedRunsAreRecordedSeparately() throws Exception {
        // The registry is reset by each run. The identifiers are not changed.
        ObservationRegistry registry = new ObservationRegistry(new StaticSTLList<>(List.of(VIOLATED, SATISFIED)));
        Function<IOSignal<List<Double>>, Double> custom = signal -> 0.0;
        var recorder = registry.recorderFor(custom);
        BestObservedInputs first = registry.snapshot();
        registry.reset();
        assertSame(recorder, registry.recorderFor(custom));
        assertEquals(first, registry.snapshot());
        assertEquals(List.of("property-0", "property-1"), ids(first.targets()));
        assertEquals(List.of("cost-0"), ids(first.otherCosts()));

        // Two verifiers with the same seeds have the same observations
        List<BestObservedInputs> results = new ArrayList<>();
        for (int i = 0; i < 2; i++) {
            try (NumericSULVerifier verifier = verifier(VIOLATED, SATISFIED)) {
                add(verifier, RobustnessSearch.GENERATIONAL_GA, VIOLATED, 0, new ArrayList<>());
                add(verifier, RobustnessSearch.SIMULATED_ANNEALING, SATISFIED, 1, new ArrayList<>());
                verifier.run();
                results.add(verifier.getBestObservedInputs());
            }
        }
        assertEquals(results.get(0), results.get(1));
    }
}
