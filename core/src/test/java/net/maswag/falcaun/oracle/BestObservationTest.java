package net.maswag.falcaun.oracle;

import de.learnlib.exception.SULException;
import de.learnlib.query.DefaultQuery;
import de.learnlib.sul.SUL;
import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.Alphabets;
import net.automatalib.automaton.transducer.impl.CompactMealy;
import net.automatalib.word.Word;
import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import net.maswag.falcaun.PartialMealySUL;
import net.maswag.falcaun.PrefixExecution;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.oracle.BestObservation.Status;
import net.maswag.falcaun.oracle.LoggingRobustnessOracle.Consumed;
import net.maswag.falcaun.signal.IOSignal;
import net.maswag.falcaun.signal.IOSignalPiece;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.TemporalLogic;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.OptionalDouble;
import java.util.Random;
import java.util.Set;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.TimeUnit;
import java.util.function.Function;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Tests of the observations recorded by {@link RobustnessOracle}.
 */
class BestObservationTest {
    private static final Alphabet<String> ALPHABET = Alphabets.fromArray("a", "b", "c");
    private static final InputMapper INPUT_MAPPER = new ScalarInputMapper(0.0, 1.0, 2.0);
    private static final List<Map<Character, Double>> OUTPUT_MAPPER =
            Collections.singletonList(Map.of('a', 1.5, 'b', 3.5));
    private static final List<Character> LARGEST = Collections.singletonList('c');
    private static final NumericSULMapper MAPPER =
            new NumericSULMapper(INPUT_MAPPER, LARGEST, OUTPUT_MAPPER, new SimpleSignalMapper());
    private static final TemporalLogic.STLCost BELOW =
            new STLFactory().parse("[] (output(0) <= 3.5)", INPUT_MAPPER, OUTPUT_MAPPER, LARGEST);
    /**
     * The sum of the inputs, i.e., 0, 1, and 2 for a, b, and c
     */
    private static final Function<IOSignal<List<Double>>, Double> INPUT_SUM =
            signal -> signal.getInputSignal().stream().mapToDouble(x -> x.get(0)).sum();

    private static Word<String> word(String symbols) {
        return Word.fromArray(symbols.split(""), 0, symbols.length());
    }

    /**
     * A system with the outputs 1.0, 2.0, and 5.0 for a, b, and c. All the inputs are available.
     */
    private static CompactMealy<String, Double> loop() {
        CompactMealy<String, Double> mealy = new CompactMealy<>(ALPHABET);
        int state = mealy.addInitialState();
        mealy.addTransition(state, "a", state, 1.0);
        mealy.addTransition(state, "b", state, 2.0);
        mealy.addTransition(state, "c", state, 5.0);
        return mealy;
    }

    private static PartialMealySUL sul() {
        return new PartialMealySUL(loop(), Map.of(), Set.of());
    }

    private static double score(RobustnessOracle oracle, String input) {
        return oracle.processQueryWithCost(new DefaultQuery<>(word(input)));
    }

    private static BestObservation best(int count, Status status, double robustness, String executed) {
        return new BestObservation(count, status, OptionalDouble.of(robustness), Optional.of(word(executed)), Optional.empty());
    }

    /**
     * Scores the inputs a, b, and c by the given values.
     */
    private static BestObservation observe(String inputs, double a, double b, double c) {
        try (NumericMembershipOracle owner = new NumericMembershipOracle(sul(), MAPPER)) {
            double[] scores = {a, b, c};
            RobustnessOracle oracle = owner.registerCostFunction(
                    signal -> scores[signal.getInputSignal().lastSymbol().get(0).intValue()]);
            for (String input : inputs.split("")) {
                score(oracle, input);
            }
            return oracle.getBestObservation();
        }
    }

    @Test
    void lowestScoreIsKept() {
        // Also if all the scores are positive
        assertEquals(best(3, Status.FINITE, 1.0, "b"), observe("abc", 3.0, 1.0, 2.0));
        assertEquals(best(3, Status.FINITE, -2.0, "c"), observe("abc", 3.0, 1.0, -2.0));
        // A cached score is counted again
        assertEquals(best(4, Status.FINITE, 1.0, "b"), observe("abab", 3.0, 1.0, 2.0));
    }

    @Test
    void firstOfTheEqualScoresIsKept() {
        assertEquals(best(3, Status.FINITE, 1.0, "b"), observe("cba", 1.0, 1.0, 2.0));
        assertEquals(best(2, Status.FINITE, 0.0, "a"), observe("ab", 0.0, -0.0, 2.0));
    }

    @Test
    void nanIsIgnored() {
        assertEquals(best(1, Status.FINITE, 1.0, "b"), observe("abca", Double.NaN, 1.0, Double.NaN));
        assertEquals(BestObservation.NONE, observe("abc", Double.NaN, Double.NaN, Double.NaN));
        assertEquals(Status.NO_VALID_SCORE, BestObservation.NONE.status());
    }

    @Test
    void infiniteScoresAreDistinguished() {
        double inf = Double.POSITIVE_INFINITY;
        assertEquals(best(3, Status.POSITIVE_INFINITY, inf, "b"), observe("bab", inf, inf, inf));
        assertEquals(best(3, Status.FINITE, 7.0, "c"), observe("abc", inf, inf, 7.0));
        assertEquals(best(3, Status.NEGATIVE_INFINITY, -inf, "b"), observe("abc", -7.0, -inf, inf));
    }

    @Test
    void inconsistentObservationsAreRejected() {
        assertThrows(IllegalArgumentException.class, () -> best(1, Status.FINITE, Double.POSITIVE_INFINITY, "a"));
        assertThrows(IllegalArgumentException.class, () -> best(1, Status.FINITE, Double.NaN, "a"));
        assertThrows(IllegalArgumentException.class, () -> best(0, Status.FINITE, 1.0, "a"));
        assertThrows(IllegalArgumentException.class, () -> best(-1, Status.FINITE, 1.0, "a"));
        assertThrows(IllegalArgumentException.class, () -> finite(Word.epsilon(), Optional.empty()));
        // The requested word must be a proper extension of the executed one
        for (String requested : List.of("ab", "a", "bab")) {
            assertThrows(IllegalArgumentException.class, () -> finite(word("ab"), Optional.of(word(requested))), requested);
        }
        assertEquals(word("aba"), finite(word("ab"), Optional.of(word("aba"))).requestedInput().orElseThrow());
        // Without any score
        assertThrows(IllegalArgumentException.class, () -> none(-1, Optional.empty()));
        assertThrows(IllegalArgumentException.class, () -> none(1, Optional.empty()));
        assertThrows(IllegalArgumentException.class, () -> none(0, Optional.of(word("a"))));
        assertEquals(BestObservation.NONE, none(0, Optional.empty()));
    }

    private static BestObservation finite(Word<String> executed, Optional<Word<String>> requested) {
        return new BestObservation(1, Status.FINITE, OptionalDouble.of(1.0), Optional.of(executed), requested);
    }

    private static BestObservation none(int count, Optional<Word<String>> requested) {
        return new BestObservation(count, Status.NO_VALID_SCORE, OptionalDouble.empty(), Optional.empty(), requested);
    }

    @Test
    void cachedPrefixIsReportedAsTheQueriedPrefix() {
        PartialMealySUL sul = sul();
        try (NumericMembershipOracle owner = new NumericMembershipOracle(sul, MAPPER)) {
            RobustnessOracle longer = owner.registerCostFunction(BELOW);
            RobustnessOracle oracle = owner.registerCostFunction(BELOW);
            score(longer, "abc");
            // The robustness of the prefixes, and that for the other oracle, are not requested
            assertEquals(best(1, Status.FINITE, -1.5, "abc"), longer.getBestObservation());
            assertEquals(BestObservation.NONE, oracle.getBestObservation());
            assertEquals(1.5, score(oracle, "ab"));
            assertEquals(1, sul.getExecutionCount());
            assertEquals(best(1, Status.FINITE, 1.5, "ab"), oracle.getBestObservation());
        }
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 4})
    void terminatedWordIsReportedAsTheExecutedPrefix(int parallelism) {
        // The system terminates by "c"
        PartialMealySUL sul = new PartialMealySUL(loop(), Map.of("c", 5.0), Set.of());
        try (NumericMembershipOracle owner = new NumericMembershipOracle(sul, MAPPER)) {
            owner.setParallelism(parallelism);
            RobustnessOracle oracle = owner.registerCostFunction(BELOW);
            oracle.prefetch(List.of(word("aca"), word("bb")));
            score(oracle, "aca");
            BestObservation expected = new BestObservation(1, Status.FINITE, OptionalDouble.of(-1.5),
                    Optional.of(word("ac")), Optional.of(word("aca")));
            assertEquals(expected, oracle.getBestObservation());
            // The same executed word is requested directly later. The first request is kept.
            score(oracle, "ac");
            assertEquals(word("aca"), oracle.getBestObservation().requestedInput().orElseThrow());
            assertEquals(2, oracle.getBestObservation().scoreCount());
            // The former observation is not changed
            assertEquals(1, expected.scoreCount());
        }
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 4})
    void onlyAdmissibleWordsAreReported(int parallelism) {
        PartialMealySUL sul = new PartialMealySUL(PartialMealySUL.robot(ALPHABET), Map.of(), Set.of());
        try (NumericMembershipOracle owner = new NumericMembershipOracle(sul, MAPPER,
                new DFAAdmissibleLanguage<>(PartialMealySUL.domain(sul.getMealy(), true)))) {
            owner.setParallelism(parallelism);
            RobustnessOracle oracle = owner.registerCostFunction(BELOW);
            List<String> inputs = List.of("b", "aba", "aa", "abc", "ca");
            oracle.prefetch(inputs.stream().map(BestObservationTest::word).toList());
            for (String inadmissible : List.of("b", "aa", "ca")) {
                assertThrows(IllegalArgumentException.class, () -> score(oracle, inadmissible));
            }
            assertThrows(IllegalArgumentException.class, () -> oracle.processQueryWithCost(new DefaultQuery<>(Word.epsilon())));
            // Membership queries are not scores
            owner.answerQuery(word("aa"));
            assertEquals(BestObservation.NONE, oracle.getBestObservation());

            score(oracle, "aba");
            assertEquals(best(1, Status.FINITE, 1.5, "aba"), oracle.getBestObservation());
            score(oracle, "abc");
            assertEquals(best(2, Status.FINITE, -1.5, "abc"), oracle.getBestObservation());
            assertEquals(List.of(), sul.getViolations());
        }
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 4})
    void failedQueriesAreNotReported(int parallelism) {
        PartialMealySUL sul = new PartialMealySUL(loop(), Map.of(), Set.of("c"));
        try (NumericMembershipOracle owner = new NumericMembershipOracle(sul, MAPPER)) {
            owner.setParallelism(parallelism);
            RobustnessOracle oracle = owner.registerCostFunction(BELOW);
            oracle.prefetch(List.of(word("ab"), word("ac"), word("aa")));
            score(oracle, "ab");
            assertThrows(SULException.class, () -> score(oracle, "ac"));
            assertEquals(best(1, Status.FINITE, 1.5, "ab"), oracle.getBestObservation());
            score(oracle, "aa");
            assertEquals(2, oracle.getBestObservation().scoreCount());
        }
    }

    @Test
    void unusedPrefetchedWinnerIsNotReported() {
        PartialMealySUL sul = sul();
        try (NumericMembershipOracle owner = new NumericMembershipOracle(sul, MAPPER)) {
            owner.setParallelism(4);
            RobustnessOracle oracle = owner.registerCostFunction(BELOW);
            oracle.prefetch(List.of(word("aa"), word("cc"), word("bb")));
            assertEquals(3, sul.getExecutionCount());
            assertEquals(BestObservation.NONE, oracle.getBestObservation());
            score(oracle, "aa");
            assertEquals(best(1, Status.FINITE, 2.5, "aa"), oracle.getBestObservation());
            assertEquals(3, sul.getExecutionCount());
        }
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 4})
    void candidateDisagreeingWithTheHypothesisIsReported(int parallelism) {
        // The hypothesis is wrong for all the inputs, so the search stops at the first candidate
        CompactMealy<String, String> hypothesis = new CompactMealy<>(ALPHABET);
        int state = hypothesis.addInitialState();
        ALPHABET.forEach(symbol -> hypothesis.addTransition(state, symbol, state, "wrong"));
        PartialMealySUL sul = sul();
        try (NumericMembershipOracle owner = new NumericMembershipOracle(sul, MAPPER)) {
            owner.setParallelism(parallelism);
            RobustnessOracle oracle = owner.registerCostFunction(BELOW);
            List<Consumed> log = new ArrayList<>();
            var cex = new HillClimbingEQOracle(new LoggingRobustnessOracle(oracle, log), 3, new Random(0), 10, 4, 2, false)
                    .findCounterExample(hypothesis, ALPHABET);
            assertNotNull(cex);
            assertEquals(1, log.size());
            // In parallel, the other candidates are executed but not used
            assertEquals(parallelism > 1, sul.getExecutionCount() > 1);
            assertEquals(1, oracle.getBestObservation().scoreCount());
            assertEquals(cex.getInput(), oracle.getBestObservation().executedInput().orElseThrow());
            assertEquals(log.get(0).robustness(), oracle.getBestObservation().robustness().orElseThrow());
        }
    }

    @Test
    void rejectedAnnealingCandidatesAreCounted() {
        try (NumericMembershipOracle owner = new NumericMembershipOracle(sul(), MAPPER)) {
            RobustnessOracle oracle = owner.registerCostFunction(INPUT_SUM);
            List<Consumed> log = new ArrayList<>();
            // The temperature is so low that all the candidates worse than the source are rejected
            SAEQOracle annealing = new SAEQOracle(new LoggingRobustnessOracle(oracle, log), 2, new Random(0), 1, 1, 1, false, 1e-9);
            annealing.symbolList = List.of("a", "b", "c");
            assertEquals(List.of(), annealing.createNextGeneration(List.of(word("aa"))));
            // The source and its neighbors
            assertEquals(Set.of(word("aa"), word("ab"), word("ac"), word("ba"), word("ca")),
                    Set.copyOf(log.stream().map(Consumed::executed).toList()));
            assertEquals(5, log.size());
            assertEquals(best(5, Status.FINITE, 0.0, "aa"), oracle.getBestObservation());
        }
    }

    /**
     * A SUL whose forks finish the execution of the first word after those of all the other words.
     */
    private static final class FirstWordLastSUL extends PartialMealySUL {
        private final Word<String> first;
        private final CountDownLatch others;
        private final List<Word<String>> completed;

        FirstWordLastSUL(Word<String> first, CountDownLatch others, List<Word<String>> completed) {
            super(loop(), Map.of(), Set.of());
            this.first = first;
            this.others = others;
            this.completed = completed;
        }

        @Override
        public PrefixExecution executePrefix(Word<List<Double>> input) throws InterruptedException, ExecutionException {
            PrefixExecution execution = super.executePrefix(input);
            Word<String> word = Word.fromList(input.stream().map(x -> ALPHABET.getSymbol(x.get(0).intValue())).toList());
            if (word.equals(first)) {
                assertTrue(others.await(30, TimeUnit.SECONDS));
            }
            completed.add(word);
            others.countDown();
            return execution;
        }

        @Override
        public SUL<List<Double>, IOSignalPiece<List<Double>>> fork() {
            return new FirstWordLastSUL(first, others, completed);
        }
    }

    @Test
    void completionOrderDoesNotMatter() {
        List<Word<String>> inputs = List.of(word("ab"), word("ba"), word("bb"), word("aab"));
        List<Word<String>> completed = Collections.synchronizedList(new ArrayList<>());
        try (NumericMembershipOracle owner = new NumericMembershipOracle(
                new FirstWordLastSUL(inputs.get(0), new CountDownLatch(inputs.size() - 1), completed), MAPPER)) {
            owner.setParallelism(2);
            RobustnessOracle oracle = owner.registerCostFunction(BELOW);
            oracle.prefetch(inputs);
            assertEquals(inputs.get(0), completed.get(inputs.size() - 1));
            inputs.forEach(input -> oracle.processQueryWithCost(new DefaultQuery<>(input)));
            assertEquals(inputs.size(), completed.size());
            // All the scores are equal. The first one in the logical order is reported although it is completed last.
            assertEquals(best(4, Status.FINITE, 1.5, "ab"), oracle.getBestObservation());
        }
    }

    @Test
    void sharedRecorderFollowsTheOrderOverTheOracles() {
        BestObservationRecorder recorder = new BestObservationRecorder();
        try (NumericMembershipOracle owner = new NumericMembershipOracle(sul(), MAPPER)) {
            RobustnessOracle first = owner.registerCostFunction(BELOW, recorder);
            RobustnessOracle second = owner.registerCostFunction(BELOW, recorder);
            score(second, "ab");
            score(first, "ba");
            assertEquals(best(2, Status.FINITE, 1.5, "ab"), recorder.getBest());
            recorder.reset();
            assertEquals(BestObservation.NONE, recorder.getBest());
        }
    }
}
