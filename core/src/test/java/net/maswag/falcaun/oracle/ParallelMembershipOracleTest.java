package net.maswag.falcaun.oracle;

import de.learnlib.exception.SULException;
import de.learnlib.query.DefaultQuery;
import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.Alphabets;
import net.automatalib.automaton.transducer.impl.CompactMealy;
import net.automatalib.word.Word;
import net.automatalib.word.WordBuilder;
import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import net.maswag.falcaun.CountingNumericSUL;
import net.maswag.falcaun.ForkableCountingSUL;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.TemporalLogic;
import org.junit.jupiter.api.Test;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.concurrent.atomic.AtomicReference;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Tests of the parallel execution of {@link NumericMembershipOracle} on the forks of the SUL.
 */
class ParallelMembershipOracleTest {
    private static final double EPS = 1e-9;
    private static final InputMapper INPUT_MAPPER = new ScalarInputMapper(0.0, 1.0, 2.5);
    private static final List<Map<Character, Double>> OUTPUT_MAPPER =
            Collections.singletonList(Map.of('a', 1.5, 'b', 3.0));
    private static final List<Character> LARGEST = Collections.singletonList('c');
    private static final NumericSULMapper MAPPER =
            new NumericSULMapper(INPUT_MAPPER, LARGEST, OUTPUT_MAPPER, new SimpleSignalMapper());
    private static final List<String> SYMBOLS = List.of("a", "b", "c");

    private static Word<String> word(String... symbols) {
        return Word.fromSymbols(symbols);
    }

    private static List<Word<String>> randomWords(Random random, int count) {
        List<Word<String>> words = new ArrayList<>();
        for (int i = 0; i < count; i++) {
            int length = 1 + random.nextInt(4);
            List<String> symbols = new ArrayList<>();
            for (int j = 0; j < length; j++) {
                symbols.add(SYMBOLS.get(random.nextInt(SYMBOLS.size())));
            }
            words.add(Word.fromList(symbols));
        }
        // Duplicates and prefixes of other words in the same batch
        words.add(words.get(0));
        words.add(words.get(1).prefix(1));
        return words;
    }

    private static List<Word<String>> answer(NumericMembershipOracle oracle, List<Word<String>> inputs) {
        List<DefaultQuery<String, Word<String>>> queries = inputs.stream()
                .map(w -> new DefaultQuery<String, Word<String>>(w.prefix(w.size() / 2), w.suffix(w.size() - w.size() / 2), (Word<String>) null))
                .toList();
        oracle.processQueries(queries);
        return queries.stream().map(DefaultQuery::getOutput).toList();
    }

    @Test
    void parallelAnswersEqualSequentialAnswers() {
        List<Word<String>> inputs = randomWords(new Random(1), 40);
        ForkableCountingSUL sequentialSUL = new ForkableCountingSUL(7.0, 0, null);
        ForkableCountingSUL parallelSUL = new ForkableCountingSUL(7.0, 0, null);
        try (NumericMembershipOracle sequential = new NumericMembershipOracle(sequentialSUL, MAPPER);
             NumericMembershipOracle parallel = new NumericMembershipOracle(parallelSUL, MAPPER)) {
            parallel.setParallelism(4);
            assertTrue(parallel.isParallel());
            assertFalse(sequential.isParallel());

            assertEquals(answer(sequential, inputs), answer(parallel, inputs));
            // Prefixes and duplicates are not executed separately
            assertTrue(parallelSUL.getExecutionCount() <= sequentialSUL.getExecutionCount());
            // The executions are done by the forks only
            assertTrue(parallelSUL.getShared().getExecutingThreads().stream().allMatch(t -> t.startsWith("falcaun-sul-")));
            assertTrue(parallelSUL.getShared().getForkCount().get() <= 4);
            // All the answers are cached
            int executed = parallelSUL.getExecutionCount();
            assertEquals(answer(sequential, inputs), answer(parallel, inputs));
            assertEquals(executed, parallelSUL.getExecutionCount());
        }
    }

    @Test
    void nonForkableSULIsExecutedSequentially() {
        List<Word<String>> inputs = randomWords(new Random(2), 10);
        CountingNumericSUL sequentialSUL = new CountingNumericSUL();
        CountingNumericSUL parallelSUL = new CountingNumericSUL();
        try (NumericMembershipOracle sequential = new NumericMembershipOracle(sequentialSUL, MAPPER);
             NumericMembershipOracle parallel = new NumericMembershipOracle(parallelSUL, MAPPER)) {
            parallel.setParallelism(4);
            assertFalse(parallel.isParallel());
            assertEquals(answer(sequential, inputs), answer(parallel, inputs));
            assertEquals(sequentialSUL.getEvents(), parallelSUL.getEvents());
            assertEquals(sequentialSUL.getExecutedInputs(), parallelSUL.getExecutedInputs());
        }
    }

    @Test
    void executionsRunConcurrently() {
        final long delay = 300;
        ForkableCountingSUL sul = new ForkableCountingSUL(7.0, delay, null);
        List<Word<String>> inputs = List.of(word("a", "a"), word("a", "b"), word("a", "c"), word("b", "a"),
                word("b", "b"), word("b", "c"), word("c", "a"), word("c", "b"));
        try (NumericMembershipOracle oracle = new NumericMembershipOracle(sul, MAPPER)) {
            oracle.setParallelism(4);
            long start = System.nanoTime();
            answer(oracle, inputs);
            double elapsedMillis = (System.nanoTime() - start) / 1e6;
            assertEquals(4, sul.getShared().getMaxActive().get());
            assertEquals(8, sul.getExecutionCount());
            // 8 executions of 300 ms on 4 forks take about 600 ms instead of 2400 ms
            assertTrue(elapsedMillis < 0.6 * inputs.size() * delay, "elapsed " + elapsedMillis + " ms");
        }
    }

    @Test
    void failureKeepsTheSuccessfulExecutions() {
        // The input 'c' (2.5) makes the execution fail
        ForkableCountingSUL sul = new ForkableCountingSUL(7.0, 0, 2.5);
        try (NumericMembershipOracle oracle = new NumericMembershipOracle(sul, MAPPER)) {
            oracle.setParallelism(3);
            List<Word<String>> inputs = List.of(word("a", "b"), word("b", "c"), word("b", "b"), word("c"));
            SULException e = assertThrows(SULException.class, () -> answer(oracle, inputs));
            // The failure of the first failed word in the batch is reported
            assertTrue(e.getCause().getMessage().contains("abstract input " + word("b", "c") + " "), e.getCause().getMessage());
            int executed = sul.getExecutionCount();
            assertEquals(4, executed);
            // The successful executions are cached
            assertEquals(word("a", "a"), oracle.answerQuery(word("a", "b")));
            assertEquals(word("a", "b"), oracle.answerQuery(word("b", "b")));
            assertEquals(executed, sul.getExecutionCount());
        }
    }

    @Test
    void forksAreClosedOnTheirThreads() {
        ForkableCountingSUL sul = new ForkableCountingSUL(7.0, 50, null);
        NumericMembershipOracle oracle = new NumericMembershipOracle(sul, MAPPER);
        oracle.setParallelism(3);
        answer(oracle, randomWords(new Random(3), 12));
        int forks = sul.getShared().getForkCount().get();
        assertTrue(forks >= 2 && forks <= 3, "forks: " + forks);
        oracle.shutdown();
        List<String> closing = sul.getShared().getClosingThreads();
        assertEquals(forks, closing.size());
        assertEquals(forks, closing.stream().distinct().count());
        assertTrue(closing.stream().allMatch(t -> t.startsWith("falcaun-sul-")), closing.toString());
        // The forks are created again for later parallel executions
        answer(oracle, List.of(word("c", "c", "c"), word("c", "c", "b"), word("c", "c", "a")));
        assertTrue(sul.getShared().getForkCount().get() > forks);
        oracle.close();
        assertEquals(sul.getShared().getForkCount().get(), sul.getShared().getClosingThreads().size());
    }

    @Test
    void changingParallelismClosesTheForks() {
        ForkableCountingSUL sul = new ForkableCountingSUL(7.0, 0, null);
        try (NumericMembershipOracle oracle = new NumericMembershipOracle(sul, MAPPER)) {
            oracle.setParallelism(2);
            answer(oracle, List.of(word("a"), word("b"), word("c")));
            int forks = sul.getShared().getForkCount().get();
            oracle.setParallelism(1);
            assertEquals(forks, sul.getShared().getClosingThreads().size());
            assertFalse(oracle.isParallel());
            // The sequential executions use the original SUL on this thread
            answer(oracle, List.of(word("a", "a"), word("b", "b")));
            List<String> threads = sul.getShared().getExecutingThreads();
            assertEquals(Thread.currentThread().getName(), threads.get(threads.size() - 1));
        }
    }

    @Test
    void prefetchedRobustnessEqualsSequentialRobustness() {
        TemporalLogic.STLCost below3 = new STLFactory().parse("[] (output(0) <= 3.0)", INPUT_MAPPER, OUTPUT_MAPPER, LARGEST);
        List<Word<String>> inputs = randomWords(new Random(4), 20);
        ForkableCountingSUL sequentialSUL = new ForkableCountingSUL(7.0, 0, null);
        ForkableCountingSUL parallelSUL = new ForkableCountingSUL(7.0, 0, null);
        try (NumericMembershipOracle sequential = new NumericMembershipOracle(sequentialSUL, MAPPER);
             NumericMembershipOracle parallel = new NumericMembershipOracle(parallelSUL, MAPPER)) {
            parallel.setParallelism(4);
            RobustnessOracle sequentialCost = sequential.registerCostFunction(below3);
            RobustnessOracle parallelCost = parallel.registerCostFunction(below3);
            assertEquals(4, parallelCost.getParallelism());
            assertEquals(1, sequentialCost.getParallelism());

            parallelCost.prefetch(inputs);
            int prefetched = parallelSUL.getExecutionCount();
            assertEquals(prefetched, parallelCost.getEvaluateCount());
            for (Word<String> input : inputs) {
                DefaultQuery<String, Word<String>> sequentialQuery = new DefaultQuery<>(input);
                DefaultQuery<String, Word<String>> parallelQuery = new DefaultQuery<>(input);
                assertEquals(sequentialCost.processQueryWithCost(sequentialQuery),
                        parallelCost.processQueryWithCost(parallelQuery), EPS);
                assertEquals(sequentialQuery.getOutput(), parallelQuery.getOutput());
            }
            // The prefetched words are not executed again. The prefixes of other words are not executed separately.
            assertEquals(prefetched, parallelSUL.getExecutionCount());
            assertTrue(parallelCost.getEvaluateCount() <= sequentialCost.getEvaluateCount());
            // Prefetching cached words does nothing
            parallelCost.prefetch(inputs);
            assertEquals(prefetched, parallelSUL.getExecutionCount());
        }
    }

    @Test
    void prefetchIsNoOpWithoutParallelism() {
        TemporalLogic.STLCost below3 = new STLFactory().parse("[] (output(0) <= 3.0)", INPUT_MAPPER, OUTPUT_MAPPER, LARGEST);
        ForkableCountingSUL sul = new ForkableCountingSUL(7.0, 0, null);
        try (NumericMembershipOracle oracle = new NumericMembershipOracle(sul, MAPPER)) {
            RobustnessOracle cost = oracle.registerCostFunction(below3);
            cost.prefetch(List.of(word("a"), word("b"), word("c")));
            assertEquals(0, sul.getExecutionCount());
            assertEquals(0, cost.getEvaluateCount());
        }
    }

    @Test
    void failureOfPrefetchedWordIsThrownWhenTheWordIsQueried() {
        TemporalLogic.STLCost below3 = new STLFactory().parse("[] (output(0) <= 3.0)", INPUT_MAPPER, OUTPUT_MAPPER, LARGEST);
        // The input 'c' (2.5) makes the execution fail
        ForkableCountingSUL sequentialSUL = new ForkableCountingSUL(7.0, 0, 2.5);
        ForkableCountingSUL parallelSUL = new ForkableCountingSUL(7.0, 0, 2.5);
        List<Word<String>> inputs = List.of(word("a", "b"), word("c"), word("b", "b"));
        try (NumericMembershipOracle sequential = new NumericMembershipOracle(sequentialSUL, MAPPER);
             NumericMembershipOracle parallel = new NumericMembershipOracle(parallelSUL, MAPPER)) {
            parallel.setParallelism(4);
            RobustnessOracle sequentialCost = sequential.registerCostFunction(below3);
            RobustnessOracle parallelCost = parallel.registerCostFunction(below3);
            // The failure is not thrown by the speculative execution
            parallelCost.prefetch(inputs);
            assertEquals(3, parallelSUL.getExecutionCount());
            assertEquals(2, parallelCost.getEvaluateCount());

            assertEquals(sequentialCost.processQueryWithCost(new DefaultQuery<>(inputs.get(0))),
                    parallelCost.processQueryWithCost(new DefaultQuery<>(inputs.get(0))), EPS);
            // The failure is thrown when the word is queried, as in the sequential execution, without executing it again
            SULException sequentialFailure = assertThrows(SULException.class,
                    () -> sequentialCost.processQueryWithCost(new DefaultQuery<>(inputs.get(1))));
            SULException parallelFailure = assertThrows(SULException.class,
                    () -> parallelCost.processQueryWithCost(new DefaultQuery<>(inputs.get(1))));
            assertEquals(sequentialFailure.getCause().getMessage(), parallelFailure.getCause().getMessage());
            assertEquals(3, parallelSUL.getExecutionCount());
            assertEquals(sequentialCost.processQueryWithCost(new DefaultQuery<>(inputs.get(2))),
                    parallelCost.processQueryWithCost(new DefaultQuery<>(inputs.get(2))), EPS);
            assertEquals(sequentialCost.getEvaluateCount(), parallelCost.getEvaluateCount());
            assertEquals(3, parallelSUL.getExecutionCount());
        }
    }

    /**
     * A hypothesis outputting "a" for every input.
     */
    private static CompactMealy<String, String> constantHypothesis() {
        Alphabet<String> alphabet = Alphabets.fromList(SYMBOLS);
        CompactMealy<String, String> hypothesis = new CompactMealy<>(alphabet);
        int state = hypothesis.addInitialState();
        for (String symbol : SYMBOLS) {
            hypothesis.addTransition(state, symbol, state, "a");
        }
        return hypothesis;
    }

    @Test
    void cornerCaseCounterexampleBeforeFailureIsFound() {
        // "a a" is consistent with the hypothesis, "b b" is a counterexample, and "c" fails
        List<Word<String>> samples = List.of(word("a", "a"), word("b", "b"), word("c"));
        ForkableCountingSUL sequentialSUL = new ForkableCountingSUL(7.0, 0, 2.5);
        ForkableCountingSUL parallelSUL = new ForkableCountingSUL(7.0, 0, 2.5);
        try (NumericMembershipOracle sequential = new NumericMembershipOracle(sequentialSUL, MAPPER);
             NumericMembershipOracle parallel = new NumericMembershipOracle(parallelSUL, MAPPER)) {
            parallel.setParallelism(4);
            MealyFixedSetEQOracle sequentialEQ = new MealyFixedSetEQOracle(sequential);
            MealyFixedSetEQOracle parallelEQ = new MealyFixedSetEQOracle(parallel);
            sequentialEQ.addAll(samples);
            parallelEQ.addAll(samples);
            var expected = sequentialEQ.findCounterExample(constantHypothesis(), SYMBOLS);
            var actual = parallelEQ.findCounterExample(constantHypothesis(), SYMBOLS);
            assertNotNull(expected);
            assertEquals(expected, actual);
            assertEquals(sequentialEQ.getEvaluateCount(), parallelEQ.getEvaluateCount());
            // The failing word is executed only speculatively
            assertEquals(2, sequentialSUL.getExecutionCount());
            assertEquals(3, parallelSUL.getExecutionCount());
        }
    }

    @Test
    void cornerCaseFailureBeforeCounterexampleIsThrown() {
        List<Word<String>> samples = List.of(word("a", "a"), word("c"), word("b", "b"));
        ForkableCountingSUL sequentialSUL = new ForkableCountingSUL(7.0, 0, 2.5);
        ForkableCountingSUL parallelSUL = new ForkableCountingSUL(7.0, 0, 2.5);
        try (NumericMembershipOracle sequential = new NumericMembershipOracle(sequentialSUL, MAPPER);
             NumericMembershipOracle parallel = new NumericMembershipOracle(parallelSUL, MAPPER)) {
            parallel.setParallelism(4);
            MealyFixedSetEQOracle sequentialEQ = new MealyFixedSetEQOracle(sequential);
            MealyFixedSetEQOracle parallelEQ = new MealyFixedSetEQOracle(parallel);
            sequentialEQ.addAll(samples);
            parallelEQ.addAll(samples);
            assertThrows(SULException.class, () -> sequentialEQ.findCounterExample(constantHypothesis(), SYMBOLS));
            assertThrows(SULException.class, () -> parallelEQ.findCounterExample(constantHypothesis(), SYMBOLS));
            assertEquals(sequentialEQ.getEvaluateCount(), parallelEQ.getEvaluateCount());
        }
    }

    @Test
    void forkFailureIsAFailureOfTheQuery() {
        ForkableCountingSUL sul = new ForkableCountingSUL(7.0, 50, null);
        // The first fork fails. The worker thread creates its fork again for its next query.
        sul.getShared().getFailingForks().set(1);
        List<Word<String>> inputs = List.of(word("a", "a"), word("a", "b"), word("b", "a"), word("b", "b"),
                word("c", "a"), word("c", "b"));
        try (NumericMembershipOracle oracle = new NumericMembershipOracle(sul, MAPPER)) {
            oracle.setParallelism(2);
            SULException e = assertThrows(SULException.class, () -> answer(oracle, inputs));
            assertEquals("failing fork", e.getCause().getCause().getMessage());
            // The other words are executed and cached
            assertEquals(inputs.size() - 1, sul.getExecutionCount());
            WordBuilder<String> output = new WordBuilder<>();
            assertEquals(inputs.size() - 1, inputs.stream().filter(w -> oracle.lookup(w, output)).count());
            // The failed word is executed again later
            answer(oracle, inputs);
            assertEquals(inputs.size(), sul.getExecutionCount());
        }
        assertEquals(sul.getShared().getForkCount().get(), sul.getShared().getClosingThreads().size());
    }

    /**
     * Starts answering the words on another thread and interrupts the thread while the forks are executing.
     *
     * @param afterInterrupt run on the interrupted thread after the interrupted execution
     */
    private static void interruptExecution(NumericMembershipOracle oracle, List<Word<String>> inputs,
                                           Runnable afterInterrupt) throws InterruptedException {
        AtomicReference<Throwable> error = new AtomicReference<>();
        Thread thread = new Thread(() -> {
            try {
                assertThrows(SULException.class, () -> answer(oracle, inputs));
                assertTrue(Thread.currentThread().isInterrupted());
                afterInterrupt.run();
            } catch (Throwable t) {
                error.set(t);
            }
        });
        thread.start();
        Thread.sleep(150);
        thread.interrupt();
        thread.join();
        assertNull(error.get());
    }

    @Test
    void shutdownWaitsForTheOngoingExecutions() throws InterruptedException {
        ForkableCountingSUL sul = new ForkableCountingSUL(7.0, 800, null);
        sul.getShared().setUninterruptible(true);
        NumericMembershipOracle oracle = new NumericMembershipOracle(sul, MAPPER);
        oracle.setParallelism(2);
        interruptExecution(oracle, List.of(word("a"), word("b"), word("c")), () -> {
        });
        // The forks are still executing their words
        assertTrue(sul.getShared().getActive().get() > 0);
        oracle.shutdown();
        assertEquals(0, sul.getShared().getActive().get());
        assertEquals(sul.getShared().getForkCount().get(), sul.getShared().getClosingThreads().size());
    }

    @Test
    void interruptedShutdownIsCompletedLater() throws InterruptedException {
        ForkableCountingSUL sul = new ForkableCountingSUL(7.0, 800, null);
        sul.getShared().setUninterruptible(true);
        NumericMembershipOracle oracle = new NumericMembershipOracle(sul, MAPPER);
        oracle.setParallelism(2);
        int[] closedAfterInterruptedShutdown = new int[1];
        interruptExecution(oracle, List.of(word("a"), word("b"), word("c")), () -> {
            // The interrupted shutdown returns without waiting for the forks
            oracle.shutdown();
            assertTrue(Thread.currentThread().isInterrupted());
            closedAfterInterruptedShutdown[0] = sul.getShared().getClosingThreads().size();
            Thread.interrupted();
            // The forks are waited for again
            oracle.close();
        });
        assertEquals(0, closedAfterInterruptedShutdown[0]);
        assertEquals(0, sul.getShared().getActive().get());
        assertTrue(sul.getShared().getForkCount().get() > 0);
        assertEquals(sul.getShared().getForkCount().get(), sul.getShared().getClosingThreads().size());
    }

    @Test
    void prefetchedInfiniteRobustnessEqualsSequentialRobustness() {
        // The robustness is infinite for the words shorter than the interval
        TemporalLogic.STLCost late = new STLFactory().parse("[]_[3,5] (output(0) <= 3.0)", INPUT_MAPPER, OUTPUT_MAPPER, LARGEST);
        List<Word<String>> inputs = List.of(word("a", "b"), word("b", "c"));
        ForkableCountingSUL sequentialSUL = new ForkableCountingSUL(7.0, 0, null);
        ForkableCountingSUL parallelSUL = new ForkableCountingSUL(7.0, 0, null);
        try (NumericMembershipOracle sequential = new NumericMembershipOracle(sequentialSUL, MAPPER);
             NumericMembershipOracle parallel = new NumericMembershipOracle(parallelSUL, MAPPER)) {
            parallel.setParallelism(4);
            RobustnessOracle sequentialCost = sequential.registerCostFunction(late);
            RobustnessOracle parallelCost = parallel.registerCostFunction(late);
            parallelCost.prefetch(inputs);
            // The first query of a prefetched word is answered from the cache, as if the word were executed then.
            // The second query executes the word again because the robustness is infinite, as in the sequential case.
            for (int round = 0; round < 2; round++) {
                for (Word<String> input : inputs) {
                    double expected = sequentialCost.processQueryWithCost(new DefaultQuery<>(input));
                    assertTrue(Double.isInfinite(expected), "robustness " + expected);
                    assertEquals(expected, parallelCost.processQueryWithCost(new DefaultQuery<>(input)));
                }
                // The prefetched executions replace the executions of the first round
                assertEquals(sequentialSUL.getExecutionCount(), parallelSUL.getExecutionCount());
                assertEquals(sequentialCost.getEvaluateCount(), parallelCost.getEvaluateCount());
            }
        }
    }
}
