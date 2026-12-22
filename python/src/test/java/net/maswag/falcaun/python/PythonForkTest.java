package net.maswag.falcaun.python;

import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import de.learnlib.query.DefaultQuery;
import jep.SharedInterpreter;
import net.automatalib.word.Word;
import net.maswag.falcaun.NumericSUL;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.oracle.NumericMembershipOracle;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;

import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.concurrent.Callable;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Tests of the forks of the Python SULs and their parallel execution by {@link NumericMembershipOracle}.
 */
class PythonForkTest {
    private static final String CONTINUOUS = "./src/test/resources/test_continuous_numeric_sul.py";
    private static final String DISCRETE = "./src/test/resources/test_numeric_sul.py";
    private static final String FORKABLE_CONTINUOUS = "./src/test/resources/forkable_continuous_sul.py";
    private static final String FORKABLE_DISCRETE = "./src/test/resources/forkable_numeric_sul.py";
    private static final String INSTANCE_COUNTING = "./src/test/resources/instance_counting_sul.py";
    private static final String FAILING_CAN_FORK = "./src/test/resources/failing_can_fork_sul.py";
    /**
     * The delay of each execution in the forkable scripts, in milliseconds.
     */
    private static final double DELAY = 200;
    private static final InputMapper INPUT_MAPPER = new ScalarInputMapper(0.0, 1.0, 2.0);
    private static final List<Map<Character, Double>> OUTPUT_MAPPER =
            Collections.singletonList(Map.of('a', 1.5, 'b', 3.5));
    private static final List<Character> LARGEST = Collections.singletonList('c');
    private static final List<Word<String>> WORDS = List.of(
            Word.fromSymbols("a", "b"), Word.fromSymbols("a", "c"), Word.fromSymbols("b", "a"),
            Word.fromSymbols("b", "b"), Word.fromSymbols("b", "c"), Word.fromSymbols("c", "a"),
            Word.fromSymbols("c", "b"), Word.fromSymbols("c", "c"));

    @BeforeAll
    static void assumeJepAvailable() {
        JepTestSupport.assumePythonExecutableSet();
    }

    private static NumericSULMapper mapper() {
        return new NumericSULMapper(INPUT_MAPPER, LARGEST, OUTPUT_MAPPER, new SimpleSignalMapper());
    }

    @Test
    void scriptsWithoutCanForkAreNotForkable() throws Exception {
        // Jep allows only one interpreter per thread at a time
        try (var continuous = new PythonContinuousNumericSUL(CONTINUOUS, 1.0)) {
            assertFalse(continuous.canFork());
            assertThrows(UnsupportedOperationException.class, continuous::fork);
        }
        try (var discrete = new PythonNumericSUL(DISCRETE)) {
            assertFalse(discrete.canFork());
            assertThrows(UnsupportedOperationException.class, discrete::fork);
        }
    }

    /**
     * Answers {@link #WORDS} with the given parallelism and returns the answers and the elapsed time in milliseconds.
     */
    private static Map.Entry<List<Word<String>>, Double> answer(NumericSUL sul, int parallelism) {
        try (NumericMembershipOracle oracle = new NumericMembershipOracle(sul, mapper())) {
            oracle.setParallelism(parallelism);
            List<DefaultQuery<String, Word<String>>> queries =
                    WORDS.stream().map(w -> new DefaultQuery<String, Word<String>>(w)).toList();
            long start = System.nanoTime();
            oracle.processQueries(queries);
            double elapsed = (System.nanoTime() - start) / 1e6;
            return Map.entry(queries.stream().map(DefaultQuery::getOutput).toList(), elapsed);
        }
    }

    private static void checkParallelExecution(Callable<NumericSUL> constructor) throws Exception {
        // Jep allows only one interpreter per thread, so the same root SUL is used for both runs, each with its own
        // oracle and thus its own caches.
        try (NumericSUL sul = constructor.call()) {
            assertTrue(sul.canFork());
            var expected = answer(sul, 1);
            assertEquals(WORDS.size(), sul.getExecutionCount());
            var actual = answer(sul, 4);
            assertEquals(expected.getKey(), actual.getKey());
            // The executions of the forks are counted by the original SUL
            assertEquals(2 * WORDS.size(), sul.getExecutionCount());
            // The simulation time is the sum over the root and the forks
            assertTrue(sul.getSimulationTimeSecond() >= 2 * WORDS.size() * DELAY / 1000 * 0.9);
            // 8 executions of 200 ms on 4 forks
            assertTrue(expected.getValue() >= WORDS.size() * DELAY * 0.9, "sequential " + expected.getValue());
            assertTrue(actual.getValue() < 0.5 * expected.getValue(),
                    "sequential " + expected.getValue() + " ms, parallel " + actual.getValue() + " ms");
        }
    }

    @Test
    void continuousSULRunsInParallel() throws Exception {
        checkParallelExecution(() -> new PythonContinuousNumericSUL(FORKABLE_CONTINUOUS, 1.0));
    }

    @Test
    void discreteSULRunsInParallel() throws Exception {
        checkParallelExecution(() -> new PythonNumericSUL(FORKABLE_DISCRETE));
    }

    @Test
    void forkUsesItsOwnInstanceOnAnotherThread() throws Exception {
        try (var sul = new PythonContinuousNumericSUL(FORKABLE_CONTINUOUS, 1.0)) {
            var fork = (PythonContinuousNumericSUL) sul.fork();
            Word<List<Double>> input = Word.fromSymbols(List.of(1.0), List.of(2.0));
            var thread = new Thread(() -> {
                try {
                    // The Python instance asserts that it is used only by the thread that created it
                    assertEquals(3.0, fork.execute(input).getOutputSignal().lastSymbol().get(0), 1e-9);
                } catch (Exception e) {
                    throw new AssertionError(e);
                } finally {
                    fork.close();
                }
            });
            final Throwable[] error = new Throwable[1];
            thread.setUncaughtExceptionHandler((t, e) -> error[0] = e);
            thread.start();
            thread.join();
            assertNull(error[0]);
            assertEquals(3.0, sul.execute(input).getOutputSignal().lastSymbol().get(0), 1e-9);
            assertEquals(2, sul.getExecutionCount());
        }
    }

    private static double stepOutput(NumericSUL sul, double input) {
        return sul.step(List.of(input)).getOutputSignal().get(0);
    }

    @Test
    void forkOnTheSameThreadIsIndependent() throws Exception {
        try (var sul = new PythonNumericSUL(FORKABLE_DISCRETE)) {
            var fork = (PythonNumericSUL) sul.fork();
            sul.pre();
            assertEquals(1.0, stepOutput(sul, 1.0), 1e-9);
            // The session of the fork does not reset the session of the original SUL
            fork.pre();
            assertEquals(10.0, stepOutput(fork, 10.0), 1e-9);
            assertEquals(3.0, stepOutput(sul, 2.0), 1e-9);
            assertEquals(15.0, stepOutput(fork, 5.0), 1e-9);
            // Closing the fork does not close the original SUL
            fork.close();
            assertEquals(4.0, stepOutput(sul, 1.0), 1e-9);
            sul.post();

            // Closing the original SUL does not close its fork either
            var another = (PythonNumericSUL) sul.fork();
            another.pre();
            sul.close();
            assertEquals(7.0, stepOutput(another, 7.0), 1e-9);
            another.post();
            another.close();
        }
    }

    @Test
    void continuousForkOnTheSameThreadIsIndependent() throws Exception {
        try (var sul = new PythonContinuousNumericSUL(FORKABLE_CONTINUOUS, 1.0)) {
            var fork = (PythonContinuousNumericSUL) sul.fork();
            Word<List<Double>> input = Word.fromSymbols(List.of(1.0), List.of(2.0));
            double expected = sul.execute(input).getOutputSignal().lastSymbol().get(0);
            // Interleaved executions of the original SUL and the fork on the same thread
            sul.pre();
            sul.step(List.of(1.0));
            assertEquals(expected, fork.execute(input).getOutputSignal().lastSymbol().get(0), 1e-9);
            sul.step(List.of(2.0));
            sul.post();
            fork.close();
            assertEquals(expected, sul.execute(input).getOutputSignal().lastSymbol().get(0), 1e-9);
        }
    }

    /**
     * Returns the number of the instances of instance_counting_sul.py created or closed so far.
     */
    private static long instanceCount(String key) {
        // The counters are in the builtins module shared by all the interpreters
        try (var interpreter = new SharedInterpreter()) {
            Object value = interpreter.getValue(
                    "__import__('builtins').__dict__.get('falcaun_instance_counts', {}).get('" + key + "', 0)");
            return ((Number) value).longValue();
        }
    }

    @Test
    void eachWorkerCreatesAndClosesOnlyItsFork() throws Exception {
        final long created = instanceCount("created");
        final long closed = instanceCount("closed");
        final int parallelism = 4;
        try (var sul = new PythonNumericSUL(INSTANCE_COUNTING);
             var oracle = new NumericMembershipOracle(sul, mapper())) {
            oracle.setParallelism(parallelism);
            // 8 executions of 200 ms keep all the 4 worker threads busy
            oracle.processQueries(WORDS.stream().map(w -> new DefaultQuery<String, Word<String>>(w)).toList());
        }
        // The original SUL and one fork for each worker thread
        assertEquals(parallelism + 1, instanceCount("created") - created);
        assertEquals(parallelism + 1, instanceCount("closed") - closed);
    }

    @Test
    void failingCanForkDoesNotLeakTheInterpreter() throws Exception {
        assertThrows(RuntimeException.class, () -> new PythonNumericSUL(FAILING_CAN_FORK));
        // Another Python SUL can be constructed and executed on the same thread
        try (var sul = new PythonNumericSUL(FORKABLE_DISCRETE)) {
            sul.pre();
            assertEquals(2.0, stepOutput(sul, 2.0), 1e-9);
            sul.post();
        }
    }
}
