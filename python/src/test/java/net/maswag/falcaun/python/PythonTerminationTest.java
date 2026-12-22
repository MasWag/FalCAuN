package net.maswag.falcaun.python;

import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import de.learnlib.exception.SULException;
import de.learnlib.query.DefaultQuery;
import net.automatalib.word.Word;
import net.maswag.falcaun.NumericSUL;
import net.maswag.falcaun.PrefixExecution;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.oracle.AdmissibleLanguage;
import net.maswag.falcaun.oracle.NumericMembershipOracle;
import net.maswag.falcaun.signal.IOContinuousSignal;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.concurrent.ExecutionException;

import static net.maswag.falcaun.abstraction.SignalDiscretizer.UNDEFINED_OUTPUT;
import static org.junit.jupiter.api.Assertions.*;

/**
 * Tests of the Python SULs that can terminate early, i.e., have a method {@code is_terminated()}.
 */
class PythonTerminationTest {
    private static final String DISCRETE = "./src/test/resources/terminating_numeric_sul.py";
    private static final String CONTINUOUS = "./src/test/resources/terminating_continuous_sul.py";
    private static final String WITHOUT_TERMINATION = "./src/test/resources/test_numeric_sul_with_exec.py";
    private static final InputMapper INPUT_MAPPER = new ScalarInputMapper(Map.of('a', 0.0, 'b', 1.0, 'c', 2.0, 'e', -1.0));
    private static final List<Map<Character, Double>> OUTPUT_MAPPER =
            Collections.singletonList(Map.of('a', 0.75, 'b', 2.25));
    private static final List<Character> LARGEST = Collections.singletonList('c');
    private static final String X = UNDEFINED_OUTPUT;

    @BeforeAll
    static void assumeJepAvailable() {
        JepTestSupport.assumePythonExecutableSet();
    }

    private static NumericSULMapper mapper() {
        return new NumericSULMapper(INPUT_MAPPER, LARGEST, OUTPUT_MAPPER, new SimpleSignalMapper());
    }

    private static Word<String> word(String... symbols) {
        return Word.fromSymbols(symbols);
    }

    private static Word<List<Double>> input(double... values) {
        return Word.fromList(Arrays.stream(values).mapToObj(List::of).toList());
    }

    private static List<Word<String>> answer(NumericMembershipOracle oracle, List<Word<String>> words) {
        List<DefaultQuery<String, Word<String>>> queries =
                words.stream().map(w -> new DefaultQuery<String, Word<String>>(w)).toList();
        oracle.processQueries(queries);
        return queries.stream().map(DefaultQuery::getOutput).toList();
    }

    @Test
    void modelWithoutIsTerminated() throws Exception {
        try (var sul = new PythonNumericSUL(WITHOUT_TERMINATION)) {
            assertFalse(sul.canTerminateEarly());
            assertFalse(sul.isTerminated());
            PrefixExecution execution = sul.executePrefix(input(1.0, 2.0));
            assertFalse(execution.terminated());
            assertEquals(2, execution.trace().size());
        }
    }

    @Test
    void attributeNamedIsTerminated() throws Exception {
        try (var sul = new PythonNumericSUL("./src/test/resources/is_terminated_attribute_sul.py")) {
            assertFalse(sul.canTerminateEarly());
            assertEquals(2, sul.executePrefix(input(1.0, 2.0)).trace().size());
        }
    }

    @Test
    void emptyWord() throws Exception {
        try (var sul = new PythonContinuousNumericSUL(CONTINUOUS, 1.0)) {
            PrefixExecution execution = sul.executePrefix(Word.epsilon());
            assertFalse(execution.terminated());
            assertTrue(assertInstanceOf(IOContinuousSignal.class, execution.trace()).getContinuousOutputSignal().isEmpty());
        }
    }

    @Test
    void discreteTermination() throws Exception {
        try (var sul = new PythonNumericSUL(DISCRETE)) {
            assertTrue(sul.canTerminateEarly());
            PrefixExecution execution = sul.executePrefix(input(1.0, 2.0, 1.0));
            assertTrue(execution.terminated());
            assertEquals(input(1.0, 2.0), execution.trace().getInputSignal());
            assertEquals(input(1.0, 3.0), execution.trace().getOutputSignal());
            // The next execution starts from the initial state
            assertFalse(sul.executePrefix(input(1.0, 1.0)).terminated());
            assertEquals(2, sul.getExecutionCount());
            // An error is not a termination
            assertThrows(SULException.class, () -> sul.executePrefix(input(1.0, -1.0)));
        }
    }

    @Test
    void continuousTerminationDuringAStep() throws Exception {
        try (var sul = new PythonContinuousNumericSUL(CONTINUOUS, 1.0)) {
            assertTrue(sul.canTerminateEarly());
            // The integral reaches 2.5 at 1.25, during the third step
            PrefixExecution execution = sul.executePrefix(input(0.0, 2.0, 2.0, 1.0));
            assertTrue(execution.terminated());
            var trace = (IOContinuousSignal<List<Double>>) execution.trace();
            assertEquals(input(0.0, 2.0, 2.0), trace.getInputSignal());
            assertEquals(input(0.0, 2.0, 2.5), trace.getOutputSignal());
            assertEquals(List.of(0.0, 0.25, 0.5, 0.75, 1.0, 1.25), trace.getContinuousOutputSignal().getTimestamps());
            assertEquals(3, trace.stream().count());
            // All the inputs are executed
            assertFalse(sul.executePrefix(input(0.0, 1.0, 1.0)).terminated());
            // The previous observation must not be reused for a step without observations
            assertThrows(IllegalArgumentException.class, () -> sul.executePrefix(input(0.0, 1.0, -1.0)));
            assertThrows(ExecutionException.class, () -> sul.execute(input(0.0)), "exec() is used only by execute()");
        }
    }

    @Test
    void noObservation() throws Exception {
        try (var sul = new PythonContinuousNumericSUL("./src/test/resources/no_observation_sul.py", 1.0)) {
            Word<List<Double>> input = input(0.0);
            assertThrows(IllegalArgumentException.class, () -> sul.executePrefix(input));
            assertThrows(IllegalArgumentException.class, () -> sul.execute(input));
        }
    }

    /**
     * An input must not change the outputs of the previous inputs even if an observation after it is the closest to the
     * end of the previous step.
     */
    @Test
    void irregularSampling() throws Exception {
        try (NumericSUL sul = new PythonContinuousNumericSUL("./src/test/resources/irregular_terminating_sul.py", 1.0);
             NumericMembershipOracle oracle = new NumericMembershipOracle(sul, mapper())) {
            assertEquals(List.of(word("a", "a", "a", "c", X), word("a", "a", "a", "b", X), word("b", "c", "a", "b", X)),
                    answer(oracle, List.of(word("a", "a", "a", "c", "a"), word("a", "a", "a", "b", "a"), word("b", "c", "a", "b", "a"))));
        }
    }

    /**
     * The answers do not depend on the cache, i.e., on whether the word is executed alone or as a prefix of another word.
     */
    @Test
    void irregularSamplingWithoutCache() throws Exception {
        Word<String> executed = word("a", "b", "a", "c");
        Word<String> expected = word("a", "b", "a", "c");
        try (NumericSUL sul = new PythonContinuousNumericSUL("./src/test/resources/irregular_terminating_sul.py", 1.0)) {
            for (int length = 1; length <= executed.length(); length++) {
                final int maxLength = length;
                // The longest admissible prefix has the given length
                AdmissibleLanguage<String> language = prefix -> prefix.length() < maxLength ? List.of("a", "b", "c") : List.of();
                try (NumericMembershipOracle oracle = new NumericMembershipOracle(sul, mapper(), language)) {
                    assertEquals(expected.prefix(length).append(X), oracle.answerQuery(executed.prefix(length).append("a")));
                }
                try (NumericMembershipOracle oracle = new NumericMembershipOracle(sul, mapper())) {
                    assertEquals(expected.prefix(length), oracle.answerQuery(executed.prefix(length)));
                }
            }
        }
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 3})
    void membershipQueries(int parallelism) throws Exception {
        List<Word<String>> discrete = List.of(word("b", "c", "a", "a"), word("c", "c", "b"), word("b", "b"), word("e", "b"),
                word("b", "e"));
        // "e" is not admissible
        AdmissibleLanguage<String> language = prefix -> List.of("a", "b", "c");
        try (NumericSUL sul = new PythonNumericSUL(DISCRETE);
             NumericMembershipOracle oracle = new NumericMembershipOracle(sul, mapper(), language)) {
            oracle.setParallelism(parallelism);
            assertEquals(List.of(word("b", "c", X, X), word("b", "c", X), word("b", "b"), word(X, X), word("b", X)),
                    answer(oracle, discrete));
            // "b" is a prefix of "bb"
            assertEquals(3, sul.getExecutionCount());
        }
        try (NumericSUL sul = new PythonContinuousNumericSUL(CONTINUOUS, 1.0);
             NumericMembershipOracle oracle = new NumericMembershipOracle(sul, mapper(), language)) {
            oracle.setParallelism(parallelism);
            assertEquals(List.of(word("a", "b", "c", X), word("a", "b", "b"), word("a", "b", X)),
                    answer(oracle, List.of(word("a", "c", "c", "a"), word("a", "b", "b"), word("a", "b", "e"))));
            assertEquals(2, sul.getExecutionCount());
        }
    }
}
