package net.maswag.falcaun.python;

import net.automatalib.word.Word;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import net.maswag.falcaun.PrefixExecution;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.oracle.NumericMembershipOracle;
import net.maswag.falcaun.signal.ExtendedIOSignalPiece;
import net.maswag.falcaun.signal.ExtendedSignalMapper;
import net.maswag.falcaun.signal.IOContinuousSignal;
import net.maswag.falcaun.signal.IOSignalPiece;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;
import org.junit.jupiter.params.provider.ValueSource;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.stream.Stream;

import static net.maswag.falcaun.abstraction.SignalDiscretizer.UNDEFINED_OUTPUT;
import static org.junit.jupiter.api.Assertions.*;

/**
 * Tests that the step-wise execution and the execution of a word have the same observations for each step.
 */
class PythonContinuousSamplingTest {
    /**
     * A SUL whose i-th step is observed at the given timestamps. The values depend on the input and the timestamp.
     */
    private static final String SCRIPT = """
            class SUL:
                def observe(self, i, value):
                    return [[float(t), 10.0 * value + t] for t in (%s)]

                def step(self, inputSignal):
                    new = self.observe(len(self.history), inputSignal[0])
                    self.history.append(new)
                    return new if %s else [row for rows in self.history for row in rows]

                def pre(self):
                    self.history = []

                def post(self):
                    pass

                def close(self):
                    pass
            """;
    private static final String WITH_EXEC = """

                def exec(self, inputSignals):
                    return [row for i, e in enumerate(inputSignals) for row in self.observe(i, e[0])]
            """;
    private static final String TERMINATING = """

                def is_terminated(self):
                    return len(self.history) >= %d
            """;

    @TempDir
    private Path directory;

    @BeforeAll
    static void assumeJepAvailable() {
        JepTestSupport.assumePythonExecutableSet();
    }

    private PythonContinuousNumericSUL sul(String timestamps, boolean onlyNew, double signalStep, String methods) throws Exception {
        Path script = Files.writeString(directory.resolve("sul.py"), SCRIPT.formatted(timestamps, onlyNew ? "True" : "False") + methods);
        return new PythonContinuousNumericSUL(script.toString(), signalStep);
    }

    private static Stream<Arguments> sampling() {
        // The word is executed by exec, by step, by step without a termination, and by step until the last input
        List<String> methods = List.of(WITH_EXEC, "", WITH_EXEC + TERMINATING.formatted(1000), TERMINATING.formatted(10));
        return Stream.of(
                Arguments.of("[i]", 1.0),
                Arguments.of("[i - 0.5, i] if i > 0 else [0.0]", 1.0),
                // The closest observation to the end of a step is of the next step
                Arguments.of("[i + 0.8]", 1.0),
                Arguments.of("[[0.0, 0.4, 1.3, 2.2, 3.1, 4.05, 5.5, 6.9, 7.1, 8.5][i]]", 1.0),
                // The timestamps have rounding errors
                Arguments.of("[i * 0.1]", 0.1),
                Arguments.of("[sum([0.1] * i)]", 0.1)
        ).flatMap(arguments -> Stream.of(false, true)
                .flatMap(onlyNew -> methods.stream()
                        .map(method -> Arguments.of(arguments.get()[0], arguments.get()[1], onlyNew, method))));
    }

    /**
     * {@code step} of the Python SUL may return all the observations or only the new ones.
     */
    @ParameterizedTest
    @MethodSource("sampling")
    void stepWiseExecutionIsConsistent(String timestamps, double signalStep, boolean onlyNew, String methods) throws Exception {
        Word<List<Double>> input = Word.epsilon();
        for (int i = 0; i < 10; i++) {
            input = input.append(List.of((double) (i * i % 3)));
        }
        try (PythonContinuousNumericSUL sul = sul(timestamps, onlyNew, signalStep, methods)) {
            List<IOSignalPiece<List<Double>>> pieces = new ArrayList<>();
            sul.pre();
            for (List<Double> symbol : input) {
                pieces.add(sul.step(symbol));
            }
            sul.post();
            for (int length = 1; length <= input.length(); length++) {
                assertEquals(observations(pieces.subList(0, length).stream()),
                        observations(sul.executePrefix(input.prefix(length)).trace().stream()));
            }
        }
    }

    private static List<List<Object>> observations(Stream<IOSignalPiece<List<Double>>> pieces) {
        return pieces.map(piece -> List.<Object>of(piece.getInputSignal(), piece.getOutputSignal(),
                ((ExtendedIOSignalPiece<List<Double>>) piece).getPreviousOutputSignals())).toList();
    }

    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    void membershipQueryWithTermination(boolean onlyNew) throws Exception {
        NumericSULMapper mapper = new NumericSULMapper(
                new ScalarInputMapper(Map.of('a', 0.0, 'c', 1.0)),
                List.of('c'), List.of(Map.of('a', 5.0)), new ExtendedSignalMapper());
        try (PythonContinuousNumericSUL sul = sul("[i - 0.5, i] if i > 0 else [0.0]", onlyNew, 1.0, TERMINATING.formatted(2))) {
            PrefixExecution execution = sul.executePrefix(Word.fromSymbols(List.of(0.0), List.of(1.0), List.of(0.0)));
            assertTrue(execution.terminated());
            // The execution of the whole word does not check the termination
            assertEquals(3, sul.execute(Word.fromSymbols(List.of(0.0), List.of(1.0), List.of(0.0))).size());
            assertEquals(List.of(0.0, 0.5, 1.0), assertInstanceOf(IOContinuousSignal.class, execution.trace()).getContinuousOutputSignal().getTimestamps());
        }
        try (PythonContinuousNumericSUL sul = sul("[i + 0.8]", onlyNew, 1.0, TERMINATING.formatted(2));
             NumericMembershipOracle oracle = new NumericMembershipOracle(sul, mapper)) {
            assertEquals(Word.fromSymbols("a", "c", UNDEFINED_OUTPUT), oracle.answerQuery(Word.fromSymbols("a", "c", "a")));
        }
    }

    @Test
    void emptyWord() throws Exception {
        for (String methods : List.of("", TERMINATING.formatted(2))) {
            try (PythonContinuousNumericSUL sul = sul("[i]", false, 1.0, methods)) {
                assertEquals(0, sul.execute(Word.epsilon()).size());
                assertEquals(0, sul.executePrefix(Word.epsilon()).trace().size());
            }
        }
    }

    @Test
    void stepWithoutObservation() throws Exception {
        // The second step has no observation
        try (PythonContinuousNumericSUL sul = sul("[0.0] if i != 1 else []", false, 1.0, "")) {
            List<Double> symbol = List.of(0.0);
            sul.pre();
            assertNotNull(sul.step(symbol));
            assertThrows(IllegalArgumentException.class, () -> sul.step(symbol));
            sul.post();
            // The next execution is not affected
            sul.pre();
            assertNotNull(sul.step(symbol));
            sul.post();
            Word<List<Double>> input = Word.fromSymbols(symbol, symbol);
            assertThrows(IllegalArgumentException.class, () -> sul.execute(input));
        }
    }
}
