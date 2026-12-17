package net.maswag.falcaun.python;

import net.automatalib.word.Word;
import net.maswag.falcaun.signal.ExtendedIOSignalPiece;
import net.maswag.falcaun.signal.IOSignalPiece;
import org.junit.jupiter.api.BeforeAll;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.stream.Stream;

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

                def exec(self, inputSignals):
                    return [row for i, e in enumerate(inputSignals) for row in self.observe(i, e[0])]

                def pre(self):
                    self.history = []

                def post(self):
                    pass

                def close(self):
                    pass
            """;

    @TempDir
    private Path directory;

    @BeforeAll
    static void assumeJepAvailable() {
        JepTestSupport.assumePythonExecutableSet();
    }

    private PythonContinuousNumericSUL sul(String timestamps, boolean onlyNew, double signalStep) throws Exception {
        Path script = Files.writeString(directory.resolve("sul.py"), SCRIPT.formatted(timestamps, onlyNew ? "True" : "False"));
        return new PythonContinuousNumericSUL(script.toString(), signalStep);
    }

    private static Stream<Arguments> sampling() {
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
                .map(onlyNew -> Arguments.of(arguments.get()[0], arguments.get()[1], onlyNew)));
    }

    /**
     * {@code step} of the Python SUL may return all the observations or only the new ones.
     */
    @ParameterizedTest
    @MethodSource("sampling")
    void stepWiseExecutionIsConsistent(String timestamps, double signalStep, boolean onlyNew) throws Exception {
        Word<List<Double>> input = Word.epsilon();
        for (int i = 0; i < 10; i++) {
            input = input.append(List.of((double) (i * i % 3)));
        }
        try (PythonContinuousNumericSUL sul = sul(timestamps, onlyNew, signalStep)) {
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

    @Test
    void stepWithoutObservation() throws Exception {
        // The second step has no observation
        try (PythonContinuousNumericSUL sul = sul("[0.0] if i != 1 else []", false, 1.0)) {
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
