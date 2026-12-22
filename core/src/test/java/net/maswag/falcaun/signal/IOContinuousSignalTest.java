package net.maswag.falcaun.signal;

import net.automatalib.word.Word;
import net.automatalib.word.WordBuilder;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.TemporalLogic;
import org.junit.jupiter.api.BeforeEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.*;

class IOContinuousSignalTest {
    IOContinuousSignal<List<Double>> signal;

    @BeforeEach
    void setUp() {
        double signalStep = 2.0;
        Word<List<Double>> inputSignal = Word.fromList(List.of(
                List.of(10.0, 12.0),
                List.of(12.0, 14.0),
                List.of(14.0, 16.0)));
        ValueWithTime<List<Double>> valueWithTime;
        List<Double> timestamps = List.of(0.0, 1.0, 2.0, 3.0, 4.0);
        List<List<Double>> values = List.of(
                List.of(1.0, 2.0, 3.0, 4.0, 5.0),
                List.of(2.0, 3.0, 4.0, 5.0, 6.0),
                List.of(3.0, 4.0, 5.0, 6.0, 7.0),
                List.of(4.0, 5.0, 6.0, 7.0, 8.0),
                List.of(5.0, 6.0, 7.0, 8.0, 9.0)
        );
        valueWithTime = new ValueWithTime<>(timestamps, values);
        WordBuilder<List<Double>> outputSignalBuilder = new WordBuilder<>();
        for (int i = 0; i < 3; i++) {
            outputSignalBuilder.append(valueWithTime.at(i * signalStep));
        }
        signal = new IOContinuousSignal<>(inputSignal, outputSignalBuilder.toWord(), valueWithTime, signalStep);
    }

    @Test
    void size() {
        // Since the signal step is 2.0, we have the values at 0.0, 2.0, and 4.0.
        assertEquals(3, signal.size());
    }

    @Test
    void stream() {
        // Make a list from the stream. Each element is a piece of the signal at 0.0, 2.0, and 4.0.
        List<IOSignalPiece<List<Double>>> pieces = signal.stream().collect(Collectors.toList());
        assertEquals(3, pieces.size());
        // It must be an object of ExtendedIOSignalPiece, which is a child of IOSignalPiece.
        assertInstanceOf(ExtendedIOSignalPiece.class, pieces.get(0));
        // The first piece is at 0.0
        assertEquals(1.0, pieces.get(0).getOutputSignal().get(0));
        assertEquals(1, ((ExtendedIOSignalPiece<List<Double>>) pieces.get(0)).getPreviousOutputSignals().size());
        // The second piece is at 2.0, which has the previous output signal at 1.0 and the current output signal at 2.0
        assertEquals(3.0, pieces.get(1).getOutputSignal().get(0));
        assertEquals(2, ((ExtendedIOSignalPiece<List<Double>>) pieces.get(1)).getPreviousOutputSignals().size());
        // The third piece is at 4.0, which has the previous output signals at 3.0 and the current output signal at 4.0
        assertEquals(5.0, pieces.get(2).getOutputSignal().get(0));
        assertEquals(2, ((ExtendedIOSignalPiece<List<Double>>) pieces.get(2)).getPreviousOutputSignals().size());
    }

    @Test
    void prefixes() {
        // We have the prefixes to 4.0, 2.0, and 0.0
        List<IOSignal<List<Double>>> prefixes = signal.prefixes(true);
        assertEquals(4, prefixes.size());
        // The first prefix is of length 3
        assertEquals(3, prefixes.get(0).getOutputSignal().size());
        assertEquals(5.0, prefixes.get(0).getOutputSignal().asList().get(2).get(0));
        // The second prefix is of length 2
        assertEquals(2, prefixes.get(1).getOutputSignal().size());
        assertEquals(3.0, prefixes.get(1).getOutputSignal().asList().get(1).get(0));
        // The third prefix is of length 1
        assertEquals(1, prefixes.get(2).getOutputSignal().size());
        assertEquals(1.0, prefixes.get(2).getOutputSignal().asList().get(0).get(0));
        // The forth prefix is of length 0 (the empty word)
        assertEquals(0, prefixes.get(3).getOutputSignal().size());
    }

    @Test
    void suffixes() {
        // We have the suffixes from 0.0, 2.0, and 4.0
        List<IOSignal<List<Double>>> suffixes = signal.suffixes(true);
        assertEquals(4, suffixes.size());
        // The first suffix is of length 3
        assertEquals(3, suffixes.get(0).getOutputSignal().size());
        assertEquals(1.0, suffixes.get(0).getOutputSignal().asList().get(0).get(0));
        // The second suffix is of length 2
        assertEquals(2, suffixes.get(1).getOutputSignal().size());
        assertEquals(3.0, suffixes.get(1).getOutputSignal().asList().get(0).get(0));
        // The third suffix is of length 1
        assertEquals(1, suffixes.get(2).getOutputSignal().size());
        assertEquals(5.0, suffixes.get(2).getOutputSignal().asList().get(0).get(0));
        // The forth suffix is of length 0 (the empty word)
        assertEquals(0, suffixes.get(3).getOutputSignal().size());
    }

    @Test
    void suffix() {
        // The suffix of length 2 should have the values at 2.0 and 4.0
        IOSignal<List<Double>> suffix = signal.suffix(2);
        assertEquals(2, suffix.getOutputSignal().size());
        assertEquals(3.0, suffix.getOutputSignal().asList().get(0).get(0));
        assertEquals(5.0, suffix.getOutputSignal().asList().get(1).get(0));
    }

    @Test
    void subWord() {
        // The subword from index 2 should have the value at 4.0
        IOSignal<List<Double>> subWord = signal.subWord(2);
        assertEquals(1, subWord.getOutputSignal().size());
        assertEquals(5.0, subWord.getOutputSignal().asList().get(0).get(0));
    }

    @Test
    void subWordTwo() {
        // It returns a sub-signal of the signal from the given index (inclusive) to the given index (exclusive).
        // The subword from index 1 to 2 should have the value at 2.0
        IOSignal<List<Double>> subWord = signal.subWord(1, 2);
        assertEquals(1, subWord.getOutputSignal().size());
        assertEquals(3.0, subWord.getOutputSignal().asList().get(0).get(0));
    }

    /**
     * The system terminates at 3.0 during the last step, which ends at 4.0.
     */
    @Test
    void partialLastStep() {
        Word<List<Double>> input = Word.fromList(List.of(List.of(1.0), List.of(2.0), List.of(3.0)));
        Word<List<Double>> output = Word.fromList(List.of(List.of(10.0), List.of(12.0), List.of(13.0)));
        ValueWithTime<List<Double>> values = new ValueWithTime<>(List.of(0.0, 1.0, 2.0, 3.0),
                List.of(List.of(10.0), List.of(11.0), List.of(12.0), List.of(13.0)));
        IOContinuousSignal<List<Double>> partial = new IOContinuousSignal<>(input, output, values, 2.0);
        List<IOSignalPiece<List<Double>>> pieces = partial.stream().toList();
        assertEquals(output.asList(), pieces.stream().map(IOSignalPiece::getOutputSignal).toList());
        assertEquals(List.of(List.of(13.0)), ((ExtendedIOSignalPiece<List<Double>>) pieces.get(2)).getPreviousOutputSignals());
        assertEquals(List.of(0, 1, 2, 3), partial.prefixes(false).stream().map(IOSignal::size).toList());
        assertEquals(List.of(0, 1, 2, 3), partial.suffixes(false).stream().map(IOSignal::size).toList());
        for (IOSignal<List<Double>> last : List.of(partial.suffix(1), partial.subWord(2), partial.subWord(2, 3))) {
            // Only the genuine observation of the last step
            assertEquals(List.of(3.0), ((IOContinuousSignal<List<Double>>) last).getContinuousOutputSignal().getTimestamps());
        }
        assertEquals(0, partial.suffix(0).size());
        assertEquals(0, partial.subWord(3).size());
        // At most one step is missing
        assertThrows(IllegalArgumentException.class, () -> new IOContinuousSignal<>(input, output,
                new ValueWithTime<>(List.of(0.0, 1.0), List.of(List.of(10.0), List.of(11.0))), 2.0));
    }

    private static IOContinuousSignal<List<Double>> signalAt(int size, double signalStep, Double... timestamps) {
        ValueWithTime<List<Double>> values =
                new ValueWithTime<>(List.of(timestamps), Stream.of(timestamps).map(List::of).toList());
        Word<List<Double>> input = Word.fromList(Collections.nCopies(size, List.of(0.0)));
        Word<List<Double>> output = Word.fromList(IntStream.range(0, size).mapToObj(i -> values.at(i * signalStep)).toList());
        return new IOContinuousSignal<>(input, output, values, signalStep);
    }

    private static List<List<Double>> observations(IOSignal<List<Double>> signal) {
        return signal.stream().map(piece -> ((ExtendedIOSignalPiece<List<Double>>) piece).getPreviousOutputSignals()
                .stream().map(value -> value.get(0)).toList()).toList();
    }

    private static Stream<Arguments> fractionalTimestamps() {
        // 0.1 * 3 and 0.1 + 0.1 + 0.1 are 0.30000000000000004, and they are greater than 0.3
        return Stream.of(0.3, 0.1 * 3).flatMap(third -> Stream.of(Arguments.of(third, 0.35), Arguments.of(third, 0.4)));
    }

    /**
     * The boundaries of the steps are not affected by the rounding errors of the timestamps.
     */
    @ParameterizedTest
    @MethodSource("fractionalTimestamps")
    void fractionalSignalStep(double third, double last) {
        IOContinuousSignal<List<Double>> fractional = signalAt(5, 0.1, 0.0, 0.1, 0.2, third, last);
        List<List<Double>> expected = List.of(List.of(0.0), List.of(0.1), List.of(0.2), List.of(third), List.of(last));
        assertEquals(expected, observations(fractional));
        for (int length = 1; length <= 5; length++) {
            assertEquals(expected.subList(0, length), observations(fractional.prefixes(false).get(length)));
            assertEquals(expected.subList(5 - length, 5), observations(fractional.suffixes(false).get(length)));
            assertEquals(expected.subList(5 - length, 5), observations(fractional.suffix(length)));
            assertEquals(expected.subList(5 - length, 5), observations(fractional.subWord(5 - length)));
            assertEquals(expected.subList(length - 1, length), observations(fractional.subWord(length - 1, length)));
        }
    }

    @Test
    void eachStepNeedsAnObservation() {
        // The last observation is at the end of the previous step or before it
        assertThrows(IllegalArgumentException.class, () -> signalAt(3, 1.0, 0.0, 0.5, 1.0));
        assertThrows(IllegalArgumentException.class, () -> signalAt(5, 0.1, 0.0, 0.1, 0.2, 0.1 * 3));
        assertThrows(IllegalArgumentException.class, () -> signalAt(2, 1.0, 0.0));
        // A step other than the last one has no observation
        assertThrows(IllegalArgumentException.class, () -> signalAt(3, 1.0, 0.0, 2.0));
        assertThrows(IllegalArgumentException.class, () -> signalAt(3, 1.0, 0.0, 2.0, 2.5));
        // The signal is too long
        assertThrows(IllegalArgumentException.class, () -> signalAt(2, 1.0, 0.0, 1.0, 2.0));
        assertEquals(List.of(List.of(0.0), List.of(0.5, 1.0), List.of(1.1)), observations(signalAt(3, 1.0, 0.0, 0.5, 1.0, 1.1)));
    }

    private static Stream<Arguments> partialSignals() {
        return Stream.of(
                Arguments.of(signalAt(4, 1.0, 0.0, 1.0, 2.0, 2.5), List.of(List.of(0.0), List.of(1.0), List.of(2.0), List.of(2.5))),
                // The sampling points of the system may be different from the boundaries of the steps
                Arguments.of(signalAt(4, 1.0, 0.0, 0.4, 1.3, 2.2), List.of(List.of(0.0), List.of(0.4), List.of(1.3), List.of(2.2))),
                Arguments.of(signalAt(4, 1.0, 0.0, 0.5, 2.0, 2.5), List.of(List.of(0.0), List.of(0.5), List.of(2.0), List.of(2.5))),
                Arguments.of(signalAt(4, 1.0, 0.0, 0.4, 0.8, 1.2, 1.6, 2.4, 2.8),
                        List.of(List.of(0.0), List.of(0.4, 0.8), List.of(1.2, 1.6), List.of(2.4, 2.8))));
    }

    /**
     * Each sub-signal has the observations of its steps, also if it is obtained from another sub-signal. The first step
     * of a sub-signal has only its last observation.
     */
    @ParameterizedTest
    @MethodSource("partialSignals")
    void subSignals(IOContinuousSignal<List<Double>> signal, List<List<Double>> expected) {
        assertEquals(expected, observations(signal));
        final int size = signal.size();
        for (int from = 0; from < size; from++) {
            List<List<Double>> suffix = new ArrayList<>(expected.subList(from, size));
            suffix.set(0, List.of(suffix.get(0).get(suffix.get(0).size() - 1)));
            assertEquals(suffix, observations(signal.suffix(size - from)));
            assertEquals(suffix, observations(signal.subWord(from)));
            assertEquals(suffix, observations(signal.suffixes(false).get(size - from)));
            assertEquals(expected.subList(0, from + 1), observations(signal.prefixes(false).get(from + 1)));
            for (int to = from + 1; to <= size; to++) {
                assertEquals(suffix.subList(0, to - from), observations(signal.subWord(from, to)));
                assertEquals(suffix.subList(0, to - from), observations(signal.subWord(from).subWord(0, to - from)));
            }
            for (int length = 1; length <= size - from; length++) {
                assertEquals(observations(signal.suffix(length)), observations(signal.suffix(size - from).suffix(length)));
            }
            assertEquals(0, signal.subWord(from, from).size());
        }
    }

    @Test
    void stlOnPartialSignal() {
        List<Map<Character, Double>> mapper = List.of(Map.of('a', 3.0));
        TemporalLogic.STLCost property = new STLFactory().parse("X (X (X (output(0) <= 3.0)))", new ScalarInputMapper(3.0), mapper, List.of('b'));
        assertEquals(0.5, property.apply(signalAt(4, 1.0, 0.0, 1.0, 2.0, 2.5)), 1e-9);
    }
}
