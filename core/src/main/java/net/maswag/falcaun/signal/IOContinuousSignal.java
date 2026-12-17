package net.maswag.falcaun.signal;

import com.google.common.collect.Streams;
import lombok.Getter;
import lombok.extern.slf4j.Slf4j;
import net.automatalib.word.Word;
import org.apache.commons.math3.util.Pair;

import java.util.*;
import java.util.stream.IntStream;
import java.util.stream.Stream;

/**
 * A signal with continuous output values.
 *
 * @param <I> the type of the input and output signals
 */
@Slf4j
@Getter
public class IOContinuousSignal<I> extends AbstractIOSignal<I> {
    ValueWithTime<I> continuousOutputSignal;
    Double signalStep;
    /**
     * Whether the last step may be shorter than {@link #signalStep} because the system terminated during it.
     */
    private final boolean partialLastStep;

    /**
     * Constructor for the continuous signal.
     * <p>
     * The input and output signals must have the same length. The continuous output signal values must be left-right inclusive.
     * </p>
     *
     * @param inputSignal            the input signal
     * @param outputSignal           the output signal
     * @param continuousOutputSignal the continuous output signal values with time stamps
     * @param signalStep             the time between each element of inputSignal and outputSignal
     */
    public IOContinuousSignal(Word<I> inputSignal, Word<I> outputSignal, ValueWithTime<I> continuousOutputSignal, double signalStep) {
        this(inputSignal, outputSignal, continuousOutputSignal, signalStep, false);
    }

    /**
     * Constructor for the continuous signal whose last step may be executed only partially.
     *
     * @param inputSignal            the input signal
     * @param outputSignal           the output signal
     * @param continuousOutputSignal the continuous output signal values with time stamps
     * @param signalStep             the time between each element of inputSignal and outputSignal
     * @param partialLastStep        whether the last step may be shorter than {@code signalStep} because the system
     *                               terminated during it. The last step must still have an observation after the end
     *                               of the previous step.
     * @throws IllegalArgumentException if the lengths or the duration of the signals are not consistent
     */
    public IOContinuousSignal(Word<I> inputSignal, Word<I> outputSignal, ValueWithTime<I> continuousOutputSignal, double signalStep, boolean partialLastStep) {
        super(inputSignal, outputSignal);
        if (inputSignal.size() != outputSignal.size()) {
            throw new IllegalArgumentException("The input and output signals must have the same length");
        }
        if (inputSignal.isEmpty() != continuousOutputSignal.isEmpty()) {
            throw new IllegalArgumentException("The input signal and the continuous output signal must be both empty or non-empty");
        }
        if (!inputSignal.isEmpty() && inputSignal.size() - 1 != Math.floor(ValueWithTime.steps(continuousOutputSignal.duration(), signalStep))
                && !(partialLastStep && inputSignal.size() == countSteps(continuousOutputSignal, signalStep))) {
            log.error("Inconsistent duration is detected: inputSignal.size() = " + inputSignal.size() + ", signalStep = " + signalStep + ", continuousOutputSignal.duration() = " + continuousOutputSignal.duration());
            throw new IllegalArgumentException("The duration of the continuous output signal must be consistent with the input signal");
        }
        this.continuousOutputSignal = continuousOutputSignal;
        this.signalStep = signalStep;
        this.partialLastStep = partialLastStep;
    }

    /**
     * Constructor for the sub-signal from {@code fromIndex} (inclusive) to {@code toIndex} (exclusive).
     * <p>
     * The observations are selected by the steps they belong to. The timestamps are kept. The first step has only its
     * last observation unless {@code fromIndex} is zero, because the observations before it are between the previous
     * step and this step.
     *
     * @throws IllegalArgumentException if there is no observation in the first or the last step
     */
    private IOContinuousSignal(IOContinuousSignal<I> signal, int fromIndex, int toIndex) {
        super(signal.inputSignal.subWord(fromIndex, toIndex), signal.outputSignal.subWord(fromIndex, toIndex));
        this.signalStep = signal.signalStep;
        this.partialLastStep = signal.partialLastStep && fromIndex < toIndex && toIndex == signal.size();
        if (fromIndex == toIndex) {
            this.continuousOutputSignal = new ValueWithTime<>(); // We use the empty values
            return;
        }
        final List<Double> timestamps = signal.continuousOutputSignal.timestamps;
        // The signal may be a sub-signal of another signal, whose first step is not at 0
        final int firstStep = ValueWithTime.stepIndex(timestamps.get(0), signalStep);
        final int end = endOfStep(timestamps, firstStep + toIndex - 1);
        final int begin = fromIndex == 0 ? 0 : endOfStep(timestamps, firstStep + fromIndex);
        this.continuousOutputSignal = new ValueWithTime<>(timestamps.subList(begin, end + 1),
                signal.continuousOutputSignal.values.subList(begin, end + 1));
    }

    /**
     * Returns the index of the last observation of the given step.
     */
    private int endOfStep(List<Double> timestamps, int step) {
        for (int i = timestamps.size() - 1; i >= 0; i--) {
            final int current = ValueWithTime.stepIndex(timestamps.get(i), signalStep);
            if (current == step) {
                return i;
            } else if (current < step) {
                break;
            }
        }
        throw new IllegalArgumentException("There is no observation in step " + step);
    }

    /**
     * Returns the number of the steps from the first observation to the last one, with the same boundaries of the steps
     * as {@link ValueWithTime#stream(double)}.
     */
    private static int countSteps(ValueWithTime<?> signal, double signalStep) {
        return ValueWithTime.stepIndex(signal.timestamps.get(signal.size() - 1), signalStep)
                - ValueWithTime.stepIndex(signal.timestamps.get(0), signalStep) + 1;
    }

    /**
     * Constructs a stream of {@link ExtendedIOSignalPiece} instances that hold an input signal,
     * an output signal, and the continuous output segment from after the previous input up to and including this input.
     *
     * @return                          a stream of {@link ExtendedIOSignalPiece}
     * @throws IllegalArgumentException if the number of steps in {@code continuousOutputSignal} (determined by {@code signalStep})
     *                                  is less than the length of {@code inputSignal}
     * @throws RuntimeException         if {@code continuousOutputSignal} contains null
     */
    @Override
    public Stream<IOSignalPiece<I>> stream() {
        if (inputSignal.size() > continuousOutputSignal.stream(this.signalStep).toList().size()) {
            throw new IllegalArgumentException("The signal step must be consistent with the input signal");
        }
        if (this.continuousOutputSignal.stream(this.signalStep).anyMatch(Objects::isNull)) {
            throw new RuntimeException("The continuous output signal must not be null");
        }
        return Streams.zip(Streams.zip(inputSignal.stream(), outputSignal.stream(), Pair::new),
                continuousOutputSignal.stream(this.signalStep).limit(inputSignal.size()),
                (pair, value) -> new ExtendedIOSignalPiece<>(pair.getFirst(), pair.getSecond(), value));
    }

    @Override
    public List<IOSignal<I>> prefixes(boolean longestFirst) {
        return lengths(longestFirst).<IOSignal<I>>mapToObj(length -> new IOContinuousSignal<>(this, 0, length)).toList();
    }

    @Override
    public List<IOSignal<I>> suffixes(boolean longestFirst) {
        return lengths(longestFirst).mapToObj(this::suffix).toList();
    }

    private IntStream lengths(boolean longestFirst) {
        return IntStream.rangeClosed(0, size()).map(length -> longestFirst ? size() - length : length);
    }

    @Override
    public IOSignal<I> suffix(int suffixLen) {
        return new IOContinuousSignal<>(this, size() - suffixLen, size());
    }

    @Override
    public IOSignal<I> subWord(int fromIndex) {
        return new IOContinuousSignal<>(this, fromIndex, size());
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public IOSignal<I> subWord(int fromIndex, int toIndex) {
        return new IOContinuousSignal<>(this, fromIndex, toIndex);
    }
}
