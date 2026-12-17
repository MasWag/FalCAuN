package net.maswag.falcaun.signal;

import com.google.common.collect.Streams;
import lombok.Getter;
import lombok.extern.slf4j.Slf4j;
import org.apache.commons.math3.util.Pair;

import org.jetbrains.annotations.Nullable;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Objects;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;

import static java.lang.Math.ceil;

/**
 * A sequence of values each associated with an increasing timestamp.
 *
 * @param <T> the type of values
 */
@Slf4j
@Getter
public class ValueWithTime<T> {
    /**
     * The relative tolerance for the rounding errors of the timestamps.
     */
    private static final double RELATIVE_TOLERANCE = 1e-9;
    protected final List<Double> timestamps;
    protected final List<T> values;

    /**
     * Initializes with empty lists.
     */
    public ValueWithTime() {
        this.timestamps = Collections.emptyList();
        this.values = Collections.emptyList();
    }

    /**
     * Initializes with the given timestamps and values.
     *
     * i-th timestamp corresponds to i-th value.
     * So the sizes of timestamps and values must be equal.
     *
     * @param timestamps The list of timestamps
     * @param values The list of values
     * @throws IllegalArgumentException if the sizes of timestamps and values are not equal or if any value is null
     */
    public ValueWithTime(List<Double> timestamps, List<T> values) {
        if (timestamps.size() != values.size()) {
            throw new IllegalArgumentException("The sizes of timestamps and values must be the same");
        }
        // Throws an exception if any of the value is null
        if (values.stream().anyMatch(Objects::isNull)) {
            throw new IllegalArgumentException("The values must not be null");
        }

        this.timestamps = timestamps;
        this.values = values;
    }

    /**
     * Get the duration of the signal.
     * That is the difference between the last and first timestamps.
     *
     * @return The duration of the signal, or 0 if the signal is empty
     */
    public double duration() {
        if (timestamps.isEmpty()) {
            return 0.0;
        } else {
            return timestamps.get(timestamps.size() - 1) - timestamps.get(0);
        }
    }

    /**
     * Get the number of contained values.
     */
    public int size() {
        return timestamps.size();
    }

    /**
     * Check if the value is empty.
     */
    public boolean isEmpty() {
        return timestamps.isEmpty();
    }

    /**
     * Get the value at the given time.
     *
     * @param time The time to get the value at
     * @return the value at the closest time
     */
    @Nullable
    public T at(double time) {
        assert(timestamps.size() == values.size());
        if (timestamps.isEmpty()) {
            return null;
        }
        int bestIndex = 0;
        double bestDistance = Math.abs(timestamps.get(0) - time);
        for (int i = 0; i < timestamps.size(); i++) {
            double timestamp = timestamps.get(i);
            if (timestamp == time) {
                return values.get(i);
            }
            double distance = Math.abs(timestamp - time);
            if (distance < bestDistance) {
                bestDistance = distance;
                bestIndex = i;
            }
        }
        log.info("Failed to find the exact time. Using the value at the closest time: {}", timestamps.get(bestIndex));
        return values.get(bestIndex);
    }

    /**
     * Get the values in the given time range.
     *
     * @param from The start time (non-inclusive)
     * @param to The end time (inclusive)
     */
    public ValueWithTime<T> range(double from, double to) {
        assert(from < to);
        assert(timestamps.size() == values.size());
        return this.range(from, to, false, true);
    }

    /**
     * Get the values in the given time range.
     *
     * @param from The start time
     * @param to The end time
     * @param leftInclusive Whether the start time is inclusive
     * @param rightInclusive Whether the end time is inclusive
     */
    public ValueWithTime<T> range(double from, double to, boolean leftInclusive, boolean rightInclusive) {
        assert(from <= to);
        assert(timestamps.size() == values.size());
        return Streams.zip(timestamps.stream(), values.stream(), Pair::new)
                .filter(pair -> {
                    double timestamp = pair.getFirst();
                    boolean validStart = leftInclusive ? (from <= timestamp) : (from < timestamp);
                    boolean validEnd = rightInclusive ? (timestamp <= to) : (timestamp < to);
                    return validStart && validEnd;
                })
                .collect(Collectors.collectingAndThen(Collectors.toList(), list -> {
                    List<Double> newTimestamp = list.stream().map(Pair::getFirst).collect(Collectors.toList());
                    List<T> newValues = list.stream().map(Pair::getSecond).collect(Collectors.toList());
                    return new ValueWithTime<>(newTimestamp, newValues);
                }));
    }

    /**
     * Returns the time in the number of the signal steps. If it is an integer up to the rounding errors, the integer is
     * returned so that a timestamp at the boundary of two steps always belongs to the former step. For example,
     * {@code 0.1 + 0.1 + 0.1} is three steps of {@code 0.1}, although the quotient is slightly greater than three.
     */
    static double steps(double time, double signalStep) {
        final double steps = time / signalStep;
        final double nearest = Math.rint(steps);
        return Math.abs(steps - nearest) <= RELATIVE_TOLERANCE * Math.max(1.0, Math.abs(nearest)) ? nearest : steps;
    }

    /**
     * Returns the index of the step having the given time, i.e., the integer i such that the time is in
     * {@literal ((i-1) * signalStep, i * signalStep]} up to the rounding errors.
     */
    public static int stepIndex(double time, double signalStep) {
        return (int) ceil(steps(time, signalStep));
    }

    /**
     * Returns the values of the step with the given index (see {@link #stepIndex(double, double)}) and their timestamps.
     *
     * @return The values with their timestamps. It is empty if there is no value in the step.
     */
    public ValueWithTime<T> valuesInStep(int index, double signalStep) {
        final List<Integer> indices = IntStream.range(0, size())
                .filter(i -> stepIndex(timestamps.get(i), signalStep) == index).boxed().toList();
        return new ValueWithTime<>(indices.stream().map(timestamps::get).toList(), indices.stream().map(values::get).toList());
    }

    /**
     * Samples the value of each signal step.
     * <p>
     * The i-th value is the last one of the i-th element of {@link #stream(double)}. Unlike {@link #at(double)}, the
     * values after the end of a step are not used even if they are closer. Thus, the samples of a signal are not changed
     * by its continuation.
     *
     * @param size       The number of the samples
     * @param signalStep The time step between each signal
     * @throws IllegalArgumentException if this has values of less than {@code size} steps
     */
    public List<T> sample(int size, double signalStep) {
        final List<T> samples = stream(signalStep).limit(size).map(list -> list.get(list.size() - 1)).toList();
        if (samples.size() < size) {
            throw new IllegalArgumentException("There are values of only " + samples.size() + " steps, but " + size + " steps are required");
        }
        return samples;
    }

    /**
     * Stream the List of values between each signal step.
     * Since the values between each signal step can be multiple in general,
     * each element of the stream is a list.
     *
     * <p>The i-th element is the list of values whose timestamp is
     * between {@literal ((i-1) * signalStep, i * signalStep]}. The rounding errors of the timestamps are ignored
     * (see {@link #steps(double, double)}). </p>
     * @param signalStep The time step between each signal
     * @return A stream of lists of values, grouped by signal step.
     */
    public Stream<List<T>> stream(double signalStep) {
        assert(timestamps.size() == values.size());
        return Streams.zip(timestamps.stream(), values.stream(), Pair::new)
                // Keep the order of the steps
                .collect(Collectors.groupingBy(pair -> stepIndex(pair.getFirst(), signalStep), LinkedHashMap::new, Collectors.toList()))
                .values().stream()
                .map(list -> list.stream().map(Pair::getSecond).collect(Collectors.toList()));
    }
}
