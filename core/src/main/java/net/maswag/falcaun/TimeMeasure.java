package net.maswag.falcaun;

import java.util.concurrent.atomic.AtomicLong;

/**
 * Time measurement utility for tracking elapsed time in nanoseconds.
 *
 * This class provides methods to start, stop, and reset time measurements,
 * as well as retrieve the accumulated time in seconds or nanoseconds.
 * <p>
 * The measurement is thread-safe: each thread has its own start time, and the durations measured by all the threads
 * are accumulated. Thus, if several threads measure concurrently, e.g., forked SULs executed in parallel, the
 * accumulated time is the sum of their durations, which may exceed the wall-clock time.
 */
public class TimeMeasure {
    private final AtomicLong accumulatedTime = new AtomicLong();
    /**
     * The start time of the measurement of each thread, or null if the thread is not measuring.
     */
    private final ThreadLocal<Long> startTime = new ThreadLocal<>();

    /**
     * Starts a measurement on the current thread.
     *
     * @throws RuntimeException if the current thread is already measuring
     */
    public void start() {
        if (startTime.get() != null) {
            throw new RuntimeException("start is called before stop is called");
        }
        startTime.set(System.nanoTime());
    }

    /**
     * Stops the measurement of the current thread and accumulates its duration.
     *
     * @throws RuntimeException if the current thread is not measuring
     */
    public void stop() {
        Long start = startTime.get();
        if (start == null) {
            throw new RuntimeException("stop is called before start is called");
        }
        accumulatedTime.addAndGet(System.nanoTime() - start);
        startTime.remove();
    }

    /**
     * Clears the accumulated time and the measurement of the current thread.
     */
    public void reset() {
        startTime.remove();
        accumulatedTime.set(0);
    }

    public double getSecond() {
        return this.accumulatedTime.get() / 1000000000.0;
    }

    public double getNanosecond() {
        return (double) this.accumulatedTime.get();
    }
}
