package net.maswag.falcaun;

import de.learnlib.exception.SULException;
import de.learnlib.sul.SUL;
import lombok.Getter;
import lombok.Setter;
import net.automatalib.word.Word;
import net.maswag.falcaun.signal.IODiscreteSignal;
import net.maswag.falcaun.signal.IOSignal;
import net.maswag.falcaun.signal.IOSignalPiece;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.locks.LockSupport;

/**
 * A forkable numeric SUL for the tests of the parallel execution. The output is the running sum of the inputs modulo
 * {@code modulus}. The forks share the counters and the records with the original SUL.
 */
public class ForkableCountingSUL implements NumericSUL {
    /**
     * The state shared by a SUL and its forks.
     */
    public static final class Shared {
        @Getter
        private final AtomicInteger executionCount = new AtomicInteger();
        /**
         * The number of the executions in progress.
         */
        @Getter
        private final AtomicInteger active = new AtomicInteger();
        @Getter
        private final AtomicInteger maxActive = new AtomicInteger();
        /**
         * The names of the threads executing the SULs, in the order of the executions.
         */
        @Getter
        private final List<String> executingThreads = Collections.synchronizedList(new ArrayList<>());
        /**
         * The names of the threads closing the forks.
         */
        @Getter
        private final List<String> closingThreads = Collections.synchronizedList(new ArrayList<>());
        /**
         * The closed SULs in the order of the closures: {@code "fork"} or {@code "root"}.
         */
        @Getter
        private final List<String> closedSULs = Collections.synchronizedList(new ArrayList<>());
        /**
         * Whether the interrupt status was set when the original SUL was closed.
         */
        @Getter
        private volatile boolean rootClosedWhileInterrupted = false;
        /**
         * The number of the successful forks.
         */
        @Getter
        private final AtomicInteger forkCount = new AtomicInteger();
        /**
         * The number of the next calls of {@link #fork()} that fail.
         */
        @Getter
        private final AtomicInteger failingForks = new AtomicInteger();
        /**
         * If true, the delay of each execution is not cut by an interrupt.
         */
        @Getter
        @Setter
        private volatile boolean uninterruptible = false;
    }

    @Getter
    private final Shared shared;
    private final double modulus;
    private final long delayMillis;
    private final Double failingInput;
    private final boolean isFork;
    private double sum = 0.0;

    /**
     * @param modulus      the modulus of the running sum
     * @param delayMillis  the duration of each execution of a word
     * @param failingInput the input value making the execution fail, or null
     */
    public ForkableCountingSUL(double modulus, long delayMillis, Double failingInput) {
        this(new Shared(), modulus, delayMillis, failingInput, false);
    }

    private ForkableCountingSUL(Shared shared, double modulus, long delayMillis, Double failingInput, boolean isFork) {
        this.shared = shared;
        this.modulus = modulus;
        this.delayMillis = delayMillis;
        this.failingInput = failingInput;
        this.isFork = isFork;
    }

    @Override
    public void pre() {
        shared.executionCount.incrementAndGet();
        sum = 0.0;
    }

    @Override
    public IOSignalPiece<List<Double>> step(List<Double> input) {
        if (failingInput != null && input.get(0).equals(failingInput)) {
            throw new SULException(new IllegalStateException("failing input " + input));
        }
        sum = (sum + input.get(0)) % modulus;
        return new IOSignalPiece<>(input, Collections.singletonList(sum));
    }

    @Override
    public IOSignal<List<Double>> execute(Word<List<Double>> inputSignal) throws InterruptedException {
        int now = shared.active.incrementAndGet();
        shared.maxActive.accumulateAndGet(now, Math::max);
        shared.executingThreads.add(Thread.currentThread().getName());
        try {
            delay();
            pre();
            List<List<Double>> outputs = new ArrayList<>();
            for (List<Double> input : inputSignal) {
                outputs.add(step(input).getOutputSignal());
            }
            return new IODiscreteSignal<>(inputSignal, Word.fromList(outputs));
        } finally {
            shared.active.decrementAndGet();
        }
    }

    private void delay() throws InterruptedException {
        if (!shared.uninterruptible) {
            Thread.sleep(delayMillis);
            return;
        }
        final long deadline = System.nanoTime() + TimeUnit.MILLISECONDS.toNanos(delayMillis);
        for (long remaining = deadline - System.nanoTime(); remaining > 0; remaining = deadline - System.nanoTime()) {
            // An interrupt only wakes up parkNanos
            LockSupport.parkNanos(remaining);
        }
    }

    @Override
    public int getExecutionCount() {
        return shared.executionCount.get();
    }

    @Override
    public double getSimulationTimeSecond() {
        return 0.0;
    }

    @Override
    public void clear() {
        shared.executionCount.set(0);
    }

    @Override
    public boolean canFork() {
        return true;
    }

    @Override
    public SUL<List<Double>, IOSignalPiece<List<Double>>> fork() {
        if (shared.failingForks.getAndUpdate(n -> Math.max(0, n - 1)) > 0) {
            throw new IllegalStateException("failing fork");
        }
        shared.forkCount.incrementAndGet();
        return new ForkableCountingSUL(shared, modulus, delayMillis, failingInput, true);
    }

    @Override
    public void close() {
        if (isFork) {
            shared.closingThreads.add(Thread.currentThread().getName());
        }
        shared.closedSULs.add(isFork ? "fork" : "root");
        if (!isFork) {
            shared.rootClosedWhileInterrupted = Thread.currentThread().isInterrupted();
        }
    }
}
