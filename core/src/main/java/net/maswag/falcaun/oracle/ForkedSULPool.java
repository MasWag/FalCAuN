package net.maswag.falcaun.oracle;

import de.learnlib.exception.BatchInterruptedException;
import de.learnlib.oracle.MembershipOracle;
import de.learnlib.oracle.ThreadPool;
import de.learnlib.oracle.parallelism.DynamicParallelOracle;
import de.learnlib.oracle.parallelism.DynamicParallelOracleBuilder;
import de.learnlib.query.DefaultQuery;
import de.learnlib.query.Query;
import lombok.Getter;
import lombok.extern.slf4j.Slf4j;
import net.automatalib.word.Word;
import net.maswag.falcaun.NumericSUL;
import net.maswag.falcaun.PrefixExecution;
import org.jetbrains.annotations.Nullable;

import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.List;
import java.util.function.Supplier;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.LinkedBlockingQueue;
import java.util.concurrent.ThreadPoolExecutor;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;

/**
 * Executes independent input words on forks of a {@link NumericSUL} in parallel.
 * <p>
 * This is a thin layer over LearnLib's {@link DynamicParallelOracle}: each of the {@code parallelism} worker threads
 * has a membership oracle answering a query with the trace of the execution (or its failure) on the fork of the
 * thread. The fork is created by {@link NumericSUL#fork()} when the thread executes its first query. If the creation
 * fails, the failure is the outcome of the query, and the creation is retried for the next query of the thread. Thus, as in {@code ParallelOracleBuilders.newDynamicParallelOracle(SUL)},
 * a fork is always used by the same thread. This is necessary, e.g., for SULs implemented in Python by Jep, whose
 * interpreters are bound to a thread. When the pool is shut down, each worker thread closes its fork before it
 * terminates.
 * <p>
 * The pool only executes the SULs: the caller processes the results, e.g., updates the caches, on its own thread.
 */
@Slf4j
final class ForkedSULPool implements ThreadPool {
    /**
     * The outcome of an execution: either an execution result or a failure.
     *
     * @param execution the result if the execution succeeded, including the case that the system terminated early
     * @param failure   the cause if the execution failed
     */
    record Outcome(@Nullable PrefixExecution execution, @Nullable Exception failure) {
        boolean succeeded() {
            return execution != null;
        }
    }

    /**
     * The membership oracle of a worker thread, answering a query with the outcome of the execution of its input word
     * on the fork of the thread. It never throws, so that all the queries of a batch are answered even if some
     * executions or the creation of the fork fail.
     */
    private static final class ExecutionOracle implements MembershipOracle<List<Double>, Outcome> {
        private final Supplier<NumericSUL> forkFactory;
        @Nullable
        private NumericSUL fork;

        private ExecutionOracle(Supplier<NumericSUL> forkFactory) {
            this.forkFactory = forkFactory;
        }

        @Override
        public void processQueries(Collection<? extends Query<List<Double>, Outcome>> queries) {
            for (Query<List<Double>, Outcome> query : queries) {
                try {
                    if (fork == null) {
                        fork = forkFactory.get();
                    }
                    query.answer(new Outcome(NumericMembershipOracle.executePrefix(fork, query.getInput()), null));
                } catch (InterruptedException e) {
                    Thread.currentThread().interrupt();
                    query.answer(new Outcome(null, e));
                } catch (Exception e) {
                    query.answer(new Outcome(null, e));
                }
            }
        }
    }

    private static final AtomicInteger POOL_COUNT = new AtomicInteger();

    @Getter
    private final int parallelism;
    private final ExecutorService executor;
    private final DynamicParallelOracle<List<Double>, Outcome> oracle;
    /**
     * The fork used by each worker thread.
     */
    private final ThreadLocal<NumericSUL> forkOfThread = new ThreadLocal<>();
    /**
     * The worker threads created so far.
     */
    private final List<Thread> workers = Collections.synchronizedList(new ArrayList<>());
    private final AtomicInteger forkCount = new AtomicInteger();
    /**
     * The lock serializing the calls of {@link NumericSUL#fork()} by the worker threads, which is not necessarily
     * thread-safe.
     */
    private final Object forkLock = new Object();

    /**
     * @param root        the SUL to fork. It must be forkable. It is not executed by the pool.
     * @param parallelism the number of the forks executed in parallel
     */
    ForkedSULPool(NumericSUL root, int parallelism) {
        if (parallelism < 1) {
            throw new IllegalArgumentException("The parallelism must be positive: " + parallelism);
        }
        if (!root.canFork()) {
            throw new IllegalArgumentException("The SUL cannot be forked: " + root);
        }
        this.parallelism = parallelism;
        final int poolId = POOL_COUNT.incrementAndGet();
        final AtomicInteger threadCount = new AtomicInteger();
        // A fixed pool whose threads live until the shutdown, so that each fork stays bound to its thread.
        // Each thread closes its fork when it terminates.
        this.executor = new ThreadPoolExecutor(parallelism, parallelism, 0L, TimeUnit.MILLISECONDS,
                new LinkedBlockingQueue<>(), runnable -> {
            Thread thread = new Thread(() -> {
                try {
                    runnable.run();
                } finally {
                    closeFork();
                }
            }, "falcaun-sul-" + poolId + "-worker-" + threadCount.incrementAndGet());
            thread.setDaemon(true);
            workers.add(thread);
            return thread;
        });
        this.oracle = new DynamicParallelOracleBuilder<List<Double>, Outcome>(
                () -> new ExecutionOracle(() -> createFork(root)))
                .withCustomExecutor(executor)
                .withBatchSize(1)
                .create();
    }

    /**
     * Creates the fork of the current worker thread.
     *
     * @throws IllegalStateException if the fork is not a {@link NumericSUL}
     */
    private NumericSUL createFork(NumericSUL root) {
        final Object fork;
        synchronized (forkLock) {
            fork = root.fork();
        }
        if (!(fork instanceof NumericSUL numericFork)) {
            throw new IllegalStateException("The fork of a NumericSUL must be a NumericSUL: " + fork);
        }
        forkOfThread.set(numericFork);
        log.debug("Forked the SUL for {}: {} forks", Thread.currentThread().getName(), forkCount.incrementAndGet());
        return numericFork;
    }

    /**
     * Closes the fork of the current worker thread, if any.
     */
    private void closeFork() {
        NumericSUL fork = forkOfThread.get();
        if (fork == null) {
            return;
        }
        forkOfThread.remove();
        try {
            fork.close();
        } catch (Exception e) {
            log.warn("Failed to close a fork of the SUL", e);
        }
    }

    /**
     * Executes the input words in parallel.
     *
     * @param inputs the input words
     * @return the outcomes in the order of the inputs
     * @throws InterruptedException if the calling thread is interrupted while waiting for the executions
     */
    List<Outcome> executeAll(List<Word<List<Double>>> inputs) throws InterruptedException {
        List<DefaultQuery<List<Double>, Outcome>> queries = inputs.stream()
                .map(input -> new DefaultQuery<List<Double>, Outcome>(input)).toList();
        try {
            oracle.processQueries(queries);
        } catch (BatchInterruptedException e) {
            Thread.currentThread().interrupt();
            InterruptedException interrupted = new InterruptedException("Interrupted while executing the SULs in parallel");
            interrupted.initCause(e);
            throw interrupted;
        }
        return queries.stream().map(DefaultQuery::getOutput).toList();
    }

    /**
     * {@inheritDoc}
     * <p>
     * Each worker thread closes its fork. This method returns after all the worker threads terminate, i.e.,
     * {@link #isTerminated()} holds, unless the calling thread is interrupted while waiting. In that case, the
     * interrupt status is set, and the termination can be waited for by calling this method again.
     */
    @Override
    public void shutdown() {
        oracle.shutdown();
        awaitTermination();
    }

    /**
     * {@inheritDoc}
     * <p>
     * The worker threads are waited for as by {@link #shutdown()}.
     */
    @Override
    public void shutdownNow() {
        oracle.shutdownNow();
        awaitTermination();
    }

    /**
     * @return {@code true} if and only if the pool is shut down, i.e., it does not accept executions any more
     */
    boolean isShutdown() {
        return executor.isShutdown();
    }

    /**
     * @return {@code true} if and only if the pool is shut down and all the worker threads have terminated, i.e., all
     * the forks are closed
     */
    boolean isTerminated() {
        if (!executor.isTerminated()) {
            return false;
        }
        synchronized (workers) {
            return workers.stream().noneMatch(Thread::isAlive);
        }
    }

    /**
     * Waits until all the worker threads terminate, or the calling thread is interrupted.
     */
    private void awaitTermination() {
        try {
            while (!executor.awaitTermination(1, TimeUnit.MINUTES)) {
                log.info("Waiting for the executions of the forks of the SUL to finish");
            }
            // The executor terminates when its workers finish their tasks, which is before the worker threads close
            // their forks. Thus, we wait for the threads themselves.
            final List<Thread> threads;
            synchronized (workers) {
                threads = new ArrayList<>(workers);
            }
            for (Thread thread : threads) {
                thread.join();
            }
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
        }
    }

    /**
     * @return the number of the forks created so far
     */
    int forkCount() {
        return forkCount.get();
    }
}
