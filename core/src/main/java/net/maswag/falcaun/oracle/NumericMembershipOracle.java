package net.maswag.falcaun.oracle;

import de.learnlib.exception.SULException;
import de.learnlib.oracle.MembershipOracle;
import de.learnlib.oracle.ParallelOracle;
import de.learnlib.query.Query;
import net.automatalib.incremental.mealy.tree.IncrementalMealyTreeBuilder;
import net.automatalib.word.Word;
import net.automatalib.word.WordBuilder;
import org.jetbrains.annotations.Nullable;
import net.maswag.falcaun.NumericSUL;
import net.maswag.falcaun.abstraction.SignalDiscretizer;
import net.maswag.falcaun.signal.IODiscreteSignal;
import net.maswag.falcaun.signal.IOSignal;

import java.util.ArrayList;
import java.util.Collection;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.concurrent.ExecutionException;
import java.util.function.Function;

/**
 * The membership oracle for a {@link NumericSUL}.
 * <p>
 * This class is the single owner of the full-word executions of the SUL for membership queries and for the
 * robustness-based equivalence oracles. It maintains the following caches.
 * <ul>
 *     <li>The <em>abstract-output cache</em> maps an abstract input word to the abstract output word. It is
 *     independent of the properties.</li>
 *     <li>For each cost function registered by {@link #registerCostFunction(Function)}, the corresponding
 *     {@link RobustnessOracle} has a <em>robustness cache</em> mapping an abstract input word to the robustness
 *     values of its prefixes.</li>
 * </ul>
 * When the SUL is executed for a membership query, only the abstract output is computed and cached.
 * When the SUL is executed for a {@link RobustnessOracle}, the prefix-wise robustness values are computed for that
 * oracle and for the oracles registered after it, and cached. In both cases, the concrete trace is discarded after the
 * computation. Thus, a robustness value that is not cached requires another execution of the word even if its
 * abstract output is cached: an abstract output is not sufficient to compute the robustness.
 * <p>
 * Computing the robustness values only for the requesting oracle and the later ones keeps the computation cost of the
 * robustness values the same as the previous implementation sharing the observations among the cost oracles.
 * <p>
 * <b>Parallel execution.</b> If the parallelism is set to {@code k > 1} by {@link #setParallelism(int)} and the SUL can
 * be forked ({@link NumericSUL#canFork()}), the cache misses of a batch of queries ({@link #processQueries}) and the
 * words prefetched by a {@link RobustnessOracle} are executed in parallel on {@code k} forks of the SUL, created lazily
 * by the worker threads of a LearnLib {@link de.learnlib.oracle.parallelism.DynamicParallelOracle}. The SUL itself is
 * used for the sequential executions. The caches are updated only by the calling thread, in the order of the batch,
 * after the executions. Thus, for a deterministic SUL, the answers are the same as those of the sequential execution.
 * This class owns the worker threads of the forks: {@link #shutdown()} (or {@link #close()}) closes the forks on their
 * threads. The SUL itself is not closed.
 *
 * @author Masaki Waga {@literal <masakiwaga@gmail.com>}
 */
public class NumericMembershipOracle implements MembershipOracle.MealyMembershipOracle<String, String>,
        ParallelOracle<String, Word<String>>, AutoCloseable {
    private final NumericSUL sul;
    private final SignalDiscretizer discretizer;
    private final IncrementalMealyTreeBuilder<String, String> outputCache;
    private final List<RobustnessOracle> robustnessOracles = new ArrayList<>();
    /**
     * The number of the forks of {@link #sul} executed in parallel; 1 for the sequential execution.
     */
    private int parallelism = 1;
    /**
     * The pool of the forks of {@link #sul}, created at the first parallel execution.
     */
    @Nullable
    private ForkedSULPool pool;

    public NumericMembershipOracle(NumericSUL sul, SignalDiscretizer discretizer) {
        this.sul = sul;
        this.discretizer = discretizer;
        this.outputCache = new IncrementalMealyTreeBuilder<>(discretizer.constructAbstractAlphabet());
    }

    /** {@inheritDoc} */
    @Override
    public void processQueries(Collection<? extends Query<String, Word<String>>> queries) {
        if (isParallel() && queries.size() > 1) {
            // Execute the cache misses in parallel. The queries are then answered from the cache.
            WordBuilder<String> output = new WordBuilder<>();
            List<Word<String>> misses = new ArrayList<>();
            for (Query<String, Word<String>> q : queries) {
                if (!lookup(q.getInput(), output)) {
                    misses.add(q.getInput());
                }
            }
            List<Word<String>> maximal = maximalWords(misses);
            if (maximal.size() > 1) {
                executeInParallel(maximal, null);
            }
        }
        for (Query<String, Word<String>> q : queries) {
            WordBuilder<String> output = new WordBuilder<>(q.getInput().size());
            Word<String> abstractOutput = lookup(q.getInput(), output) ? output.toWord() : execute(q.getInput(), null);
            q.answer(abstractOutput.suffix(q.getSuffix().length()));
        }
    }

    /**
     * Sets the number of the SUL executions in parallel.
     * <p>
     * With {@code parallelism > 1}, if the SUL can be forked, independent executions are run in parallel on
     * {@code parallelism} forks of the SUL. Otherwise, the SUL is executed sequentially. If the parallelism is changed,
     * the existing forks are closed.
     *
     * @param parallelism the number of the SUL executions in parallel; 1 (the default) for the sequential execution
     * @throws IllegalArgumentException if {@code parallelism < 1}
     */
    public void setParallelism(int parallelism) {
        if (parallelism < 1) {
            throw new IllegalArgumentException("The parallelism must be positive: " + parallelism);
        }
        if (parallelism != this.parallelism) {
            shutdown();
        }
        this.parallelism = parallelism;
    }

    /**
     * @return the number of the SUL executions in parallel; 1 for the sequential execution
     */
    public int getParallelism() {
        return parallelism;
    }

    /**
     * @return {@code true} if and only if the SUL is executed in parallel, i.e., the parallelism is more than one and
     * the SUL can be forked
     */
    public boolean isParallel() {
        return parallelism > 1 && sul.canFork();
    }

    /**
     * {@inheritDoc}
     * <p>
     * The forks of the SUL are closed, each on its own thread. The SUL given to the constructor is not closed. The
     * forks are created again if the SUL is executed in parallel later.
     */
    @Override
    public void shutdown() {
        if (pool != null) {
            pool.shutdown();
            pool = null;
        }
    }

    /**
     * {@inheritDoc}
     * <p>
     * The forks of the SUL are closed as by {@link #shutdown()}.
     */
    @Override
    public void shutdownNow() {
        if (pool != null) {
            pool.shutdownNow();
            pool = null;
        }
    }

    /**
     * {@inheritDoc}
     * <p>
     * This is the same as {@link #shutdown()}.
     */
    @Override
    public void close() {
        shutdown();
    }

    /**
     * Executes words whose robustness values for {@code requester} are not cached, in parallel. The robustness
     * values and the abstract outputs are cached as if the words were executed by
     * {@link RobustnessOracle#processQueryWithCost}, and the executions are counted by {@code requester}. A word that is
     * a proper prefix of another word is not executed because its robustness value is cached by the execution of the
     * longer word. This is a no-op unless the SUL is executed in parallel.
     *
     * @param words     the words to execute
     * @param requester the oracle requesting the executions
     */
    void prefetch(Collection<Word<String>> words, RobustnessOracle requester) {
        if (!isParallel()) {
            return;
        }
        // The robustness values of the prefixes of an executed word are cached, too.
        List<Word<String>> missing = maximalWords(words.stream().filter(requester::requiresExecution).toList());
        if (missing.size() > 1) {
            executeInParallel(missing, requester);
        }
    }

    /**
     * Returns the words that are not proper prefixes of other words, without duplicates, in the order of their first
     * occurrences. The abstract outputs of the omitted words are obtained from the cache after the execution of the
     * returned words.
     */
    private static List<Word<String>> maximalWords(List<Word<String>> words) {
        List<Word<String>> unique = new ArrayList<>(new LinkedHashSet<>(words));
        return unique.stream().filter(w -> unique.stream().noneMatch(v -> v.size() > w.size() && w.isPrefixOf(v)))
                .toList();
    }

    /**
     * Executes the words in parallel and records the results in the order of the words. If some executions fail, the
     * successful executions are recorded and the failure of the first failed word in the order is thrown.
     *
     * @param words     the abstract input words
     * @param requester the oracle requesting the execution, or null for membership queries
     * @throws SULException if an execution fails
     */
    private void executeInParallel(List<Word<String>> words, @Nullable RobustnessOracle requester) {
        if (words.isEmpty()) {
            return;
        }
        if (pool == null) {
            pool = new ForkedSULPool(sul, parallelism);
        }
        final List<Word<List<Double>>> concreteInputs = words.stream().map(discretizer::mapInput).toList();
        final List<ForkedSULPool.Outcome> outcomes;
        try {
            outcomes = pool.executeAll(concreteInputs);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw executionFailure(words.get(0), concreteInputs.get(0), e);
        }
        SULException failure = null;
        for (int i = 0; i < words.size(); i++) {
            ForkedSULPool.Outcome outcome = outcomes.get(i);
            if (requester != null) {
                requester.countEvaluation();
            }
            if (outcome.succeeded()) {
                recordExecution(words.get(i), outcome.trace(), requester);
                if (requester != null) {
                    requester.markPrefetched(words.get(i));
                }
            } else if (failure == null) {
                failure = executionFailure(words.get(i), concreteInputs.get(i), outcome.failure());
            }
        }
        if (failure != null) {
            throw failure;
        }
    }

    /**
     * Registers a cost function and returns the oracle computing its robustness values.
     * The robustness values for {@code costFunc} are computed for the executions of the SUL requested by the returned
     * oracle or by the oracles registered before it.
     *
     * @param costFunc the cost function, typically an STL formula
     * @return the oracle computing the robustness values for {@code costFunc}
     */
    public RobustnessOracle registerCostFunction(Function<IOSignal<List<Double>>, Double> costFunc) {
        RobustnessOracle oracle = new RobustnessOracle(this, costFunc, discretizer.constructAbstractAlphabet());
        robustnessOracles.add(oracle);
        return oracle;
    }

    /**
     * Looks up the abstract-output cache.
     *
     * @return {@code true} if and only if the abstract output for {@code abstractInput} is cached.
     */
    boolean lookup(Word<String> abstractInput, WordBuilder<String> output) {
        output.clear();
        return outputCache.lookup(abstractInput, output);
    }

    /**
     * Executes the SUL for an abstract input word and updates the abstract-output cache.
     * If {@code requester} is not null, the robustness caches of {@code requester} and the oracles registered after it
     * are also updated.
     *
     * @param abstractInput the abstract input word
     * @param requester     the oracle requesting the execution, or null for a membership query
     * @return the abstract output word
     * @throws SULException if the execution of the SUL fails
     */
    Word<String> execute(Word<String> abstractInput, @Nullable RobustnessOracle requester) {
        final Word<List<Double>> concreteInput = discretizer.mapInput(abstractInput);
        final IOSignal<List<Double>> trace;
        try {
            trace = sul.execute(concreteInput);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw executionFailure(abstractInput, concreteInput, e);
        } catch (ExecutionException | RuntimeException e) {
            throw executionFailure(abstractInput, concreteInput, e);
        }
        return recordExecution(abstractInput, trace, requester);
    }

    /**
     * Records the result of an execution in the caches. This is called only by the thread using this oracle.
     *
     * @param abstractInput the abstract input word
     * @param trace         the trace of the execution
     * @param requester     the oracle requesting the execution, or null for a membership query
     * @return the abstract output word
     */
    private Word<String> recordExecution(Word<String> abstractInput, IOSignal<List<Double>> trace,
                                         @Nullable RobustnessOracle requester) {
        assert trace.size() == abstractInput.size();

        final Word<String> abstractOutput = Word.fromList(trace.stream().map(discretizer::mapOutput).toList());
        outputCache.insert(abstractInput, abstractOutput);
        if (requester != null) {
            for (RobustnessOracle oracle : robustnessOracles.subList(robustnessOracles.indexOf(requester), robustnessOracles.size())) {
                oracle.insert(abstractInput, prefixRobustness(trace, oracle.getCostFunc()));
            }
        }
        return abstractOutput;
    }

    /**
     * Computes the robustness values of the non-empty prefixes of a concrete trace.
     * The cost function is applied to the concrete signals including the derived signals.
     */
    private Word<Double> prefixRobustness(IOSignal<List<Double>> trace, Function<IOSignal<List<Double>>, Double> costFunc) {
        // The first element of the prefixes is the empty prefix
        return Word.fromList(trace.prefixes(false).stream().skip(1)
                .map(prefix -> new IODiscreteSignal<>(prefix.getInputSignal(),
                        Word.fromList(prefix.stream().map(discretizer::mapConcrete).toList())))
                .map(costFunc).toList());
    }

    private static SULException executionFailure(Word<String> abstractInput, Word<List<Double>> concreteInput, Exception cause) {
        return new SULException(new IllegalStateException(
                "Failed to execute numeric SUL for abstract input " + abstractInput
                        + " mapped to concrete input " + concreteInput, cause));
    }
}
