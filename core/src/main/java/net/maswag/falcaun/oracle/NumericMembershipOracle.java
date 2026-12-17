package net.maswag.falcaun.oracle;

import de.learnlib.exception.SULException;
import de.learnlib.oracle.MembershipOracle;
import de.learnlib.oracle.ParallelOracle;
import de.learnlib.query.Query;
import lombok.extern.slf4j.Slf4j;
import net.automatalib.incremental.ConflictException;
import net.automatalib.incremental.mealy.tree.IncrementalMealyTreeBuilder;
import net.automatalib.word.Word;
import net.automatalib.word.WordBuilder;
import org.jetbrains.annotations.Nullable;
import net.maswag.falcaun.NumericSUL;
import net.maswag.falcaun.PrefixExecution;
import net.maswag.falcaun.abstraction.SignalDiscretizer;
import net.maswag.falcaun.signal.IODiscreteSignal;
import net.maswag.falcaun.signal.IOSignal;

import java.util.ArrayList;
import java.util.Collection;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ExecutionException;
import java.util.function.Function;

import static net.maswag.falcaun.abstraction.SignalDiscretizer.UNDEFINED_OUTPUT;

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
 * <b>Admissible inputs.</b> The input words may be restricted by an {@link AdmissibleLanguage}. The membership queries
 * are totalized by the reserved output &perp; ({@link SignalDiscretizer#UNDEFINED_OUTPUT}): for an input word w = uv,
 * where u is the longest admissible prefix of w, only u is executed, and the answer is the abstract output of u
 * followed by &perp; for each letter of v. Similarly, if the system terminates during the execution
 * ({@link NumericSUL#isTerminated()}), the outputs of the inputs after the termination are &perp;. &perp; is never
 * mapped to a concrete output, and the robustness values are only of the executed inputs (see {@link RobustnessOracle}).
 * <p>
 * <b>Parallel execution.</b> If the parallelism is set to {@code k > 1} by {@link #setParallelism(int)} and the SUL can
 * be forked ({@link NumericSUL#canFork()}), the cache misses of a batch of queries ({@link #processQueries}) and the
 * words prefetched by a {@link RobustnessOracle} are executed in parallel on {@code k} forks of the SUL, created lazily
 * by the worker threads of a LearnLib {@link de.learnlib.oracle.parallelism.DynamicParallelOracle}. The SUL itself is
 * used for the sequential executions. The caches are updated only by the calling thread, in the order of the batch,
 * after the executions. A failed parallel execution is not thrown immediately: it is deferred until its word is
 * executed in the original order, and it is discarded if the word is not executed before the next parallel execution.
 * A word that is a proper prefix of another word of the same parallel execution is not executed: it is answered from
 * the execution of the longer word. Thus, for a deterministic SUL whose execution of a word fails only if the
 * executions of its extensions fail as well, the answers and the thrown failures are the same as those of the
 * sequential execution; only some additional executions may be done speculatively. This class owns the worker threads of the
 * forks: {@link #shutdown()} (or {@link #close()}) closes the forks on their threads. The SUL itself is not closed.
 *
 * @author Masaki Waga {@literal <masakiwaga@gmail.com>}
 */
@Slf4j
public class NumericMembershipOracle implements MembershipOracle.MealyMembershipOracle<String, String>,
        ParallelOracle<String, Word<String>>, AutoCloseable {
    private final NumericSUL sul;
    private final SignalDiscretizer discretizer;
    private final AdmissibleLanguage<String> admissibleLanguage;
    /**
     * The abstract outputs of the executed words. They do not have {@link SignalDiscretizer#UNDEFINED_OUTPUT}.
     */
    private final IncrementalMealyTreeBuilder<String, String> outputCache;
    /**
     * The executed words such that the system terminated by their last inputs. The outputs of the inputs after them are
     * {@link SignalDiscretizer#UNDEFINED_OUTPUT}. They are not in {@link #outputCache} because each node of the tree
     * takes space linear in the size of the alphabet.
     */
    private final Set<Word<String>> terminatedWords = new HashSet<>();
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
    /**
     * The failures of the latest parallel execution, which are thrown when their words are executed in the original
     * order by {@link #execute}.
     */
    private final Map<Word<String>, SULException> deferredFailures = new HashMap<>();

    /**
     * Constructs the membership oracle such that all the input words are admissible.
     */
    public NumericMembershipOracle(NumericSUL sul, SignalDiscretizer discretizer) {
        this(sul, discretizer, AdmissibleLanguage.unrestricted(discretizer.constructAbstractAlphabet()));
    }

    /**
     * @param sul                the system under learning
     * @param discretizer        the mapper between the abstract and concrete signals
     * @param admissibleLanguage the language of the abstract input words that can be executed by {@code sul}
     */
    public NumericMembershipOracle(NumericSUL sul, SignalDiscretizer discretizer, AdmissibleLanguage<String> admissibleLanguage) {
        this.sul = sul;
        this.discretizer = discretizer;
        this.admissibleLanguage = admissibleLanguage;
        this.outputCache = new IncrementalMealyTreeBuilder<>(discretizer.constructAbstractAlphabet());
    }

    /**
     * @return the language of the abstract input words that can be executed by the SUL
     */
    public AdmissibleLanguage<String> getAdmissibleLanguage() {
        return admissibleLanguage;
    }

    /** {@inheritDoc} */
    @Override
    public void processQueries(Collection<? extends Query<String, Word<String>>> queries) {
        if (isParallel() && queries.size() > 1) {
            // Execute the cache misses in parallel. The queries are then answered from the cache in their order, and
            // a failed execution is thrown when its query is answered.
            WordBuilder<String> output = new WordBuilder<>();
            List<Word<String>> misses = new ArrayList<>();
            for (Query<String, Word<String>> q : queries) {
                if (!lookup(q.getInput(), output)) {
                    misses.add(admissibleLanguage.longestAdmissiblePrefix(q.getInput()));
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
     * The forks of the SUL are closed, each on its own thread. This method returns after all the forks are closed,
     * unless the calling thread is interrupted while waiting. In that case, the interrupt status is set, and the forks
     * still running are waited for again by the next call of this method, of {@link #shutdownNow()}, or of
     * {@link #close()}, and before the next parallel execution. The SUL given to the constructor is not closed. The
     * forks are created again if the SUL is executed in parallel later.
     */
    @Override
    public void shutdown() {
        if (pool != null) {
            pool.shutdown();
            releaseTerminatedPool();
        }
    }

    /**
     * {@inheritDoc}
     * <p>
     * The forks of the SUL are closed and waited for as by {@link #shutdown()}.
     */
    @Override
    public void shutdownNow() {
        if (pool != null) {
            pool.shutdownNow();
            releaseTerminatedPool();
        }
    }

    /**
     * @return {@code true} if and only if some forks of the SUL may still be open, e.g., after a shutdown interrupted
     * while waiting for them
     */
    public boolean hasOpenForks() {
        return pool != null && !pool.isTerminated();
    }

    /**
     * Forgets the pool if all its forks are closed. Otherwise, the pool is kept to wait for its forks later.
     */
    private void releaseTerminatedPool() {
        if (pool != null && pool.isTerminated()) {
            pool = null;
        } else {
            log.warn("The shutdown of the forks of the SUL is interrupted. The forks still running are waited for later.");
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
     * Executes words whose abstract outputs are not cached, in parallel, so that the following membership queries
     * of the words are answered from the cache. The failures are deferred as in {@link #processQueries}. A word that is
     * a proper prefix of another word is not executed because its abstract output is cached by the execution of the
     * longer word. This is a no-op unless the SUL is executed in parallel.
     *
     * @param words the words to be queried
     */
    void prefetch(Collection<Word<String>> words) {
        if (!isParallel()) {
            return;
        }
        WordBuilder<String> output = new WordBuilder<>();
        List<Word<String>> missing = maximalWords(words.stream().filter(w -> !lookup(w, output))
                .map(admissibleLanguage::longestAdmissiblePrefix).toList());
        if (missing.size() > 1) {
            executeInParallel(missing, null);
        }
    }

    /**
     * Executes words whose robustness values for {@code requester} are not cached, in parallel. The robustness
     * values and the abstract outputs are cached as if the words were executed by
     * {@link RobustnessOracle#processQueryWithCost}, and the successful executions are counted by {@code requester}.
     * The failures are deferred as in {@link #processQueries}: they are thrown and counted when the words are queried
     * by {@link RobustnessOracle#processQueryWithCost}. The words not admissible are ignored because their queries
     * are rejected without an execution. A word that is a proper prefix of another word is not executed because its
     * robustness value is cached by the execution of the longer word. This is a no-op unless the SUL is executed in
     * parallel.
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
        Set<Word<String>> properPrefixes = new HashSet<>();
        for (Word<String> word : words) {
            for (int length = 0; length < word.size(); length++) {
                properPrefixes.add(word.prefix(length));
            }
        }
        return new LinkedHashSet<>(words).stream().filter(w -> !properPrefixes.contains(w)).toList();
    }

    /**
     * Executes the words in parallel and records the successful executions in the order of the words. The failures
     * are not thrown but deferred: each of them is thrown when its word is executed by {@link #execute}. The failures
     * deferred by the previous call are discarded.
     *
     * @param words     the admissible abstract input words
     * @param requester the oracle requesting the execution, or null for membership queries
     * @throws SULException if the calling thread is interrupted, or if the forks cannot be run at all
     */
    private void executeInParallel(List<Word<String>> words, @Nullable RobustnessOracle requester) {
        deferredFailures.clear();
        if (words.isEmpty()) {
            return;
        }
        final List<Word<List<Double>>> concreteInputs = words.stream().map(discretizer::mapInput).toList();
        final List<ForkedSULPool.Outcome> outcomes;
        try {
            outcomes = activePool().executeAll(concreteInputs);
        } catch (InterruptedException e) {
            // Stop the remaining executions. They are waited for by the next shutdown or parallel execution.
            pool.shutdownNow();
            Thread.currentThread().interrupt();
            throw executionFailure(words.get(0), concreteInputs.get(0), e);
        } catch (RuntimeException e) {
            throw executionFailure(words.get(0), concreteInputs.get(0), e);
        }
        for (int i = 0; i < words.size(); i++) {
            ForkedSULPool.Outcome outcome = outcomes.get(i);
            if (outcome.succeeded()) {
                recordExecution(words.get(i), outcome.execution(), requester);
                if (requester != null) {
                    requester.countEvaluation();
                    requester.markPrefetched(words.get(i));
                }
            } else {
                deferredFailures.put(words.get(i), executionFailure(words.get(i), concreteInputs.get(i), outcome.failure()));
            }
        }
    }

    /**
     * Returns the pool of the forks, creating it if necessary. A pool whose shutdown was interrupted is waited for
     * before a new pool is created.
     *
     * @throws InterruptedException if the calling thread is interrupted while waiting for the previous pool
     */
    private ForkedSULPool activePool() throws InterruptedException {
        if (pool != null && pool.isShutdown()) {
            pool.shutdown();
            if (!pool.isTerminated()) {
                throw new InterruptedException("Interrupted while waiting for the previous forks of the SUL");
            }
            pool = null;
        }
        if (pool == null) {
            pool = new ForkedSULPool(sul, parallelism);
        }
        return pool;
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
        return registerCostFunction(costFunc, new BestObservationRecorder());
    }

    /**
     * Registers a cost function as {@link #registerCostFunction(Function)} and records the scores returned by the
     * returned oracle in the given recorder.
     *
     * @param costFunc the cost function, typically an STL formula
     * @param recorder the recorder of the scores. The oracles for the same objective can share a recorder.
     * @return the oracle computing the robustness values for {@code costFunc}
     */
    public RobustnessOracle registerCostFunction(Function<IOSignal<List<Double>>, Double> costFunc, BestObservationRecorder recorder) {
        RobustnessOracle oracle = new RobustnessOracle(this, costFunc, discretizer.constructAbstractAlphabet(), recorder);
        robustnessOracles.add(oracle);
        return oracle;
    }

    /**
     * Looks up the abstract output of a word that can be determined without executing the SUL.
     *
     * @return {@code true} if and only if the abstract output for {@code abstractInput} is determined by the cache and
     * the admissible language.
     */
    boolean lookup(Word<String> abstractInput, WordBuilder<String> output) {
        output.clear();
        if (outputCache.lookup(abstractInput, output)) {
            return true;
        }
        // The output has the outputs of the longest cached prefix. The remaining inputs are not executed if the
        // system has terminated or if all the admissible inputs are cached.
        final int cached = output.size();
        if (terminatedWords.contains(abstractInput.prefix(cached)) || cached >= admissibleLanguage.longestAdmissiblePrefix(abstractInput).length()) {
            output.repeatAppend(abstractInput.length() - cached, UNDEFINED_OUTPUT);
            return true;
        }
        return false;
    }

    /**
     * Returns the number of the executed inputs of a word, i.e., the length of its output before the first
     * {@link SignalDiscretizer#UNDEFINED_OUTPUT}.
     */
    static int executedLength(List<String> output) {
        final int undefined = output.indexOf(UNDEFINED_OUTPUT);
        return undefined < 0 ? output.size() : undefined;
    }

    /**
     * Executes the SUL for the longest admissible prefix of an abstract input word and updates the abstract-output cache.
     * If {@code requester} is not null, the robustness caches of {@code requester} and the oracles registered after it
     * are also updated.
     *
     * @param word      the abstract input word whose output is not determined by {@link #lookup}
     * @param requester the oracle requesting the execution, or null for a membership query
     * @return the abstract output word of {@code word}
     * @throws SULException if the execution of the SUL fails, or if the parallel execution of the word failed
     */
    Word<String> execute(Word<String> word, @Nullable RobustnessOracle requester) {
        final Word<String> abstractInput = admissibleLanguage.longestAdmissiblePrefix(word);
        final SULException deferred = deferredFailures.remove(abstractInput);
        if (deferred != null) {
            throw deferred;
        }
        final Word<List<Double>> concreteInput = discretizer.mapInput(abstractInput);
        final PrefixExecution execution;
        try {
            execution = executePrefix(sul, concreteInput);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
            throw executionFailure(abstractInput, concreteInput, e);
        } catch (ExecutionException | RuntimeException e) {
            throw executionFailure(abstractInput, concreteInput, e);
        }
        recordExecution(abstractInput, execution, requester);
        final WordBuilder<String> output = new WordBuilder<>(word.size());
        lookup(word, output);
        return output.toWord();
    }

    /**
     * Executes a concrete input word on the SUL or its fork until it ends or the system terminates.
     *
     * @throws IllegalStateException if the SUL violates the contract of {@link NumericSUL#executePrefix}
     */
    static PrefixExecution executePrefix(NumericSUL sul, Word<List<Double>> concreteInput)
            throws InterruptedException, ExecutionException {
        final PrefixExecution execution = sul.executePrefix(concreteInput);
        final int executed = execution.trace().size();
        if (executed > concreteInput.size() || (executed < concreteInput.size() && (executed == 0 || !execution.terminated()))) {
            throw new IllegalStateException("The SUL executed " + executed + " of " + concreteInput.size()
                    + " inputs although it " + (execution.terminated() ? "terminated" : "did not terminate"));
        }
        return execution;
    }

    /**
     * Records the result of an execution in the caches. This is called only by the thread using this oracle.
     *
     * @param abstractInput the abstract input word
     * @param execution     the result of the execution
     * @param requester     the oracle requesting the execution, or null for a membership query
     * @throws IllegalStateException if the discretizer returns {@link SignalDiscretizer#UNDEFINED_OUTPUT}
     * @throws ConflictException     if the result is not consistent with the previous executions, i.e., the system is not
     *                               deterministic
     */
    private void recordExecution(Word<String> abstractInput, PrefixExecution execution, @Nullable RobustnessOracle requester) {
        final IOSignal<List<Double>> trace = execution.trace();
        final Word<String> executedInput = abstractInput.prefix(trace.size());
        final Word<String> abstractOutput = Word.fromList(trace.stream().map(discretizer::mapOutput).toList());
        if (abstractOutput.asList().contains(UNDEFINED_OUTPUT)) {
            throw new IllegalStateException("The abstract output " + UNDEFINED_OUTPUT + " is reserved for the inputs not executed");
        }
        checkTermination(executedInput, execution.terminated());
        outputCache.insert(executedInput, abstractOutput);
        if (execution.terminated()) {
            terminatedWords.add(executedInput);
        }
        if (requester != null) {
            for (RobustnessOracle oracle : robustnessOracles.subList(robustnessOracles.indexOf(requester), robustnessOracles.size())) {
                oracle.insert(executedInput, prefixRobustness(trace, oracle.getCostFunc()));
            }
        }
    }

    /**
     * Checks that the termination of an execution is the same as that of the previous executions.
     * <p>
     * It suffices to check the longest prefix in {@link #outputCache}: the system did not terminate by the shorter ones
     * because the cache has their extensions.
     *
     * @param executedInput the executed inputs
     * @param terminated    whether the system terminated by the last input
     * @throws ConflictException if the previous executions are different
     */
    private void checkTermination(Word<String> executedInput, boolean terminated) {
        final WordBuilder<String> cachedOutput = new WordBuilder<>(executedInput.length());
        outputCache.lookup(executedInput, cachedOutput);
        final Word<String> cached = executedInput.prefix(cachedOutput.size());
        final boolean previous = terminatedWords.contains(cached);
        if (!cached.isEmpty() && previous != (terminated && cached.length() == executedInput.length())) {
            throw new ConflictException("The system " + (previous ? "terminated" : "did not terminate") + " by " + cached
                    + " in a previous execution, but it is different in the execution of " + executedInput);
        }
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
