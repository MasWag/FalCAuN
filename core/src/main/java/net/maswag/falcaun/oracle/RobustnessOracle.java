package net.maswag.falcaun.oracle;

import de.learnlib.query.Query;
import lombok.AccessLevel;
import lombok.Getter;
import lombok.extern.slf4j.Slf4j;
import net.automatalib.alphabet.Alphabet;
import net.automatalib.incremental.mealy.tree.IncrementalMealyTreeBuilder;
import net.automatalib.word.Word;
import net.automatalib.word.WordBuilder;
import net.maswag.falcaun.signal.IOSignal;
import org.jetbrains.annotations.Nullable;

import java.util.Collection;
import java.util.HashSet;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.function.Function;

/**
 * Answers membership queries together with the robustness value for a cost function.
 * <p>
 * The SUL is executed by the {@link NumericMembershipOracle} that created this oracle. This oracle owns only the
 * robustness cache for its cost function, which maps an abstract input word to the robustness values of its prefixes.
 * The cache is filled by the executions requested by this oracle or by the oracles registered before it.
 * <p>
 * Unlike the membership queries, the robustness is defined only for the nonempty admissible words
 * ({@link NumericMembershipOracle#getAdmissibleLanguage()}): the other words are rejected without executing the SUL. If
 * the system terminates before all the inputs are executed, the robustness is of the executed inputs.
 * <p>
 * If the SUL is executed in parallel ({@link NumericMembershipOracle#isParallel()}), the equivalence oracles can
 * {@link #prefetch} the words they are going to query so that they are executed in parallel. The following queries
 * of the prefetched words are answered from the cache exactly as if they were executed then. A failed execution is
 * thrown when its word is queried, as if it were executed then.
 *
 * @see NumericMembershipOracle#registerCostFunction(Function)
 */
@Slf4j
public class RobustnessOracle implements EvaluationCountable {
    private final NumericMembershipOracle owner;
    @Getter(AccessLevel.PACKAGE)
    private final Function<IOSignal<List<Double>>, Double> costFunc;
    private final IncrementalMealyTreeBuilder<String, Double> robustnessCache;
    /**
     * The recorder of the scores returned by {@link #evaluate}. It can be shared with other oracles.
     */
    private final BestObservationRecorder recorder;
    /**
     * The words executed by {@link #prefetch} and not queried yet by {@link #processQueryWithCost}.
     */
    private final Set<Word<String>> prefetched = new HashSet<>();
    /**
     * The number of the SUL executions triggered by this oracle. A successful execution prefetched by
     * {@link #prefetch} is counted when it is executed. A failed prefetched execution is counted when its word is
     * queried by {@link #processQueryWithCost}, and not counted if the word is never queried. Thus, this is the number
     * of the executions that the sequential execution would trigger, plus the successful speculative executions.
     */
    @Getter
    private int evaluateCount = 0;

    RobustnessOracle(NumericMembershipOracle owner, Function<IOSignal<List<Double>>, Double> costFunc, Alphabet<String> abstractAlphabet) {
        this(owner, costFunc, abstractAlphabet, new BestObservationRecorder());
    }

    RobustnessOracle(NumericMembershipOracle owner, Function<IOSignal<List<Double>>, Double> costFunc, Alphabet<String> abstractAlphabet,
                     BestObservationRecorder recorder) {
        this.owner = owner;
        this.costFunc = costFunc;
        this.robustnessCache = new IncrementalMealyTreeBuilder<>(abstractAlphabet);
        this.recorder = Objects.requireNonNull(recorder);
    }

    /**
     * The robustness value of a query.
     *
     * @param robustness    the robustness value of the trace for {@code executedInput}
     * @param executedInput the abstract input word actually executed. This is a proper prefix of the input word of the
     *                      query if the system terminated early.
     */
    record Evaluation(double robustness, Word<String> executedInput) {
    }

    /**
     * Answers the query and returns the robustness value of its input word.
     *
     * @param query the query to answer
     * @return the robustness value of the executed inputs of the query
     * @throws IllegalArgumentException if the input word is empty or not admissible
     * @see #evaluate(Query)
     */
    double processQueryWithCost(Query<String, Word<String>> query) {
        return evaluate(query).robustness();
    }

    /**
     * Answers the query and returns the robustness value together with the executed input word.
     * <p>
     * The SUL is executed if the abstract output or the robustness value is not cached, or if the cached robustness
     * value is infinite. A word executed by {@link #prefetch} and not queried yet is answered from the cache even if
     * its robustness value is infinite, as if it were executed now.
     * <p>
     * The returned score is recorded for {@link #getBestObservation()} exactly once, also if it is cached. A failed query
     * is not recorded.
     *
     * @param query the query to answer
     * @return the robustness value and the input word for which it is defined
     * @throws IllegalArgumentException if the input word is empty or not admissible. The SUL is not executed.
     */
    Evaluation evaluate(Query<String, Word<String>> query) {
        final Word<String> input = query.getInput();
        if (!isEvaluable(input)) {
            throw new IllegalArgumentException("The robustness is defined only for nonempty admissible words: " + input);
        }
        final WordBuilder<String> output = new WordBuilder<>(input.size());

        final boolean fresh = prefetched.remove(input);
        Evaluation evaluation = lookup(input, output);
        final boolean execute = evaluation == null || (!fresh && Double.isInfinite(evaluation.robustness()));
        if (execute) {
            evaluateCount++;
            owner.execute(input, this);
            evaluation = Objects.requireNonNull(lookup(input, output));
        }
        if ((execute || fresh) && Double.isInfinite(evaluation.robustness())) {
            log.warn("Infinite robustness is detected. {} {}", evaluation.robustness(), evaluation.executedInput());
        }

        query.answer(output.toWord().suffix(query.getSuffix().length()));
        recorder.record(evaluation.robustness(), evaluation.executedInput(), input);
        return evaluation;
    }

    /**
     * @return the lowest score returned by this oracle or by the oracles sharing its recorder
     */
    BestObservation getBestObservation() {
        return recorder.getBest();
    }

    /**
     * @return the language of the input words for which the robustness is defined, except for the empty word
     */
    AdmissibleLanguage<String> getAdmissibleLanguage() {
        return owner.getAdmissibleLanguage();
    }

    /**
     * @return {@code true} if and only if the robustness is defined for the word, i.e., it is nonempty and admissible
     */
    private boolean isEvaluable(Word<String> input) {
        return !input.isEmpty() && owner.getAdmissibleLanguage().isAdmissible(input);
    }

    /**
     * Looks up the abstract output and the robustness value of a nonempty admissible word.
     *
     * @param output the builder to store the abstract output
     * @return the cached evaluation, or null if the abstract output or the robustness value is not cached
     */
    @Nullable
    private Evaluation lookup(Word<String> input, WordBuilder<String> output) {
        if (!owner.lookup(input, output)) {
            return null;
        }
        final Word<String> executedInput = input.prefix(NumericMembershipOracle.executedLength(output));
        final WordBuilder<Double> robustness = new WordBuilder<>(executedInput.size());
        return robustnessCache.lookup(executedInput, robustness)
                ? new Evaluation(robustness.toWord().lastSymbol(), executedInput) : null;
    }

    /**
     * Executes the words that {@link #processQueryWithCost} would execute, in parallel, and caches the results. The
     * successful executions are counted by this oracle now, and the failed ones when their words are queried. This is
     * a no-op unless the SUL is executed in parallel.
     *
     * @param words the words to be queried
     */
    void prefetch(Collection<Word<String>> words) {
        owner.prefetch(words, this);
    }

    /**
     * @return the number of the SULs executed in parallel; 1 if the SUL is executed sequentially
     */
    int getParallelism() {
        return owner.isParallel() ? owner.getParallelism() : 1;
    }

    /**
     * Returns true if and only if {@link #processQueryWithCost} would execute the SUL for the word.
     */
    boolean requiresExecution(Word<String> input) {
        if (prefetched.contains(input) || !isEvaluable(input)) {
            return false;
        }
        final Evaluation evaluation = lookup(input, new WordBuilder<>(input.size()));
        return evaluation == null || Double.isInfinite(evaluation.robustness());
    }

    /**
     * Counts a successful execution of the SUL for this oracle by {@link NumericMembershipOracle#prefetch}.
     */
    void countEvaluation() {
        evaluateCount++;
    }

    /**
     * Marks a word executed by {@link NumericMembershipOracle#prefetch}.
     */
    void markPrefetched(Word<String> input) {
        prefetched.add(input);
    }

    /**
     * Inserts the robustness values of the prefixes of an executed word. This is called by the owner.
     */
    void insert(Word<String> abstractInput, Word<Double> robustness) {
        robustnessCache.insert(abstractInput, robustness);
    }
}
