package net.maswag.falcaun.oracle;

import net.automatalib.word.Word;

import java.util.Objects;
import java.util.Optional;
import java.util.OptionalDouble;

/**
 * The lowest score observed for a cost function, and the input word giving it.
 * <p>
 * A score is <em>observed</em> when an equivalence oracle guided by the robustness receives it, regardless of whether
 * the SUL is executed for it or it is answered from a cache. Each received score is counted, so a word scored twice is
 * counted twice. The following are not observed: the words executed speculatively in parallel but never requested, the
 * robustness of the prefixes computed together with the requested word, the membership queries, the failed requests,
 * and NaN.
 * <p>
 * This is the minimum only among the observed scores. It is neither a global optimum nor a confirmed counterexample,
 * even if it is negative. For the confirmed counterexamples, see
 * {@link net.maswag.falcaun.verification.VerificationResult}.
 *
 * @param scoreCount     the number of the observed scores
 * @param status         the kind of the lowest score
 * @param robustness     the lowest score; empty if and only if no score is observed. This can be infinite.
 * @param executedInput  the executed abstract input word giving the lowest score, which is not the empty word; empty if
 *                       and only if no score is observed. If the same score is observed for several words, this is the first one.
 * @param requestedInput the requested abstract input word if it is different from {@code executedInput}, i.e., if the
 *                       system terminated before executing all of it. {@code executedInput} is its proper prefix.
 */
public record BestObservation(int scoreCount, Status status, OptionalDouble robustness,
                              Optional<Word<String>> executedInput, Optional<Word<String>> requestedInput) {
    static final BestObservation NONE =
            new BestObservation(0, Status.NO_VALID_SCORE, OptionalDouble.empty(), Optional.empty(), Optional.empty());

    /**
     * The kind of the lowest score.
     */
    public enum Status {
        /**
         * No score is observed. The cost function may have returned only NaN.
         */
        NO_VALID_SCORE,
        /**
         * The lowest score is finite.
         */
        FINITE,
        /**
         * All the observed scores are positive infinity, e.g., because the executions are too short for the formula.
         */
        POSITIVE_INFINITY,
        /**
         * The lowest score is negative infinity.
         */
        NEGATIVE_INFINITY;

        private static Status of(double robustness) {
            if (Double.isNaN(robustness)) {
                throw new IllegalArgumentException("NaN is not a valid score");
            }
            if (Double.isInfinite(robustness)) {
                return robustness > 0 ? POSITIVE_INFINITY : NEGATIVE_INFINITY;
            }
            return FINITE;
        }
    }

    public BestObservation {
        Objects.requireNonNull(executedInput);
        Objects.requireNonNull(requestedInput);
        final boolean observed = robustness.isPresent();
        if (status != (observed ? Status.of(robustness.getAsDouble()) : Status.NO_VALID_SCORE)
                || scoreCount < 0 || observed != (scoreCount > 0) || observed != executedInput.isPresent()
                || executedInput.filter(Word::isEmpty).isPresent()
                || (requestedInput.isPresent() && !isProperPrefix(executedInput, requestedInput.get()))) {
            throw new IllegalArgumentException("Inconsistent observation: " + scoreCount + " " + status + " "
                    + robustness + " " + executedInput + " " + requestedInput);
        }
    }

    private static boolean isProperPrefix(Optional<Word<String>> prefix, Word<String> word) {
        return prefix.filter(p -> p.length() < word.length() && p.isPrefixOf(word)).isPresent();
    }

    /**
     * Returns the observation after one more score.
     *
     * @param score     the score, which is not NaN
     * @param executed  the executed input word
     * @param requested the requested input word
     */
    BestObservation observe(double score, Word<String> executed, Word<String> requested) {
        // The first one is kept for the same score
        if (robustness.isPresent() && !(score < robustness.getAsDouble())) {
            return new BestObservation(scoreCount + 1, status, robustness, executedInput, requestedInput);
        }
        return new BestObservation(scoreCount + 1, Status.of(score), OptionalDouble.of(score), Optional.of(executed),
                executed.equals(requested) ? Optional.empty() : Optional.of(requested));
    }
}
