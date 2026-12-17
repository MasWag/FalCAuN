package net.maswag.falcaun.oracle;

import lombok.extern.slf4j.Slf4j;
import net.automatalib.word.Word;

/**
 * Records the lowest score consumed through the {@link RobustnessOracle}s sharing this recorder.
 * <p>
 * The scores are recorded by the thread running the equivalence oracles, in the order in which they are consumed. The
 * latest observation can be read by another thread.
 *
 * @see NumericMembershipOracle#registerCostFunction(java.util.function.Function, BestObservationRecorder)
 */
@Slf4j
public final class BestObservationRecorder {
    private volatile BestObservation best = BestObservation.NONE;

    /**
     * @return the lowest score since the last {@link #reset()}. The returned value is not changed by later scores.
     */
    public BestObservation getBest() {
        return best;
    }

    /**
     * Forgets all the recorded scores.
     */
    public void reset() {
        best = BestObservation.NONE;
    }

    /**
     * Records a score returned to an equivalence oracle. NaN and the scores of no executed inputs are ignored.
     *
     * @param robustness the score
     * @param executed   the executed input word
     * @param requested  the requested input word
     */
    void record(double robustness, Word<String> executed, Word<String> requested) {
        if (Double.isNaN(robustness) || executed.isEmpty()) {
            log.debug("An invalid score {} of {} is ignored", robustness, executed);
            return;
        }
        best = best.observe(robustness, executed, requested);
    }
}
