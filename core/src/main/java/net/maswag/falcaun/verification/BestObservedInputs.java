package net.maswag.falcaun.verification;

import net.maswag.falcaun.oracle.BestObservation;

import java.util.List;
import java.util.Objects;
import java.util.Optional;

/**
 * An immutable snapshot of the lowest scores observed by the equivalence oracles guided by the robustness.
 * <p>
 * The scores are attributed only to their own cost function. A cost function belongs to an original property if and only
 * if it is equal to the formula of the property (see {@link net.maswag.falcaun.temporal.AbstractTemporalLogic#equals}).
 * In particular, the scores of the strengthened formulas ({@link net.maswag.falcaun.temporal.AdaptiveSTLList}) are not
 * the scores of the original property. The scores of all the equivalence oracles with the same cost function are
 * combined.
 *
 * @param targets    the observations for the original properties, in their order. A property without any score is also
 *                   in this list.
 * @param otherCosts the observations for the other cost functions given to the equivalence oracles, e.g., the
 *                   strengthened formulas and the custom cost functions, in the order of their first registration
 * @see NumericSULVerifier#getBestObservedInputs()
 */
public record BestObservedInputs(List<Entry> targets, List<Entry> otherCosts) {
    public BestObservedInputs {
        targets = List.copyOf(targets);
        otherCosts = List.copyOf(otherCosts);
    }

    /**
     * The observation for an original property or another cost function.
     *
     * @param id          the identifier, which is unique and not changed during the lifetime of the verifier:
     *                    {@code property-i} for the i-th original property and {@code cost-i} for the i-th other cost
     *                    function, starting from 0. Structurally equal properties are one property.
     * @param formulaText the string representation of the formula; empty for a property given only as an LTL formula and
     *                    for a cost function that is not a formula. This is only for display because different formulas
     *                    can have the same string representation. Use {@code id} to distinguish the entries.
     * @param observation the lowest score and its input word
     */
    public record Entry(String id, Optional<String> formulaText, BestObservation observation) {
        public Entry {
            Objects.requireNonNull(id);
            Objects.requireNonNull(formulaText);
            Objects.requireNonNull(observation);
        }
    }
}
