package net.maswag.falcaun.verification;

import net.maswag.falcaun.oracle.BestObservationRecorder;
import net.maswag.falcaun.signal.IOSignal;
import net.maswag.falcaun.temporal.AdaptiveSTLUpdater;
import net.maswag.falcaun.temporal.TemporalLogic;

import java.util.ArrayList;
import java.util.List;
import java.util.Optional;
import java.util.function.Function;
import java.util.stream.Stream;

/**
 * Assigns the recorders of the observed scores to the original properties and the other cost functions.
 * <p>
 * The original properties are fixed when this is constructed, so the formulas added to the property list later are never
 * confused with them.
 */
final class ObservationRegistry {
    private final List<Objective> targets = new ArrayList<>();
    private final List<Objective> otherCosts = new ArrayList<>();

    /**
     * @param costFunc the cost function; empty for a property given only as an LTL formula
     */
    private record Objective(String id, Optional<Function<IOSignal<List<Double>>, Double>> costFunc,
                             BestObservationRecorder recorder) {
        private Objective(String id, Optional<Function<IOSignal<List<Double>>, Double>> costFunc) {
            this(id, costFunc, new BestObservationRecorder());
        }

        @SuppressWarnings("unchecked")
        private BestObservedInputs.Entry snapshot() {
            // A formula that is a function of IOSignal<List<Double>> is a TemporalLogic<List<Double>>
            return new BestObservedInputs.Entry(id,
                    costFunc.filter(TemporalLogic.class::isInstance).map(f -> (TemporalLogic<List<Double>>) f),
                    recorder.getBest());
        }
    }

    ObservationRegistry(AdaptiveSTLUpdater<List<Double>> properties) {
        properties.getInitialSTLProperties().stream().distinct()
                .forEach(property -> addObjective(targets, "property-", Optional.of(property)));
        // The properties given only as LTL formulas, e.g., by StopDisprovedEQOracle.StaticLTLList
        for (int i = properties.getSTLProperties().size(); i < properties.size(); i++) {
            addObjective(targets, "property-", Optional.empty());
        }
    }

    private static Objective addObjective(List<Objective> objectives, String prefix,
                                          Optional<Function<IOSignal<List<Double>>, Double>> costFunc) {
        Objective objective = new Objective(prefix + objectives.size(), costFunc);
        objectives.add(objective);
        return objective;
    }

    /**
     * Returns the recorder for a cost function. The equal cost functions share a recorder.
     */
    BestObservationRecorder recorderFor(Function<IOSignal<List<Double>>, Double> costFunc) {
        return Stream.concat(targets.stream(), otherCosts.stream())
                .filter(objective -> objective.costFunc().isPresent() && objective.costFunc().get().equals(costFunc))
                .findFirst()
                .orElseGet(() -> addObjective(otherCosts, "cost-", Optional.of(costFunc)))
                .recorder();
    }

    /**
     * Forgets all the observed scores. The identifiers are kept.
     */
    void reset() {
        Stream.concat(targets.stream(), otherCosts.stream()).forEach(objective -> objective.recorder().reset());
    }

    BestObservedInputs snapshot() {
        return new BestObservedInputs(targets.stream().map(Objective::snapshot).toList(),
                otherCosts.stream().map(Objective::snapshot).toList());
    }
}
