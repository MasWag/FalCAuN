package net.maswag.falcaun.verification;

import de.learnlib.oracle.PropertyOracle.MealyPropertyOracle;
import net.maswag.falcaun.oracle.EvaluationCountable;
import net.maswag.falcaun.oracle.GAEQOracle;
import net.maswag.falcaun.oracle.GAKind;
import net.maswag.falcaun.oracle.GASelectionKind;
import net.maswag.falcaun.oracle.HillClimbingEQOracle;
import net.maswag.falcaun.oracle.LoggingRobustnessOracle;
import net.maswag.falcaun.oracle.LoggingRobustnessOracle.Consumed;
import net.maswag.falcaun.oracle.MutateSelectEQOracle;
import net.maswag.falcaun.oracle.RobustnessOracle;
import net.maswag.falcaun.oracle.SAEQOracle;
import net.maswag.falcaun.signal.IOSignal;

import java.util.List;
import java.util.Random;
import java.util.function.Function;

/**
 * The equivalence oracles guided by the robustness, with fixed seeds, for tests.
 */
enum RobustnessSearch {
    HILL_CLIMBING {
        @Override
        EvaluationCountable.MealyEquivalenceOracle<String, String> create(RobustnessOracle oracle, MealyPropertyOracle<String, String, String> ltl) {
            return new HillClimbingEQOracle(oracle, LENGTH, new Random(1), MAX_TESTS, 4, 2, false, ltl);
        }
    },
    MUTATE_SELECT {
        @Override
        EvaluationCountable.MealyEquivalenceOracle<String, String> create(RobustnessOracle oracle, MealyPropertyOracle<String, String, String> ltl) {
            return new MutateSelectEQOracle(oracle, LENGTH, new Random(2), MAX_TESTS, 4, 2, false, 2);
        }
    },
    SIMULATED_ANNEALING {
        @Override
        EvaluationCountable.MealyEquivalenceOracle<String, String> create(RobustnessOracle oracle, MealyPropertyOracle<String, String, String> ltl) {
            return new SAEQOracle(oracle, LENGTH, new Random(3), MAX_TESTS, 4, 2, false, 0.9, ltl);
        }
    },
    STEADY_STATE_GA {
        @Override
        EvaluationCountable.MealyEquivalenceOracle<String, String> create(RobustnessOracle oracle, MealyPropertyOracle<String, String, String> ltl) {
            return new GAEQOracle(oracle, LENGTH, MAX_TESTS, GASelectionKind.Tournament, 8, 0.9, 0.25, ltl, GAKind.STEADY_STATE);
        }
    },
    GENERATIONAL_GA {
        @Override
        EvaluationCountable.MealyEquivalenceOracle<String, String> create(RobustnessOracle oracle, MealyPropertyOracle<String, String, String> ltl) {
            return new GAEQOracle(oracle, LENGTH, MAX_TESTS, GASelectionKind.Tournament, 8, 0.9, 0.25, ltl, GAKind.GENERATIONAL);
        }
    };

    static final int LENGTH = 4;
    private static final int MAX_TESTS = 60;

    abstract EvaluationCountable.MealyEquivalenceOracle<String, String> create(RobustnessOracle oracle, MealyPropertyOracle<String, String, String> ltl);

    /**
     * Adds this search to a verifier.
     *
     * @param ltl the property oracle stopping the search
     * @param log the scores consumed by the search are appended to this
     */
    void addTo(NumericSULVerifier verifier, Function<IOSignal<List<Double>>, Double> cost,
               MealyPropertyOracle<String, String, String> ltl, List<Consumed> log) {
        verifier.addRobustnessEqOracle(cost, oracle -> create(new LoggingRobustnessOracle(oracle, log), ltl));
    }
}
