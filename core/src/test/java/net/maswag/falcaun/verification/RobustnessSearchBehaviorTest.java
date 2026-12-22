package net.maswag.falcaun.verification;

import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import net.maswag.falcaun.ForkableCountingSUL;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.oracle.LoggingRobustnessOracle.Consumed;
import net.maswag.falcaun.signal.IOSignal;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import net.maswag.falcaun.temporal.AdaptiveSTLList;
import net.maswag.falcaun.temporal.AdaptiveSTLUpdater;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.StaticSTLList;
import net.maswag.falcaun.temporal.TemporalGlobally;
import net.maswag.falcaun.temporal.TemporalLogic;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.stream.Stream;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Pins the behavior of the searches guided by the robustness under fixed seeds: the executions of the SUL, the calls of
 * the cost functions, the consumed scores, and the counterexamples. Reporting the observations must not change them.
 */
class RobustnessSearchBehaviorTest {
    private static final InputMapper INPUT_MAPPER = new ScalarInputMapper(0.0, 1.0, 2.0);
    private static final List<Map<Character, Double>> OUTPUT_MAPPER =
            Collections.singletonList(Map.of('a', 1.5, 'b', 3.5, 'c', 100.0));
    private static final List<Character> LARGEST = Collections.singletonList('d');
    private static final NumericSULMapper MAPPER =
            new NumericSULMapper(INPUT_MAPPER, LARGEST, OUTPUT_MAPPER, new SimpleSignalMapper());

    private static TemporalLogic.STLCost parse(String formula) {
        return new STLFactory().parse(formula, INPUT_MAPPER, OUTPUT_MAPPER, LARGEST);
    }

    /**
     * The formula "[] (output(0) &lt;= bound)" counting its evaluations. It is equal to the parsed one.
     */
    private static final class CountingBelow extends TemporalGlobally.STLGlobally {
        private int calls = 0;

        CountingBelow(double bound) {
            super(parse("output(0) <= " + bound));
        }

        @Override
        public Double apply(IOSignal<List<Double>> signal) {
            calls++;
            return super.apply(signal);
        }
    }

    private static String counterexamples(VerificationResult<List<Double>> result) {
        return String.join(";", result.counterexamples().stream()
                .map(cex -> String.join("", cex.abstractInput()) + ":" + cex.confirmed()).toList());
    }

    /**
     * The expected values are: the number of the consumed scores; the hash code of the log of the consumed scores, which
     * determines the decisions of the search; the number of the SUL executions; the number of the evaluations counted by
     * the verifier; the numbers of the calls of the cost functions; and the counterexamples.
     */
    private static Stream<Arguments> searches() {
        return Stream.of(
                Arguments.of(RobustnessSearch.HILL_CLIMBING, 1, "87,-1600270901,71,39,4/156,cc:true"),
                Arguments.of(RobustnessSearch.HILL_CLIMBING, 4, "87,-1600270901,65,39,16/156,cc:true"),
                Arguments.of(RobustnessSearch.MUTATE_SELECT, 1, "68,992669658,74,41,4/164,cc:true"),
                Arguments.of(RobustnessSearch.MUTATE_SELECT, 4, "68,992669658,74,41,12/164,cc:true"),
                Arguments.of(RobustnessSearch.SIMULATED_ANNEALING, 1, "164,-407674794,67,4,4/148,cc:true"),
                Arguments.of(RobustnessSearch.SIMULATED_ANNEALING, 4, "164,-407674794,64,4,16/148,cc:true"),
                Arguments.of(RobustnessSearch.STEADY_STATE_GA, 1, "76,1041785676,56,31,32/124,cc:true"),
                Arguments.of(RobustnessSearch.STEADY_STATE_GA, 4, "76,1041785676,56,31,32/124,cc:true"),
                Arguments.of(RobustnessSearch.GENERATIONAL_GA, 1, "80,-275341638,52,27,32/108,cc:true"),
                Arguments.of(RobustnessSearch.GENERATIONAL_GA, 4, "80,-275341638,52,27,32/108,cc:true")
        );
    }

    @ParameterizedTest
    @MethodSource("searches")
    void searchesAreUnchanged(RobustnessSearch search, int parallelism, String expected) throws Exception {
        ForkableCountingSUL sul = new ForkableCountingSUL(5.0, 0, null);
        // Violated when the running sum modulo 5 is 4, e.g., by "c c"
        CountingBelow violated = new CountingBelow(3.5);
        // Never violated
        CountingBelow satisfied = new CountingBelow(100.0);
        List<Consumed> log = new ArrayList<>();
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, new StaticSTLList<>(List.of(violated, satisfied)), MAPPER)) {
            verifier.setParallelism(parallelism);
            search.addTo(verifier, violated, verifier.getProperties().list().get(0), log);
            search.addTo(verifier, satisfied, verifier.getProperties().list().get(1), log);
            VerificationResult<List<Double>> result = verifier.run();
            assertEquals(expected, String.join(",", String.valueOf(log.size()), String.valueOf(log.toString().hashCode()),
                    String.valueOf(verifier.getSutExecutionCount()), String.valueOf(verifier.getEqEvaluationCount()),
                    violated.calls + "/" + satisfied.calls, counterexamples(result)));
        }
    }

    /**
     * The same for the strengthened properties, which are scheduled together with the original ones. The expected values
     * are the numbers of the SUL executions and the evaluations, and the counterexamples.
     */
    private static Stream<Arguments> adaptive() {
        return Stream.of(Arguments.of(1, "73,41,cc:true"), Arguments.of(4, "69,41,cc:true"));
    }

    @ParameterizedTest
    @MethodSource("adaptive")
    void adaptiveSearchIsUnchanged(int parallelism, String expected) throws Exception {
        ForkableCountingSUL sul = new ForkableCountingSUL(5.0, 0, null);
        AdaptiveSTLUpdater<List<Double>> properties = new AdaptiveSTLList<>(
                List.of(parse("<> (output(0) > 3.5)"), parse("[] (output(0) <= 3.5)")), RobustnessSearch.LENGTH);
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, properties, MAPPER)) {
            verifier.setParallelism(parallelism);
            verifier.addHillClimbingEQOracleAll(RobustnessSearch.LENGTH, new Random(4), 60, 4, 2, false);
            VerificationResult<List<Double>> result = verifier.run();
            assertEquals(expected, verifier.getSutExecutionCount() + "," + verifier.getEqEvaluationCount() + "," + counterexamples(result));
        }
    }
}
