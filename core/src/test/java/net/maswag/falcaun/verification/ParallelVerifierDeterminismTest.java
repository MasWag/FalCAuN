package net.maswag.falcaun.verification;

import net.maswag.falcaun.CountingNumericSUL;
import net.maswag.falcaun.ForkableCountingSUL;
import net.maswag.falcaun.NumericSUL;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.oracle.GAKind;
import net.maswag.falcaun.oracle.GASelectionKind;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.StaticSTLList;
import net.maswag.falcaun.temporal.TemporalLogic;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.function.Consumer;

import static org.junit.jupiter.api.Assertions.*;

/**
 * The verification with the parallel execution of the SUL gives the same result as the sequential one for a
 * deterministic SUL.
 */
class ParallelVerifierDeterminismTest {
    private static final int LENGTH = 4;
    private static final List<Map<Character, Double>> INPUT_MAPPER =
            Collections.singletonList(Map.of('a', 0.0, 'b', 1.0, 'c', 2.0));
    private static final List<Map<Character, Double>> OUTPUT_MAPPER =
            Collections.singletonList(Map.of('a', 1.5, 'b', 3.5));
    private static final List<Character> LARGEST = Collections.singletonList('c');

    enum Configuration {
        CORNER_CASE(verifier -> verifier.addCornerCaseEQOracle(LENGTH, LENGTH / 2)),
        HILL_CLIMBING(verifier -> verifier.addHillClimbingEQOracleAll(LENGTH, new Random(1), 200, 4, 2, false)),
        SIMULATED_ANNEALING(verifier -> verifier.addSAEQOracleAll(LENGTH, new Random(2), 200, 4, 2, false, 0.9)),
        STEADY_STATE_GA(verifier -> verifier.addGAEQOracleAll(LENGTH, 200, GASelectionKind.Tournament, 8, 0.9, 0.25,
                GAKind.STEADY_STATE)),
        GENERATIONAL_GA(verifier -> verifier.addGAEQOracleAll(LENGTH, 200, GASelectionKind.Tournament, 8, 0.9, 0.25,
                GAKind.GENERATIONAL));

        private final Consumer<NumericSULVerifier> addOracles;

        Configuration(Consumer<NumericSULVerifier> addOracles) {
            this.addOracles = addOracles;
        }
    }

    /**
     * The outcome of a verification that must not depend on the parallelism.
     */
    private record Outcome(VerificationResult.TerminationReason reason, int rounds, int states, List<String> falsified,
                           List<String> counterexamples) {
    }

    private static Outcome verify(Configuration configuration, int parallelism, NumericSUL sul) throws Exception {
        NumericSULMapper mapper = new NumericSULMapper(INPUT_MAPPER, LARGEST, OUTPUT_MAPPER, new SimpleSignalMapper());
        STLFactory factory = new STLFactory();
        List<TemporalLogic.STLCost> properties = List.of(
                // Violated when the running sum modulo 5 is 4, e.g., by "c c"
                factory.parse("[] (output(0) <= 3.5)", INPUT_MAPPER, OUTPUT_MAPPER, LARGEST),
                // Never violated
                factory.parse("[] (output(0) <= 100.0)", INPUT_MAPPER, OUTPUT_MAPPER, LARGEST));
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, new StaticSTLList<>(properties), mapper)) {
            verifier.setParallelism(parallelism);
            configuration.addOracles.accept(verifier);
            VerificationResult<List<Double>> result = verifier.run();
            return new Outcome(result.reason(), result.statistics().learningRounds(),
                    result.statistics().hypothesisStates(),
                    result.falsified().stream().map(Object::toString).toList(),
                    result.counterexamples().stream()
                            .map(cex -> cex.property() + " " + cex.abstractInput() + " " + cex.confirmed()).toList());
        }
    }

    @ParameterizedTest
    @EnumSource(Configuration.class)
    void parallelVerificationEqualsSequentialVerification(Configuration configuration) throws Exception {
        ForkableCountingSUL sequentialSUL = new ForkableCountingSUL(5.0, 0, null);
        ForkableCountingSUL parallelSUL = new ForkableCountingSUL(5.0, 0, null);
        Outcome sequential = verify(configuration, 1, sequentialSUL);
        Outcome parallel = verify(configuration, 4, parallelSUL);
        assertEquals(sequential, parallel);
        assertFalse(sequential.falsified().isEmpty(), sequential.toString());
        // The sequential verification does not fork the SUL
        assertEquals(0, sequentialSUL.getShared().getForkCount().get());
        assertTrue(parallelSUL.getShared().getForkCount().get() > 0);
        // The forks are closed by the verifier
        assertEquals(parallelSUL.getShared().getForkCount().get(), parallelSUL.getShared().getClosingThreads().size());
    }

    @ParameterizedTest
    @EnumSource(Configuration.class)
    void nonForkableSULIsVerifiedSequentially(Configuration configuration) throws Exception {
        CountingNumericSUL sequentialSUL = new CountingNumericSUL();
        CountingNumericSUL parallelSUL = new CountingNumericSUL();
        Outcome sequential = verify(configuration, 1, sequentialSUL);
        Outcome parallel = verify(configuration, 4, parallelSUL);
        assertEquals(sequential, parallel);
        // The SUL is executed exactly as in the sequential verification, without speculative executions
        assertEquals(sequentialSUL.getEvents(), parallelSUL.getEvents());
        assertEquals(sequentialSUL.getExecutedInputs(), parallelSUL.getExecutedInputs());
    }
}
