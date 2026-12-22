package net.maswag.falcaun.verification;

import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.Alphabets;
import net.automatalib.automaton.transducer.impl.CompactMealy;
import net.automatalib.word.Word;
import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import net.maswag.falcaun.PartialMealySUL;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.oracle.GAKind;
import net.maswag.falcaun.oracle.GASelectionKind;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.StaticSTLList;
import net.maswag.falcaun.temporal.TemporalLogic;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.EnumSource;

import java.nio.charset.StandardCharsets;
import java.security.MessageDigest;
import java.util.Collections;
import java.util.HexFormat;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.Set;
import java.util.stream.Collectors;

import static org.junit.jupiter.api.Assertions.assertEquals;

/**
 * Without a restricted admissible language, the equivalence oracles execute the same words in the same order and draw
 * the same random numbers as before the support of the restricted languages. The expected values were recorded with the
 * implementation before it.
 */
class UnrestrictedGenerationRegressionTest {
    private static final int LENGTH = 6;
    private static final int TESTS = 300;
    private static final Alphabet<String> ALPHABET = Alphabets.fromArray("a", "b", "c");
    private static final InputMapper INPUT_MAPPER = new ScalarInputMapper(0.0, 1.0, 2.0);
    private static final List<Map<Character, Double>> OUTPUT_MAPPER =
            Collections.singletonList(Map.of('a', 1.5, 'b', 3.5));
    private static final List<Character> LARGEST = Collections.singletonList('c');
    /**
     * A tautology with various robustness values, so each equivalence oracle uses all its tests
     */
    private static final TemporalLogic.STLCost PROPERTY =
            new STLFactory().parse("[] ((output(0) <= 3.5) || (output(0) > 1.5))", INPUT_MAPPER, OUTPUT_MAPPER, LARGEST);

    @FunctionalInterface
    private interface OracleAdder {
        void add(NumericSULVerifier verifier, Random random);
    }

    enum Configuration {
        HILL_CLIMBING((v, r) -> v.addHillClimbingEQOracleAll(LENGTH, r, TESTS, 5, 4, false),
                270, "5ae6d1d0b2995911", 4940281055599712818L),
        HILL_CLIMBING_RESET((v, r) -> v.addHillClimbingEQOracleAll(LENGTH, r, TESTS, 5, 4, true),
                271, "db487c887e5b3e2b", -892938082155681569L),
        SIMULATED_ANNEALING((v, r) -> v.addSAEQOracleAll(LENGTH, r, TESTS, 5, 4, false, 0.5),
                270, "b74dfdbb6c2cd7a7", -8694572466013369623L),
        MUTATE_SELECT((v, r) -> v.addMutateSelectEQOracle(PROPERTY, LENGTH, r, TESTS, 5, 4, 2, false),
                256, "030023b7cb55d064", 7612442113448933546L),
        STEADY_STATE_GA((v, r) -> v.addGAEQOracleAll(LENGTH, TESTS, GASelectionKind.Tournament, 10, 0.5, 0.2),
                241, "8030139ddc3c45ad", -5025562857975149833L),
        GENERATIONAL_GA((v, r) -> v.addGAEQOracleAll(LENGTH, TESTS, GASelectionKind.Tournament, 10, 0.5, 0.2, GAKind.GENERATIONAL),
                229, "e9f9ccf875a43b8a", -5025562857975149833L),
        RANDOM_WORDS((v, r) -> v.addRandomWordEQOracle(1, LENGTH, TESTS, r, 8),
                167, "6207f5c56f3b6f4a", 7371021257519052361L),
        RANDOM_WALK((v, r) -> v.addRandomWalkEQOracle(0.2, TESTS, r),
                100, "9c7bb89aaa704c1f", -4798130981568869728L),
        COMPLETE_EXPLORATION((v, r) -> v.addCompleteExplorationEQOracle(2, 4, 8),
                133, "ec32957f30423f3a", -5025562857975149833L),
        CORNER_CASE((v, r) -> v.addCornerCaseEQOracle(LENGTH, 1),
                773, "ddcf187b5200b14d", -5025562857975149833L);

        private final OracleAdder adder;
        private final int executions;
        private final String digest;
        private final long nextRandom;

        Configuration(OracleAdder adder, int executions, String digest, long nextRandom) {
            this.adder = adder;
            this.executions = executions;
            this.digest = digest;
            this.nextRandom = nextRandom;
        }
    }

    /**
     * Constructs a complete Mealy machine whose output is the sum of the inputs modulo 7.
     */
    private static CompactMealy<String, Double> counter() {
        CompactMealy<String, Double> mealy = new CompactMealy<>(ALPHABET);
        for (int i = 0; i < 7; i++) {
            mealy.addState();
        }
        mealy.setInitialState(0);
        for (int i = 0; i < 7; i++) {
            for (int input = 0; input < ALPHABET.size(); input++) {
                int next = (i + input) % 7;
                mealy.addTransition(i, ALPHABET.getSymbol(input), next, (double) next);
            }
        }
        return mealy;
    }

    @ParameterizedTest
    @EnumSource(Configuration.class)
    void sameWordsAndRandomNumbers(Configuration configuration) throws Exception {
        PartialMealySUL sul = new PartialMealySUL(counter(), Map.of(), Set.of());
        Random random = new Random(42);
        NumericSULMapper mapper = new NumericSULMapper(INPUT_MAPPER, LARGEST, OUTPUT_MAPPER, new SimpleSignalMapper());
        try (NumericSULVerifier verifier = new NumericSULVerifier(sul, 1.0, new StaticSTLList<>(List.of(PROPERTY)), mapper)) {
            configuration.adder.add(verifier, random);
            VerificationResult<List<Double>> result = verifier.run();
            assertEquals(VerificationResult.TerminationReason.EQUIVALENCE_TESTING_EXHAUSTED, result.reason());
        }
        String words = sul.getExecuted().stream().map(Word::toString).collect(Collectors.joining("\n"));
        String digest = HexFormat.of().formatHex(MessageDigest.getInstance("SHA-256")
                .digest(words.getBytes(StandardCharsets.UTF_8))).substring(0, 16);
        assertEquals(configuration + " " + configuration.executions + " " + configuration.digest + " " + configuration.nextRandom,
                configuration + " " + sul.getExecutionCount() + " " + digest + " " + random.nextLong());
    }
}
