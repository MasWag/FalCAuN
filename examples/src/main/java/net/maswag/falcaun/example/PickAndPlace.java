package net.maswag.falcaun.example;

import de.learnlib.sul.SUL;
import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.Alphabets;
import net.automatalib.automaton.fsa.impl.CompactDFA;
import net.automatalib.util.automaton.builder.AutomatonBuilders;
import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import net.maswag.falcaun.NumericSUL;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.oracle.DFAAdmissibleLanguage;
import net.maswag.falcaun.oracle.GASelectionKind;
import net.maswag.falcaun.signal.IOSignalPiece;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import net.maswag.falcaun.temporal.AdaptiveSTLList;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.TemporalLogic;
import net.maswag.falcaun.verification.NumericSULVerifier;
import net.maswag.falcaun.verification.VerificationResult;

import java.util.List;
import java.util.Map;
import java.util.Random;

/**
 * A synthetic example of a system with state-dependent inputs.
 * <p>
 * A robot moves objects from a table to a bin by the following instructions.
 * <ul>
 *     <li>{@code m}: moves between the table and the bin. This is always available.</li>
 *     <li>{@code g}: grasps an object. This is available only at the table without holding an object.</li>
 *     <li>{@code p}: places the object. This is available only at the bin with holding an object.</li>
 * </ul>
 * The output is the number of the objects in the bin. The available instructions are given by a DFA. All the instruction
 * sequences tested by the equivalence oracles consist only of the available instructions.
 */
public class PickAndPlace {
    private static final Map<Character, Double> INSTRUCTIONS = Map.of('g', 0.0, 'm', 1.0, 'p', 2.0);
    /**
     * The length of the shortest violation is 7: g m p m g m p
     */
    private static final int LENGTH = 9;

    /**
     * The simulator of the robot. It rejects the instructions that are not available.
     */
    static class Robot implements NumericSUL {
        private boolean atTable;
        private boolean holding;
        private double placed;
        private int executionCount = 0;

        @Override
        public void pre() {
            atTable = true;
            holding = false;
            placed = 0;
            executionCount++;
        }

        @Override
        public IOSignalPiece<List<Double>> step(List<Double> input) {
            final double instruction = input.get(0);
            if (instruction == INSTRUCTIONS.get('m')) {
                atTable = !atTable;
            } else if (instruction == INSTRUCTIONS.get('g') && atTable && !holding) {
                holding = true;
            } else if (instruction == INSTRUCTIONS.get('p') && !atTable && holding) {
                holding = false;
                placed++;
            } else {
                throw new IllegalStateException("The instruction " + instruction + " is not available");
            }
            return new IOSignalPiece<>(input, List.of(placed));
        }

        @Override
        public int getExecutionCount() {
            return executionCount;
        }

        @Override
        public double getSimulationTimeSecond() {
            return 0;
        }

        @Override
        public void clear() {
            executionCount = 0;
        }

        @Override
        public boolean canFork() {
            return false;
        }

        @Override
        public SUL<List<Double>, IOSignalPiece<List<Double>>> fork() {
            throw new UnsupportedOperationException("The robot does not support forking");
        }

        @Override
        public void close() {
            // There is no resource to release
        }
    }

    /**
     * Returns the DFA of the available instructions. The transitions not defined here are not available.
     */
    static CompactDFA<String> availableInstructions() {
        final Alphabet<String> alphabet = Alphabets.fromArray("g", "m", "p");
        return AutomatonBuilders.newDFA(alphabet)
                .withInitial("table")
                .from("table").on("m").to("bin").on("g").to("table, holding")
                .from("bin").on("m").to("table")
                .from("table, holding").on("m").to("bin, holding")
                .from("bin, holding").on("m").to("table, holding").on("p").to("bin")
                .withAccepting("table", "bin", "table, holding", "bin, holding")
                .create();
    }

    /**
     * Searches for a sequence of the available instructions placing two objects.
     */
    static VerificationResult<List<Double>> verify() throws Exception {
        final InputMapper inputMapper = new ScalarInputMapper(INSTRUCTIONS);
        final List<Map<Character, Double>> outputMapper = List.of(Map.of('0', 0.5, '1', 1.5));
        final List<Character> largest = List.of('2');
        final NumericSULMapper mapper = new NumericSULMapper(inputMapper, largest, outputMapper, new SimpleSignalMapper());
        // The bin has at most one object
        final TemporalLogic.STLCost property =
                new STLFactory().parse("[] (output(0) <= 1.5)", inputMapper, outputMapper, largest);

        try (NumericSULVerifier verifier = new NumericSULVerifier(new Robot(), 1.0,
                new AdaptiveSTLList<>(List.of(property), LENGTH), mapper, new DFAAdmissibleLanguage<>(availableInstructions()))) {
            verifier.addHillClimbingEQOracleAll(LENGTH, new Random(0), 500, 10, 10, false);
            verifier.addGAEQOracleAll(LENGTH, 2000, GASelectionKind.Tournament, 50, 0.9, 1.0 / LENGTH);
            return verifier.run();
        }
    }

    public static void main(String[] args) throws Exception {
        final VerificationResult<List<Double>> result = verify();
        result.confirmedCounterexamples().forEach(cex ->
                System.out.println(cex.property() + " is falsified by " + cex.abstractInput() + " with the outputs " + cex.sutOutput()));
        result.unresolved().forEach(property -> System.out.println(property + " is not falsified"));
        System.out.println(result.statistics());
    }
}
