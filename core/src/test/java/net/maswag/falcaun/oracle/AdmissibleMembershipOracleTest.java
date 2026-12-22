package net.maswag.falcaun.oracle;

import de.learnlib.exception.SULException;
import de.learnlib.query.DefaultQuery;
import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.Alphabets;
import net.automatalib.automaton.fsa.impl.CompactDFA;
import net.automatalib.incremental.ConflictException;
import net.automatalib.word.Word;
import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import net.maswag.falcaun.CountingContinuousNumericSUL;
import net.maswag.falcaun.NumericSUL;
import net.maswag.falcaun.PartialMealySUL;
import net.maswag.falcaun.PrefixExecution;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.signal.IOContinuousSignal;
import net.maswag.falcaun.signal.IODiscreteSignal;
import net.maswag.falcaun.signal.IOSignal;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.TemporalLogic;
import org.junit.jupiter.api.AfterEach;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.Arguments;
import org.junit.jupiter.params.provider.MethodSource;
import org.junit.jupiter.params.provider.ValueSource;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.stream.Stream;

import static net.maswag.falcaun.abstraction.SignalDiscretizer.UNDEFINED_OUTPUT;
import static org.junit.jupiter.api.Assertions.*;

/**
 * Tests of {@link NumericMembershipOracle} and {@link RobustnessOracle} with a restricted {@link AdmissibleLanguage} and
 * with systems that terminate early.
 */
class AdmissibleMembershipOracleTest {
    private static final double EPS = 1e-9;
    private static final Alphabet<String> ALPHABET = Alphabets.fromArray("a", "b", "c");
    private static final InputMapper INPUT_MAPPER = new ScalarInputMapper(0.0, 1.0, 2.0);
    private static final List<Map<Character, Double>> OUTPUT_MAPPER =
            Collections.singletonList(Map.of('a', 1.5, 'b', 3.5));
    private static final List<Character> LARGEST = Collections.singletonList('c');
    private static final NumericSULMapper MAPPER =
            new NumericSULMapper(INPUT_MAPPER, LARGEST, OUTPUT_MAPPER, new SimpleSignalMapper());
    private static final TemporalLogic.STLCost BELOW =
            new STLFactory().parse("[] (output(0) <= 3.5)", INPUT_MAPPER, OUTPUT_MAPPER, LARGEST);
    private static final String X = UNDEFINED_OUTPUT;

    private PartialMealySUL sul = robot(Map.of());

    private static PartialMealySUL robot(Map<String, Double> terminating) {
        return new PartialMealySUL(PartialMealySUL.robot(ALPHABET), terminating, Set.of());
    }

    private static AdmissibleLanguage<String> language(PartialMealySUL sul) {
        return new DFAAdmissibleLanguage<>(PartialMealySUL.domain(sul.getMealy(), true));
    }

    private static NumericMembershipOracle oracle(PartialMealySUL sul) {
        return new NumericMembershipOracle(sul, MAPPER, language(sul));
    }

    private static String abstraction(double output) {
        return output <= 1.5 ? "a" : output <= 3.5 ? "b" : "c";
    }

    private static Word<String> word(String... symbols) {
        return Word.fromSymbols(symbols);
    }

    private static DefaultQuery<String, Word<String>> query(Word<String> word) {
        return new DefaultQuery<>(word);
    }

    @AfterEach
    void noUnavailableInputIsExecuted() {
        assertEquals(List.of(), sul.getViolations());
    }

    private static Stream<Arguments> parallelismAndTermination() {
        return Stream.of(1, 4).flatMap(k -> Stream.of(false, true).map(terminating -> Arguments.of(k, terminating)));
    }

    /**
     * Compares the answers of all the short words and all their splits with the sink completion of the reference.
     */
    @ParameterizedTest
    @MethodSource("parallelismAndTermination")
    void answersEqualTheSinkCompletion(int parallelism, boolean terminating) {
        // With terminating, the robot terminates by placing an object
        sul = robot(terminating ? Map.of("b", 2.0) : Map.of());
        List<Word<String>> words = new ArrayList<>(AdmissibleLanguageTest.words(5));
        for (boolean longestFirst : new boolean[]{false, true}) {
            if (longestFirst) {
                Collections.reverse(words);
            }
            try (NumericMembershipOracle oracle = oracle(sul)) {
                oracle.setParallelism(parallelism);
                List<DefaultQuery<String, Word<String>>> queries = new ArrayList<>();
                for (Word<String> word : words) {
                    for (int split = 0; split <= word.length(); split++) {
                        queries.add(new DefaultQuery<>(word.prefix(split), word.subWord(split)));
                    }
                }
                oracle.processQueries(queries);
                for (DefaultQuery<String, Word<String>> query : queries) {
                    Word<String> expected = sul.totalizedOutput(query.getInput(), AdmissibleMembershipOracleTest::abstraction);
                    assertEquals(expected.suffix(query.getSuffix().length()), query.getOutput(), query.toString());
                }
                // Everything is cached
                int executions = sul.getExecutionCount();
                oracle.processQueries(queries);
                assertEquals(executions, sul.getExecutionCount());
            }
        }
    }

    @Test
    void inadmissibleFirstLetterIsNotExecuted() {
        try (NumericMembershipOracle oracle = oracle(sul)) {
            assertEquals(word(X, X, X), oracle.answerQuery(word("b", "a", "b")));
            assertEquals(word(X), oracle.answerQuery(word("b", "a"), word("b")));
            assertEquals(0, sul.getExecutionCount());
        }
    }

    @Test
    void onlyTheLongestAdmissiblePrefixIsExecuted() {
        try (NumericMembershipOracle oracle = oracle(sul)) {
            // The last "b" would be admissible without the second "a"
            assertEquals(word("a", X, X), oracle.answerQuery(word("a", "a", "b")));
            assertEquals(List.of(word("a")), sul.getExecuted());
            // The other words with the same longest admissible prefix do not need an execution
            assertEquals(word("a", X, X, X), oracle.answerQuery(word("a", "c", "b", "a")));
            assertEquals(word("a"), oracle.answerQuery(word("a")));
            assertEquals(word(X), oracle.answerQuery(word("a", "a"), word("a")));
            assertEquals(1, sul.getExecutionCount());
            // No available continuation
            assertEquals(word("a", "b", "c", X), oracle.answerQuery(word("a", "b", "c", "a")));
            assertEquals(2, sul.getExecutionCount());
        }
    }

    @Test
    void batchesShareAdmissiblePrefixesInParallel() {
        try (NumericMembershipOracle oracle = oracle(sul)) {
            oracle.setParallelism(4);
            List<DefaultQuery<String, Word<String>>> queries = List.of(query(word("a", "a")), query(word("a", "c", "b")),
                    query(word("b")), query(word("a", "b", "b")), query(word("c", "a")), query(word("c", "c")));
            oracle.processQueries(queries);
            // "a" is a prefix of "ab"
            assertEquals(Set.of(word("a", "b"), word("c")), new HashSet<>(sul.getExecuted()));
            assertEquals(2, sul.getExecutionCount());
            assertEquals(word("a", X, X), queries.get(1).getOutput());
        }
    }

    @Test
    void languageWithOnlyTheEmptyWord() {
        CompactDFA<String> dfa = new CompactDFA<>(ALPHABET);
        dfa.addInitialState(true);
        try (NumericMembershipOracle oracle = new NumericMembershipOracle(sul, MAPPER, new DFAAdmissibleLanguage<>(dfa))) {
            assertEquals(word(X, X), oracle.answerQuery(word("a", "b")));
            assertEquals(Word.epsilon(), oracle.answerQuery(Word.epsilon()));
            assertEquals(0, sul.getExecutionCount());
        }
    }

    @Test
    void inputsOutsideTheAlphabetOfTheLanguageAreNotExecuted() {
        try (NumericMembershipOracle oracle = new NumericMembershipOracle(sul, MAPPER, AdmissibleLanguage.unrestricted(List.of("a")))) {
            assertEquals(word(X, X), oracle.answerQuery(word("c", "a")));
            assertEquals(0, sul.getExecutionCount());
        }
    }

    @Test
    void terminationKeepsTheLastObservation() {
        sul = robot(Map.of("b", 2.0));
        try (NumericMembershipOracle oracle = oracle(sul)) {
            assertEquals(word("a", "b", X, X), oracle.answerQuery(word("a", "b", "a", "b")));
            assertEquals(List.of(word("a", "b")), sul.getExecuted());
            // The termination is known for all the extensions, and the executed prefix is cached
            assertEquals(word("a", "b", X), oracle.answerQuery(word("a", "b", "c")));
            assertEquals(word("a", "b"), oracle.answerQuery(word("a", "b")));
            assertEquals(1, sul.getExecutionCount());
        }
    }

    @Test
    void terminationByTheLastRequestedInput() {
        sul = robot(Map.of("b", 2.0));
        try (NumericMembershipOracle oracle = oracle(sul)) {
            assertEquals(word("a", "b"), oracle.answerQuery(word("a", "b")));
            assertEquals(word("a", "b", X), oracle.answerQuery(word("a", "b", "a")));
            assertEquals(1, sul.getExecutionCount());
        }
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 4})
    void simulatorErrorsAreNotTerminations(int parallelism) {
        sul = new PartialMealySUL(PartialMealySUL.robot(ALPHABET), Map.of(), Set.of("b"));
        try (NumericMembershipOracle oracle = oracle(sul)) {
            oracle.setParallelism(parallelism);
            List<DefaultQuery<String, Word<String>>> queries =
                    List.of(query(word("c", "c")), query(word("a", "b", "b")), query(word("a", "b", "a")));
            SULException e = assertThrows(SULException.class, () -> oracle.processQueries(queries));
            assertTrue(e.getCause().getMessage().contains("abstract input " + word("a", "b") + " "), e.getCause().getMessage());
            assertEquals(word("c", X), queries.get(0).getOutput());
            // The failure is not cached
            assertThrows(SULException.class, () -> oracle.answerQuery(word("a", "b", "a")));
        }
    }

    @Test
    void reservedOutputIsRejected() {
        char reserved = X.charAt(0);
        NumericSULMapper mapper = new NumericSULMapper(INPUT_MAPPER, LARGEST,
                Collections.singletonList(Map.of(reserved, 1.5)), new SimpleSignalMapper());
        try (NumericMembershipOracle oracle = new NumericMembershipOracle(sul, mapper)) {
            assertThrows(IllegalStateException.class, () -> oracle.answerQuery(word("a")));
        }
    }

    @Test
    void incompleteExecutionWithoutTerminationIsAFailure() {
        sul = new PartialMealySUL(PartialMealySUL.robot(ALPHABET), Map.of(), Set.of()) {
            @Override
            public PrefixExecution executePrefix(Word<List<Double>> input) {
                return new PrefixExecution(new IODiscreteSignal<>(Word.epsilon(), Word.epsilon()), true);
            }
        };
        try (NumericMembershipOracle oracle = oracle(sul)) {
            assertThrows(SULException.class, () -> oracle.answerQuery(word("a")));
        }
    }

    @Test
    void executeIsNotAffectedByTheTermination() throws Exception {
        // The full-word execution does not check the termination. The output of each input is returned.
        NumericSUL unrestricted = robot(Map.of("c", 5.0));
        assertEquals(3, unrestricted.execute(MAPPER.mapInput(word("a", "b", "c"))).size());
        PrefixExecution execution = unrestricted.executePrefix(MAPPER.mapInput(word("a", "b", "c")));
        assertTrue(execution.terminated());
        assertEquals(3, execution.trace().size());
    }

    @Test
    void robustnessOfInadmissibleWordsIsRejected() {
        List<IOSignal<List<Double>>> observed = new ArrayList<>();
        try (NumericMembershipOracle oracle = oracle(sul)) {
            RobustnessOracle robustness = oracle.registerCostFunction(signal -> {
                observed.add(signal);
                return BELOW.apply(signal);
            });
            for (Word<String> input : List.of(word("b"), word("a", "a"), word("a", "b", "c", "a"), Word.<String>epsilon())) {
                assertThrows(IllegalArgumentException.class, () -> robustness.processQueryWithCost(query(input)));
            }
            // Also when the admissible prefix is cached
            oracle.answerQuery(word("a", "a"));
            assertThrows(IllegalArgumentException.class, () -> robustness.processQueryWithCost(query(word("a", "a"))));
            assertEquals(1, sul.getExecutionCount());
            assertEquals(0, robustness.getEvaluateCount());
            assertTrue(observed.isEmpty());

            RobustnessOracle.Evaluation evaluation = robustness.evaluate(query(word("a", "b", "c")));
            assertEquals(3.5 - 5.0, evaluation.robustness(), EPS);
            assertEquals(word("a", "b", "c"), evaluation.executedInput());
            // Only the genuine observations are evaluated
            assertEquals(List.of(1, 2, 3), observed.stream().map(IOSignal::size).toList());
            assertEquals(word("a", "b", "c").length(), observed.get(2).getOutputSignal().length());
            assertEquals(List.of(List.of(1.0), List.of(2.0), List.of(5.0)), observed.get(2).getOutputSignal().asList());
        }
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 4})
    void robustnessOfTerminatedExecutions(int parallelism) {
        sul = robot(Map.of("b", 2.0));
        try (NumericMembershipOracle oracle = oracle(sul)) {
            oracle.setParallelism(parallelism);
            RobustnessOracle robustness = oracle.registerCostFunction(BELOW);
            List<Word<String>> inputs = List.of(word("a", "b", "a"), word("a", "b", "c"), word("a", "a"), word("c"));
            // The word not admissible is ignored by the prefetch and rejected when it is queried
            robustness.prefetch(inputs);
            for (Word<String> input : inputs.subList(0, 2)) {
                DefaultQuery<String, Word<String>> query = query(input);
                RobustnessOracle.Evaluation evaluation = robustness.evaluate(query);
                assertEquals(3.5 - 2.0, evaluation.robustness(), EPS);
                assertEquals(word("a", "b"), evaluation.executedInput());
                assertEquals(word("a", "b", X), query.getOutput());
            }
            assertThrows(IllegalArgumentException.class, () -> robustness.processQueryWithCost(query(inputs.get(2))));
            assertEquals(3.5 - 5.0, robustness.processQueryWithCost(query(inputs.get(3))), EPS);
            assertEquals(sul.getExecutionCount(), robustness.getEvaluateCount());
            // Sequentially, the second word is answered by the termination of the first one
            assertEquals(parallelism == 1 ? 2 : 3, sul.getExecutionCount());
        }
    }

    @Test
    void robustnessAfterAMembershipQueryWithTermination() {
        sul = robot(Map.of("b", 2.0));
        try (NumericMembershipOracle oracle = oracle(sul)) {
            RobustnessOracle robustness = oracle.registerCostFunction(BELOW);
            oracle.answerQuery(word("a", "b", "c"));
            RobustnessOracle.Evaluation evaluation = robustness.evaluate(query(word("a", "b", "a")));
            assertEquals(word("a", "b"), evaluation.executedInput());
            // As for the other words, the abstract output is not sufficient to compute the robustness
            assertEquals(2, sul.getExecutionCount());
        }
    }

    /**
     * A nondeterministic termination conflicts with the cached observations, as a nondeterministic output does.
     */
    @ParameterizedTest
    @ValueSource(booleans = {false, true})
    void nondeterministicTerminationIsAConflict(boolean terminatesFirst) {
        AtomicBoolean terminates = new AtomicBoolean(terminatesFirst);
        sul = new PartialMealySUL(PartialMealySUL.robot(ALPHABET), Map.of(), Set.of()) {
            @Override
            public PrefixExecution executePrefix(Word<List<Double>> input) throws InterruptedException, ExecutionException {
                boolean terminated = terminates.getAndSet(!terminates.get());
                return new PrefixExecution(execute(terminated ? input.prefix(2) : input), terminated);
            }
        };
        try (NumericMembershipOracle oracle = oracle(sul)) {
            RobustnessOracle robustness = oracle.registerCostFunction(BELOW);
            oracle.answerQuery(word("a", "b", "a"));
            // The robustness is not cached, and the execution of the same word has a different length
            assertThrows(ConflictException.class, () -> robustness.evaluate(query(word("a", "b", "a"))));
        }
    }

    /**
     * The system does not terminate by "ab" at first, but it does in the execution of another extension.
     */
    @ParameterizedTest
    @ValueSource(strings = {"ab", "aba"})
    void terminationAfterAnotherExtensionIsAConflict(String first) {
        sul = new PartialMealySUL(PartialMealySUL.robot(ALPHABET), Map.of(), Set.of()) {
            @Override
            public PrefixExecution executePrefix(Word<List<Double>> input) throws InterruptedException, ExecutionException {
                boolean terminated = getExecutionCount() > 0;
                return new PrefixExecution(execute(terminated ? input.prefix(2) : input), terminated);
            }
        };
        try (NumericMembershipOracle oracle = oracle(sul)) {
            Word<String> word = word(first.split(""));
            assertEquals(first.length(), oracle.answerQuery(word).length());
            assertThrows(ConflictException.class, () -> oracle.answerQuery(word("a", "b", "c")));
        }
    }

    @Test
    void continuousSULMustOverrideExecutePrefixToTerminateEarly() throws Exception {
        Word<List<Double>> input = Word.fromSymbols(List.of(1.0), List.of(2.0));
        // The intermediate observations are kept
        PrefixExecution execution = new CountingContinuousNumericSUL(1.0).executePrefix(input);
        assertFalse(execution.terminated());
        assertEquals(3, assertInstanceOf(IOContinuousSignal.class, execution.trace()).getContinuousOutputSignal().size());
        // They must not be lost silently if the SUL can terminate early
        CountingContinuousNumericSUL terminating = new CountingContinuousNumericSUL(1.0) {
            @Override
            public boolean canTerminateEarly() {
                return true;
            }
        };
        assertThrows(UnsupportedOperationException.class, () -> terminating.executePrefix(input));
        assertEquals(0, terminating.getExecutionCount());
    }

    @Test
    void infiniteRobustnessIsKept() {
        try (NumericMembershipOracle oracle = oracle(sul)) {
            RobustnessOracle robustness = oracle.registerCostFunction(signal -> Double.POSITIVE_INFINITY);
            assertEquals(Double.POSITIVE_INFINITY, robustness.processQueryWithCost(query(word("a"))));
            assertEquals(Double.POSITIVE_INFINITY, robustness.processQueryWithCost(query(word("a"))));
            // The infinite values are evaluated again
            assertEquals(2, robustness.getEvaluateCount());
        }
    }
}
