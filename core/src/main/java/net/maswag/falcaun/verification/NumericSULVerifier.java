package net.maswag.falcaun.verification;

import lombok.extern.slf4j.Slf4j;
import de.learnlib.sul.SUL;
import de.learnlib.oracle.PropertyOracle.MealyPropertyOracle;
import de.learnlib.mapper.MappedSUL;
import net.automatalib.alphabet.Alphabet;
import net.maswag.falcaun.NumericSUL;
import net.maswag.falcaun.abstraction.SignalDiscretizer;
import net.maswag.falcaun.oracle.AdmissibleLanguage;
import net.maswag.falcaun.oracle.AdmissibleRandomWalkEQOracle;
import net.maswag.falcaun.oracle.AdmissibleWordsEQOracle;
import net.maswag.falcaun.oracle.EvaluationCountable;
import net.maswag.falcaun.oracle.GAEQOracle;
import net.maswag.falcaun.oracle.GAKind;
import net.maswag.falcaun.oracle.GASelectionKind;
import net.maswag.falcaun.oracle.HillClimbingEQOracle;
import net.maswag.falcaun.oracle.LengthMode;
import net.maswag.falcaun.oracle.MutateSelectEQOracle;
import net.maswag.falcaun.oracle.NumericMembershipOracle;
import net.maswag.falcaun.oracle.RobustnessGuidedEQOracle;
import net.maswag.falcaun.oracle.RobustnessOracle;
import net.maswag.falcaun.oracle.SAEQOracle;
import net.maswag.falcaun.signal.IOSignal;
import net.maswag.falcaun.signal.IOSignalPiece;
import net.maswag.falcaun.signal.Signal;
import net.maswag.falcaun.temporal.AdaptiveSTLUpdater;
import net.maswag.falcaun.temporal.TemporalLogic;

import java.io.IOException;
import java.io.OutputStream;
import java.util.*;
import java.util.function.Function;

import static de.learnlib.filter.cache.sul.SULCaches.createTreeCache;

/**
 * Verifies a Numeric System Under Learning (NumericSUL) against specified properties using various equivalence oracles and model checking techniques.
 * <p>This class provides a framework for verifying the behavior of a numeric system under learning by comparing it against a set of Signal Temporal Logic (STL) properties.
 * It uses learning algorithms, equivalence oracles, and model checkers to identify any discrepancies between the expected and actual behaviors.</p>
 * @author Masaki Waga {@literal <masakiwaga@gmail.com>}
 */
@Slf4j
public class NumericSULVerifier implements AutoCloseable {
    protected final NumericSUL sul;
    private final SignalDiscretizer signalDiscretizer;
    private final BlackBoxVerifier<List<Double>> verifier;
    private final NumericMembershipOracle memOracle;
    private final ObservationRegistry observations;
    private final EvaluationCountable.Sum evaluationCountables = new EvaluationCountable.Sum();
    private final double signalStep;
    /**
     * The step-wise SUL with the caches. The caches hide the early termination of the SUL.
     */
    private final SUL<String, String> stepwiseSUL;
    /**
     * The interpretation of the length by the equivalence oracles guided by the robustness added next time.
     */
    private LengthMode lengthMode = LengthMode.BOUNDED;

    /**
     * <p>Constructor for NumericSULVerifier.</p>
     *
     * @param sul        The system under test.
     * @param signalStep The signal step in the simulation
     * @param properties The LTL properties to be verified
     * @param signalDiscretizer     The I/O mapper between the abstract and concrete signals.
     */
    public NumericSULVerifier(NumericSUL sul, double signalStep, AdaptiveSTLUpdater<List<Double>> properties, SignalDiscretizer signalDiscretizer) {
        this(sul, signalStep, properties, signalDiscretizer, AdmissibleLanguage.unrestricted(signalDiscretizer.constructAbstractAlphabet()));
    }

    /**
     * Constructs a verifier of a system that can execute only the input words in an admissible language.
     * <p>
     * The SUL never executes an input word outside the language, and the properties are verified only for the words in
     * the language. The test words of the equivalence oracles are constructed only from the enabled inputs, except for
     * {@link #addWpMethodEQOracle} and {@link #addBFOracle}. These two use all the input words, and the inputs not
     * enabled are answered with {@link SignalDiscretizer#UNDEFINED_OUTPUT} without executing them.
     *
     * @param sul                The system under test.
     * @param signalStep         The signal step in the simulation
     * @param properties         The LTL properties to be verified
     * @param signalDiscretizer  The I/O mapper between the abstract and concrete signals.
     * @param admissibleLanguage The language of the abstract input words that can be executed by {@code sul}
     */
    public NumericSULVerifier(NumericSUL sul, double signalStep, AdaptiveSTLUpdater<List<Double>> properties, SignalDiscretizer signalDiscretizer,
                              AdmissibleLanguage<String> admissibleLanguage) {
        log.debug("Initialize numeric SUL verifier with signalStep: {}, properties: {}", signalStep, properties);
        this.sul = sul;
        this.signalStep = signalStep;
        this.signalDiscretizer = signalDiscretizer;
        this.observations = new ObservationRegistry(properties);
        Alphabet<List<Double>> concreteInputAlphabet = signalDiscretizer.constructConcreteAlphabet();
        Alphabet<String> abstractInputAlphabet = signalDiscretizer.constructAbstractAlphabet();

        // The step-wise SUL with the LearnLib caches. It is used only by the equivalence oracles executing the SUL step by step.
        SUL<List<Double>, IOSignalPiece<List<Double>>> cachedSUL = createTreeCache(concreteInputAlphabet, sul);
        this.stepwiseSUL = createTreeCache(abstractInputAlphabet, new MappedSUL<>(signalDiscretizer, cachedSUL));
        // create a regular membership oracle
        this.memOracle = new NumericMembershipOracle(sul, this.signalDiscretizer, admissibleLanguage);
        properties.setMemOracle(memOracle);
        verifier = new BlackBoxVerifier<>(this.memOracle, stepwiseSUL, properties, abstractInputAlphabet);
    }

    /**
     * @return the language of the abstract input words that can be executed by the SUL
     */
    public AdmissibleLanguage<String> getAdmissibleLanguage() {
        return this.memOracle.getAdmissibleLanguage();
    }

    private boolean isRestricted() {
        return !getAdmissibleLanguage().isUnrestricted(signalDiscretizer.constructAbstractAlphabet());
    }

    /**
     * Add an equivalence oracle guided by the robustness of the given cost function.
     * The SUL executions and their caches are shared with the membership oracle. The scores are reported by
     * {@link #getBestObservedInputs()}. The oracle must evaluate only nonempty admissible words because the robustness is
     * not defined for the other words.
     */
    void addRobustnessEqOracle(Function<IOSignal<List<Double>>, Double> costFunc,
                               Function<RobustnessOracle, ? extends RobustnessGuidedEQOracle> constructor) {
        RobustnessOracle oracle = this.memOracle.registerCostFunction(costFunc, observations.recorderFor(costFunc));
        RobustnessGuidedEQOracle eqOracle = constructor.apply(oracle);
        eqOracle.setLengthMode(lengthMode);
        evaluationCountables.add(eqOracle);
        this.verifier.addEqOracle(eqOracle);
    }

    /**
     * Sets how the equivalence oracles guided by the robustness (hill climbing, simulated annealing, mutate-select, and
     * genetic algorithms) added next time interpret the given length if the admissible language is restricted.
     *
     * @param lengthMode {@link LengthMode#BOUNDED} (the default) if the words without any admissible continuation can be
     *                   shorter, or {@link LengthMode#EXACT} if all the words must have the given length
     */
    public void setLengthMode(LengthMode lengthMode) {
        this.lengthMode = Objects.requireNonNull(lengthMode);
    }

    /**
     * Add an equivalence oracle by the Wp-method.
     * <p>
     * The test words are over the whole input alphabet even if the admissible language is restricted. Thus, this oracle
     * also tests which inputs are not enabled. They are not executed.
     */
    public void addWpMethodEQOracle(int maxDepth) {
        this.verifier.addWpMethodEQOracle(maxDepth);
    }

    /**
     * Add an equivalence oracle by the breadth-first exploration of the hypothesis.
     * <p>
     * As {@link #addWpMethodEQOracle}, the test words are over the whole input alphabet.
     */
    public void addBFOracle(double multiplier) {
        this.verifier.addBFOracle(multiplier);
    }

    /**
     * Add an equivalence oracle by random words.
     * <p>
     * If the admissible language is restricted, each input is chosen from the enabled inputs. A word can be shorter than
     * {@code minLength} only if it has no admissible continuation.
     *
     * @see AdmissibleWordsEQOracle#randomWords
     */
    public void addRandomWordEQOracle(int minLength, int maxLength, int maxTests, Random random, int batchSize) {
        if (isRestricted()) {
            this.verifier.addEqOracle(AdmissibleWordsEQOracle.randomWords(memOracle, minLength, maxLength, maxTests, random, batchSize));
        } else {
            this.verifier.addRandomWordEQOracle(minLength, maxLength, maxTests, random, batchSize);
        }
    }

    /**
     * Add an equivalence oracle by random walks.
     * <p>
     * If the admissible language is restricted, each input is chosen from the enabled inputs, and a walk restarts if
     * there is none.
     *
     * @throws UnsupportedOperationException if the SUL can terminate early. This oracle executes the SUL step by step
     *                                       through the caches, which do not tell the termination.
     * @see AdmissibleRandomWalkEQOracle
     */
    public void addRandomWalkEQOracle(double restartProbability, long maxSteps, Random random) {
        if (sul.canTerminateEarly()) {
            throw new UnsupportedOperationException("The random-walk equivalence oracle does not support a SUL that can terminate early because it cannot observe the termination");
        }
        if (isRestricted()) {
            this.verifier.addEqOracle(new AdmissibleRandomWalkEQOracle(stepwiseSUL, getAdmissibleLanguage(), restartProbability, maxSteps, random));
        } else {
            this.verifier.addRandomWalkEQOracle(restartProbability, maxSteps, random);
        }
    }

    /**
     * Add an equivalence oracle by the complete exploration of the input words of the given lengths.
     * <p>
     * If the admissible language is restricted, only the nonempty admissible words are explored. A word can be shorter
     * than {@code minDepth} only if it has no admissible continuation.
     *
     * @see AdmissibleWordsEQOracle#completeExploration
     */
    public void addCompleteExplorationEQOracle(int minDepth, int maxDepth, int batchSize) {
        if (isRestricted()) {
            this.verifier.addEqOracle(AdmissibleWordsEQOracle.completeExploration(memOracle, minDepth, maxDepth, batchSize));
        } else {
            this.verifier.addCompleteExplorationEQOracle(minDepth, maxDepth, batchSize);
        }
    }

    /**
     * Add a corner case equivalence oracle.
     * <p>This oracle tries the corner case input, i.e., the inputs with the same values. If the admissible language is
     * restricted, only the longest admissible prefix of each input is tried.</p>
     * @param length The length of the input.
     * @param minStep The minimum step of the corner case.
     */
    public void addCornerCaseEQOracle(int length, int minStep) {
        this.evaluationCountables.add(this.verifier.addCornerCaseEQOracle(length, minStep));
    }

    /**
     * Set timeout to the equivalence oracle added next time.
     *
     * @param timeout timeout in seconds.
     */
    public void setTimeout(long timeout) {
        this.verifier.setTimeout(timeout);
    }

    public void addHillClimbingEQOracle(TemporalLogic.STLCost costFunc,
                                        int length,
                                        Random random,
                                        int maxTests,
                                        int generationSize,
                                        int childrenSize,
                                        boolean resetWord) {
        this.addRobustnessEqOracle(costFunc, oracle ->
                new HillClimbingEQOracle(oracle, length, random, maxTests, generationSize, childrenSize, resetWord));
    }

    /**
     * <p>addHillClimbingEQOracle.</p>
     *
     * @param costFunc       a {@link java.util.function.Function} object.
     * @param length         a int.
     * @param random         a {@link java.util.Random} object.
     * @param maxTests       a int.
     * @param generationSize a int.
     * @param childrenSize   a int.
     * @param resetWord      a boolean.
     * @param ltlOracle      a {@link de.learnlib.oracle.PropertyOracle.MealyPropertyOracle} object.
     */
    public void addHillClimbingEQOracle(Function<IOSignal<List<Double>>, Double> costFunc,
                                        int length,
                                        Random random,
                                        int maxTests,
                                        int generationSize,
                                        int childrenSize,
                                        boolean resetWord,
                                        MealyPropertyOracle<String, String, String> ltlOracle) {
        this.addRobustnessEqOracle(costFunc, oracle ->
                new HillClimbingEQOracle(oracle, length, random, maxTests, generationSize, childrenSize, resetWord, ltlOracle));
    }

    public void addHillClimbingEQOracleAll(int length,
                                           Random random,
                                           int maxTests,
                                           int generationSize,
                                           int childrenSize,
                                           boolean resetWord) {
        for (int i = 0; i < this.getProperties().size(); i++) {
            this.addHillClimbingEQOracle(this.getProperties().getSTLProperties().get(i),
                    length, random, maxTests, generationSize, childrenSize, resetWord, this.getProperties().list().get(i));

        }
    }

    /**
     * <p>addSAEQOracle.</p>
     *
     * @param costFunc       a {@link java.util.function.Function} object.
     * @param length         a int.
     * @param random         a {@link java.util.Random} object.
     * @param maxTests       a int.
     * @param generationSize a int.
     * @param childrenSize   a int.
     * @param resetWord      a boolean.
     * @param alpha          a double.
     * @param ltlOracle      a {@link de.learnlib.oracle.PropertyOracle.MealyPropertyOracle} object.
     */
    public void addSAEQOracle(Function<IOSignal<List<Double>>, Double> costFunc,
                              int length,
                              Random random,
                              int maxTests,
                              int generationSize,
                              int childrenSize,
                              boolean resetWord,
                              double alpha,
                              MealyPropertyOracle<String, String, String> ltlOracle) {
        this.addRobustnessEqOracle(costFunc, oracle ->
                new SAEQOracle(oracle, length, random, maxTests, generationSize, childrenSize, resetWord, alpha, ltlOracle));
    }

    void addMutateSelectEQOracle(Function<IOSignal<List<Double>>, Double> costFunc,
                                 int length,
                                 Random random,
                                 int maxTests,
                                 int generationSize,
                                 int childrenSize,
                                 int changeSize,
                                 boolean resetWord) {
        this.addRobustnessEqOracle(costFunc, oracle ->
                new MutateSelectEQOracle(oracle, length, random, maxTests, generationSize, childrenSize, resetWord, changeSize));
    }

    /**
     * add a Genetic algorithm-based equivalence oracle
     *
     * @param costFunc            The cost function assigning a Double to each OutputSignal. This is typically an STL formula.
     * @param length              length of the generated signals
     * @param maxTests            maximum test size
     * @param selectionKind       kind of the selection method
     * @param generationSize      size of each generation. This must be an even number.
     * @param crossoverProb       probability to have crossover
     * @param mutationProbability probability to have mutation
     * @param ltlOracle           the LTL formula
     */
    public void addGAEQOracle(Function<IOSignal<List<Double>>, Double> costFunc,
                       int length,
                       int maxTests,
                       GASelectionKind selectionKind,
                       int generationSize,
                       double crossoverProb,
                       double mutationProbability, // e.g., 1.0 / length
                       MealyPropertyOracle<String, String, String> ltlOracle) {
        this.addGAEQOracle(costFunc, length, maxTests, selectionKind, generationSize, crossoverProb,
                mutationProbability, ltlOracle, GAKind.STEADY_STATE);
    }

    /**
     * add a Genetic algorithm-based equivalence oracle with the given kind of the genetic algorithm
     *
     * @param kind the kind of the genetic algorithm. With {@link GAKind#GENERATIONAL}, each generation is executed
     *             in parallel if the parallelism is set by {@link #setParallelism(int)}.
     * @see #addGAEQOracle(Function, int, int, GASelectionKind, int, double, double, MealyPropertyOracle)
     */
    public void addGAEQOracle(Function<IOSignal<List<Double>>, Double> costFunc,
                              int length,
                              int maxTests,
                              GASelectionKind selectionKind,
                              int generationSize,
                              double crossoverProb,
                              double mutationProbability,
                              MealyPropertyOracle<String, String, String> ltlOracle,
                              GAKind kind) {
        this.addRobustnessEqOracle(costFunc, oracle ->
                new GAEQOracle(oracle, length, maxTests, selectionKind, generationSize, crossoverProb, mutationProbability, ltlOracle, kind));
    }

    /**
     * Sets the number of the SUL executions in parallel.
     * <p>
     * If the SUL can be forked ({@link NumericSUL#canFork()}), the independent executions requested by the learner
     * (batches of membership queries) and by the equivalence oracles are run in parallel on {@code parallelism} forks
     * of the SUL (see {@link NumericMembershipOracle#setParallelism(int)}). Otherwise, the SUL is executed
     * sequentially as with {@code parallelism = 1}. For a deterministic SUL, the verification result, including a
     * failure of the SUL execution, is the same as the sequential one; only some speculative executions may be added.
     * This does not hold if the verification is stopped by a wall-clock timeout ({@link #setTimeout(long)}), which
     * can be reached at a different point, if the SUL is not deterministic, e.g., fails only sometimes, or if the
     * execution of a word can fail while the execution of its extension succeeds, because a word is not executed
     * separately when its extension is executed in the same parallel execution.
     * <p>
     * The forks are closed by {@link #close()}.
     *
     * @param parallelism the number of the SUL executions in parallel; 1 (the default) for the sequential execution
     */
    public void setParallelism(int parallelism) {
        this.memOracle.setParallelism(parallelism);
    }

    /**
     * @return the number of the SUL executions in parallel
     */
    public int getParallelism() {
        return this.memOracle.getParallelism();
    }

    /**
     * Returns the concrete input signal of a counterexample.
     *
     * @param cex a counterexample in the result of {@link #run()}
     * @return the concrete input signal constructed from the abstract input of {@code cex}
     */
    public Signal concreteInput(VerificationResult.Counterexample<?> cex) {
        Signal result = new Signal(this.signalStep);
        result.addAll(this.signalDiscretizer.mapInput(cex.abstractInput()));
        return result;
    }

    /**
     * Run black-box checking.
     * <p>
     * The observations reported by {@link #getBestObservedInputs()} are reset at the beginning.
     *
     * @return the result of black-box checking including the statistics of the SUL executions
     * @see BlackBoxVerifier#run()
     */
    public VerificationResult<List<Double>> run() {
        observations.reset();
        VerificationResult<List<Double>> result = verifier.run();
        return result.withStatistics(new VerificationResult.Statistics(
                result.statistics().learningRounds(),
                result.statistics().hypothesisStates(),
                OptionalInt.of(getSutExecutionCount()),
                OptionalInt.of(getEqEvaluationCount()),
                OptionalDouble.of(getSimulationTimeSecond())));
    }

    /**
     * Returns the lowest robustness observed by the equivalence oracles guided by the robustness in the latest
     * {@link #run()}, with the executed input word, for each original property.
     * <p>
     * This is available also for the unresolved properties, and after a timeout, an interruption, or a failure of
     * {@link #run()}. An observation is not a confirmed counterexample even if the robustness is negative, and it is the
     * minimum only among the scores received by these oracles. See {@link net.maswag.falcaun.oracle.BestObservation} for
     * the counted scores. The properties are not scored by the other equivalence oracles, e.g., the corner-case one.
     *
     * @return an immutable snapshot, which is not changed by the following runs
     */
    public BestObservedInputs getBestObservedInputs() {
        return observations.snapshot();
    }

    /**
     * Wirte the DOT of the Mealy machine witnessing a counterexample.
     *
     * @param cex a counterexample in the result of {@link #run()}
     * @param a   Write the DOT to {@code a}
     * @throws IOException The exception by GraphDOT.write
     */
    public void writeDOTCex(VerificationResult.Counterexample<?> cex, Appendable a) throws IOException {
        verifier.writeDOTCex(cex, a);
    }

    /**
     * Wirte the DOT of the learned Mealy machine
     *
     * @param a Write the DOT to {@code a}
     * @throws IOException The exception by GraphDOT.write
     */
    public void writeDOTLearnedMealy(Appendable a) throws IOException {
        verifier.writeDOTLearnedMealy(a);
    }

    /**
     * Write the ETF of the learned Mealy machine.
     *
     * @param os Write the ETF to {@code os}
     */
    public void writeETFLearnedMealy(OutputStream os) {
        verifier.writeETFLearnedMealy(os);
    }

    /**
     * Visualize the Mealy machine witnessing a counterexample.
     *
     * @param cex a counterexample in the result of {@link #run()}
     */
    public void visualizeCex(VerificationResult.Counterexample<?> cex) {
        this.verifier.visualizeCex(cex);
    }

    /**
     * Visualize the learned Mealy machine
     */
    public void visualizeLearnedMealy() {
        this.verifier.visualizeLearnedMealy();
    }

    /**
     * @return the number of the executions of the SUL
     */
    public int getSutExecutionCount() {
        return this.sul.getExecutionCount();
    }

    /**
     * Returns the number of the evaluations of input words by the equivalence oracles.
     * <p>
     * This is not necessarily the number of the SUL executions by the equivalence oracles. For example, the
     * corner-case equivalence oracle counts every evaluated word, including the ones answered by a cache, while the
     * robustness-based equivalence oracles count only the actual executions.
     *
     * @return the number of the evaluations of input words by the equivalence oracles
     */
    public int getEqEvaluationCount() {
        return evaluationCountables.getEvaluateCount();
    }

    /**
     * @return Signal Temporal Logic (STL) properties to be verified
     */
    public AdaptiveSTLUpdater<List<Double>> getProperties() {
        return this.verifier.getProperties();
    }

    public void addSAEQOracleAll(int length, Random random, int maxTest, int generationSize, int childrenSize, boolean resetWord, double alpha) {
        for (int i = 0; i < this.getProperties().size(); i++) {
            this.addSAEQOracle(this.getProperties().getSTLProperties().get(i),
                    length, random, maxTest, generationSize, childrenSize, resetWord, alpha, this.getProperties().list().get(i));
        }
    }

    public void addGAEQOracleAll(int length, int maxTest, GASelectionKind selectionKind, int populationSize, double crossoverProb, double mutationProb, GAKind kind) {
        for (int i = 0; i < this.getProperties().size(); i++) {
            this.addGAEQOracle(this.getProperties().getSTLProperties().get(i),
                    length, maxTest, selectionKind, populationSize, crossoverProb, mutationProb, this.getProperties().list().get(i), kind);
        }
    }

    public void addGAEQOracleAll(int length, int maxTest, GASelectionKind selectionKind, int populationSize, double crossoverProb, double mutationProb) {
        for (int i = 0; i < this.getProperties().size(); i++) {
            this.addGAEQOracle(this.getProperties().getSTLProperties().get(i),
                    length, maxTest, selectionKind, populationSize, crossoverProb, mutationProb, this.getProperties().list().get(i));
        }
    }

    /**
     * {@inheritDoc}
     * <p>
     * The forks of the SUL ({@link #setParallelism(int)}) and the SUL itself, e.g., the MATLAB engine or the Python
     * interpreter, are closed. The SUL is closed after all its forks are closed. The forks and the SUL are closed with
     * the interrupt status of the calling thread cleared, so that their interruptible cleanup is not cut short; the
     * interrupt status is restored at the end.
     */
    @Override
    public void close() throws Exception {
        boolean interrupted = Thread.interrupted();
        try {
            this.memOracle.close();
            while (this.memOracle.hasOpenForks()) {
                // The shutdown was interrupted. Wait for the forks again.
                interrupted |= Thread.interrupted();
                this.memOracle.close();
            }
        } finally {
            interrupted |= Thread.interrupted();
            try {
                this.sul.close();
            } finally {
                if (interrupted) {
                    Thread.currentThread().interrupt();
                }
            }
        }
    }

    /**
     * @return the execution time for the simulations
     */
    public double getSimulationTimeSecond() {
        return this.sul.getSimulationTimeSecond();
    }
}
