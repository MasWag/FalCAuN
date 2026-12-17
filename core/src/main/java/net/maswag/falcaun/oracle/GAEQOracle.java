package net.maswag.falcaun.oracle;

import de.learnlib.oracle.EquivalenceOracle;
import de.learnlib.oracle.PropertyOracle;
import de.learnlib.query.DefaultQuery;
import net.automatalib.automaton.transducer.MealyMachine;
import net.automatalib.word.Word;
import org.slf4j.LoggerFactory;
import org.uma.jmetal.algorithm.Algorithm;
import org.uma.jmetal.operator.crossover.CrossoverOperator;
import org.uma.jmetal.operator.mutation.MutationOperator;
import org.uma.jmetal.operator.selection.SelectionOperator;
import org.uma.jmetal.operator.selection.impl.BestSolutionSelection;
import org.uma.jmetal.operator.selection.impl.BinaryTournamentSelection;
import org.uma.jmetal.solution.integersolution.IntegerSolution;
import org.uma.jmetal.util.comparator.ObjectiveComparator;
import org.uma.jmetal.util.evaluator.impl.SequentialSolutionListEvaluator;
import org.uma.jmetal.util.pseudorandom.JMetalRandom;

import org.jetbrains.annotations.Nullable;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Comparator;
import java.util.List;
import java.util.Random;

/**
 * Equivalence query using genetic algorithm
 *
 * @author Masaki Waga
 *
 * <p>We use uniform crossover and random mutation.</p>
 */
public class GAEQOracle implements EquivalenceOracle.MealyEquivalenceOracle<String, String>,
        RobustnessGuidedEQOracle {
    private final Algorithm<IntegerSolution> algorithm;
    private final EQSearchProblem problem;
    private static final org.slf4j.Logger LOGGER = LoggerFactory.getLogger(GAEQOracle.class);
    private final PropertyOracle.MealyPropertyOracle<String, String, String> ltlOracle;
    private final Random random;

    public GAEQOracle(RobustnessOracle memOracle, int length, int maxEvaluations, GASelectionKind selectionKind, int populationSize, double crossoverProb, double mutationProbability, PropertyOracle.MealyPropertyOracle<String, String, String> ltlOracle) {
        this(memOracle, length, maxEvaluations, selectionKind, populationSize, crossoverProb, mutationProbability, ltlOracle, new Random(0));
    }

    /**
     * Constructs a GA-based equivalence oracle with the given kind of the genetic algorithm.
     * <p>
     * With {@link GAKind#GENERATIONAL}, each generation is evaluated as a batch, which is executed in parallel if the
     * SUL is executed in parallel ({@link NumericMembershipOracle#setParallelism(int)}). With
     * {@link GAKind#STEADY_STATE} (the default of the other constructors), only the initial population is.
     *
     * @param kind the kind of the genetic algorithm
     */
    public GAEQOracle(RobustnessOracle memOracle, int length, int maxEvaluations, GASelectionKind selectionKind, int populationSize, double crossoverProb, double mutationProbability, PropertyOracle.MealyPropertyOracle<String, String, String> ltlOracle, GAKind kind) {
        this(memOracle, length, maxEvaluations, selectionKind, populationSize, crossoverProb, mutationProbability, ltlOracle, new Random(0), kind);
    }

    GAEQOracle(RobustnessOracle memOracle, int length, int maxEvaluations, GASelectionKind selectionKind, int populationSize, double crossoverProb, double mutationProbability, PropertyOracle.MealyPropertyOracle<String, String, String> ltlOracle, Random random) {
        this(memOracle, length, maxEvaluations, selectionKind, populationSize, crossoverProb, mutationProbability, ltlOracle, random, GAKind.STEADY_STATE);
    }

    GAEQOracle(RobustnessOracle memOracle, int length, int maxEvaluations, GASelectionKind selectionKind, int populationSize, double crossoverProb, double mutationProbability, PropertyOracle.MealyPropertyOracle<String, String, String> ltlOracle, Random random, GAKind kind) {
        if (kind == GAKind.GENERATIONAL && populationSize % 2 != 0) {
            throw new IllegalArgumentException("The population size of the generational GA must be even: " + populationSize);
        }

        this.problem = new EQSearchProblem(memOracle, length);
        this.random = random;
        CrossoverOperator<IntegerSolution> crossoverOperator = new IntegerUniformCrossover(crossoverProb, random);
        MutationOperator<IntegerSolution> mutationOperator = new IntegerRandomMutation(mutationProbability, random);
        Comparator<IntegerSolution> fitnessComparator = new ObjectiveComparator<>(0);
        this.ltlOracle = ltlOracle;

        SelectionOperator<List<IntegerSolution>, IntegerSolution> selection;

        switch (selectionKind) {
            case BestSolution:
                selection = new BestSolutionSelection<>(fitnessComparator);
                break;
            case Tournament:
                selection = new BinaryTournamentSelection<>(fitnessComparator);
                break;
            default:
                selection = null;
                break;
        }

        // We use steady state GA because, otherwise, it converged to a suboptimal point. Perhaps we can improve by parameter tuning.
        // See also https://www.researchgate.net/post/Whats_the_difference_between_the_steady_state_genetic_algorithm_and_the_generational_genetic_algorithm
        this.algorithm = switch (kind) {
            case STEADY_STATE -> new EQSteadyStateGeneticAlgorithm(
                    problem,
                    maxEvaluations,
                    populationSize,
                    crossoverOperator,
                    mutationOperator,
                    selection,
                    new SequentialSolutionListEvaluator<>(),
                    ltlOracle);
            case GENERATIONAL -> new EQGenerationalGeneticAlgorithm(
                    problem,
                    maxEvaluations,
                    populationSize,
                    crossoverOperator,
                    mutationOperator,
                    selection,
                    new BatchSolutionListEvaluator(),
                    ltlOracle);
        };
    }

    /** {@inheritDoc} */
    @Override
    public void setLengthMode(LengthMode lengthMode) {
        problem.setLengthMode(lengthMode);
    }

    /**
     * @return whether the property is disproved.
     */
    private boolean isDisproved() {
        return ltlOracle.isDisproved();
    }

    /** {@inheritDoc} */
    @Nullable
    @Override
    public DefaultQuery<String, Word<String>> findCounterExample(MealyMachine<?, String, ?, String> hypothesis, Collection<? extends String> symbolList) {
        if (isDisproved()) {
            LOGGER.info("The specification is already disproved!!");
            return null;
        }
        // Fail fast on empty inputs
        if (symbolList.isEmpty()) {
            LOGGER.warn("Passed empty set of inputs to equivalence oracle; no counterexample can be found!");
            return null;
        }
        problem.setHypothesis(hypothesis);
        problem.setSymbolList(new ArrayList<>(symbolList));
        if (!problem.hasCandidate()) {
            LOGGER.warn("There is no nonempty admissible word of the given length; no counterexample can be found!");
            return null;
        }
        JMetalRandom.getInstance().setSeed(random.nextLong());
        algorithm.run();
        if (problem.isStopped()) {
            LOGGER.info("Counter example is found!! {}", problem.getCexQuery());
            return problem.getCexQuery();
        }
        LOGGER.info("Counter example is NOT found :(");
        return null;
    }

    public int getEvaluateCount() {
        return problem.getEvaluateCount();
    }
}
