package net.maswag.falcaun.oracle;

import de.learnlib.oracle.PropertyOracle.MealyPropertyOracle;
import org.slf4j.LoggerFactory;
import org.uma.jmetal.algorithm.singleobjective.geneticalgorithm.SteadyStateGeneticAlgorithm;
import org.uma.jmetal.operator.crossover.CrossoverOperator;
import org.uma.jmetal.operator.mutation.MutationOperator;
import org.uma.jmetal.operator.selection.SelectionOperator;
import org.uma.jmetal.solution.integersolution.IntegerSolution;
import org.uma.jmetal.util.evaluator.SolutionListEvaluator;

import java.util.List;
import java.util.Objects;

/**
 * <p>SimulinkSteadyStateGeneticAlgorithm class.</p>
 *
 * @author Masaki Waga {@literal <masakiwaga@gmail.com>}
 */
public class EQSteadyStateGeneticAlgorithm extends SteadyStateGeneticAlgorithm<IntegerSolution> {
    private static final org.slf4j.Logger LOGGER = LoggerFactory.getLogger(EQSteadyStateGeneticAlgorithm.class);
    private EQSearchProblem problem;
    private MealyPropertyOracle<String, String, String> ltlOracle;

    EQSteadyStateGeneticAlgorithm(EQSearchProblem problem, int maxEvaluations, int populationSize, CrossoverOperator<IntegerSolution> crossoverOperator, MutationOperator<IntegerSolution> mutationOperator, SelectionOperator<List<IntegerSolution>, IntegerSolution> selectionOperator, SolutionListEvaluator<IntegerSolution> evaluator, MealyPropertyOracle<String, String, String> ltlOracle) {
        super(problem, maxEvaluations, populationSize, crossoverOperator, mutationOperator, selectionOperator);
        this.problem = problem;
        this.ltlOracle = ltlOracle;
    }

    /** {@inheritDoc} */
    @Override
    protected boolean isStoppingConditionReached() {
        if (super.isStoppingConditionReached()) {
            LOGGER.debug("Stop because it reached maxEvaluations");
            return true;
        }
        return ltlOracle.isDisproved() || problem.isStopped();
    }

    /**
     * {@inheritDoc}
     * <p>
     * The input words of the population are executed in parallel if the SUL is executed in parallel. The steady-state
     * GA evaluates the initial population and then one offspring in each iteration, so only the initial population
     * benefits from the parallel execution. The evaluation itself is sequential, as in jMetal.
     */
    @Override
    protected List<IntegerSolution> evaluatePopulation(List<IntegerSolution> population) {
        problem.prefetch(population);
        return super.evaluatePopulation(population);
    }

    /**
     * {@inheritDoc}
     *
     * Create initial population only for the initial run
     */
    @Override
    protected List<IntegerSolution> createInitialPopulation() {
        if (Objects.isNull(this.population)) {
            LOGGER.debug("new population is generated");
            return super.createInitialPopulation();
        } else {
            LOGGER.debug("previous population is reused");
            return this.population;
        }
    }
}
