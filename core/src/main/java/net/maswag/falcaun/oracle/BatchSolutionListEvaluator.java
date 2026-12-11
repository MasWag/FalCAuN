package net.maswag.falcaun.oracle;

import org.uma.jmetal.problem.Problem;
import org.uma.jmetal.solution.integersolution.IntegerSolution;
import org.uma.jmetal.util.evaluator.SolutionListEvaluator;

import java.util.List;

/**
 * A jMetal {@link SolutionListEvaluator} executing the input words of a population in parallel.
 * <p>
 * The words of the whole population are prefetched by {@link EQSearchProblem#prefetch}, i.e., executed in parallel if
 * the SUL is executed in parallel ({@link NumericMembershipOracle#setParallelism(int)}), and then the solutions are
 * evaluated sequentially in their order, as by jMetal's {@code SequentialSolutionListEvaluator}. Thus, the evaluation
 * is the same as the sequential one for a deterministic SUL. Unlike jMetal's {@code MultiThreadedSolutionListEvaluator},
 * {@link EQSearchProblem#evaluate} is never called concurrently, which is required by the caches of
 * {@link NumericMembershipOracle} and, e.g., by the SULs in Python.
 */
class BatchSolutionListEvaluator implements SolutionListEvaluator<IntegerSolution> {
    @Override
    public List<IntegerSolution> evaluate(List<IntegerSolution> solutionList, Problem<IntegerSolution> problem) {
        if (problem instanceof EQSearchProblem eqSearchProblem) {
            eqSearchProblem.prefetch(solutionList);
        }
        solutionList.forEach(problem::evaluate);
        return solutionList;
    }

    @Override
    public void shutdown() {
        // There is no resource to release
    }
}
