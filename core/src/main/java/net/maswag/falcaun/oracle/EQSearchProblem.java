package net.maswag.falcaun.oracle;

import de.learnlib.query.DefaultQuery;
import lombok.Getter;
import lombok.extern.slf4j.Slf4j;
import net.automatalib.automaton.transducer.MealyMachine;
import net.automatalib.word.Word;
import org.jetbrains.annotations.Nullable;
import org.uma.jmetal.problem.integerproblem.impl.AbstractIntegerProblem;
import org.uma.jmetal.solution.integersolution.IntegerSolution;
import org.uma.jmetal.util.bounds.Bounds;

import java.util.Collections;
import java.util.List;
import java.util.Objects;

/**
 * <p>EQSearchProblem class.</p>
 * <p>
 * The variables of a solution are the genes decoded by {@link AdmissibleWordDecoder}. Thus, every solution represents a
 * nonempty admissible word, regardless of the crossover and the mutation, provided that there is such a word
 * ({@link #hasCandidate()}).
 *
 * @author Masaki Waga {@literal <masakiwaga@gmail.com>}
 */
@Slf4j
public class EQSearchProblem extends AbstractIntegerProblem implements EvaluationCountable {
    private List<? extends String> symbolList;
    private final RobustnessOracle memOracle;
    private MealyMachine<?, String, ?, String> hypothesis;
    private final int length;
    private LengthMode lengthMode = LengthMode.BOUNDED;
    @Nullable
    private AdmissibleWordDecoder decoder;
    private DefaultQuery<String, Word<String>> cexQuery;
    private boolean stopped = false;
    @Getter
    private int evaluateCount = 0;

    EQSearchProblem(RobustnessOracle memOracle, int length) {
        this.memOracle = memOracle;
        this.length = length;
        numberOfObjectives(1);
        name("EQSearchProblem");

        // The solutions share these bounds, so the upper bound follows the latest symbol list even for a reused population.
        bounds = Collections.nCopies(length, new Bounds<>() {
            @Override
            public Integer getLowerBound() {
                return 0;
            }

            @Override
            public Integer getUpperBound() {
                return Objects.isNull(symbolList) ? 0 : symbolList.size() - 1;
            }
        });
    }

    void setSymbolList(List<? extends String> symbolList) {
        this.symbolList = symbolList;
    }

    /**
     * Sets how the length of the words is interpreted if the admissible language is restricted.
     */
    void setLengthMode(LengthMode lengthMode) {
        this.lengthMode = Objects.requireNonNull(lengthMode);
    }

    private AdmissibleWordDecoder decoder() {
        decoder = AdmissibleWordDecoder.of(decoder, memOracle, symbolList, lengthMode);
        return decoder;
    }

    /**
     * @return whether there is a word to be evaluated
     */
    boolean hasCandidate() {
        return decoder().hasCandidate(length);
    }

    /** {@inheritDoc} */
    @Override
    public IntegerSolution evaluate(IntegerSolution integerSolution) {
        DefaultQuery<String, Word<String>> query = new DefaultQuery<>(decode(integerSolution));
        int oldCount = memOracle.getEvaluateCount();
        double robustness = memOracle.processQueryWithCost(query);
        evaluateCount += memOracle.getEvaluateCount() - oldCount;
        integerSolution.objectives()[0] = robustness;
        log.trace("Robustness: {}", robustness);
        Word<String> hypOutput = hypothesis.computeOutput(query.getInput());
        if (!Objects.equals(hypOutput, query.getOutput())) {
            log.debug("CEX with Robustness: {}", robustness);
            stopped = true;
            cexQuery = query;
        }
        return integerSolution;
    }

    /**
     * Returns the input word represented by a solution. This is the only way to obtain a word from a solution, so the
     * prefetched words, the evaluated words, and the words of the counterexamples are the same.
     */
    Word<String> decode(IntegerSolution integerSolution) {
        return Objects.requireNonNull(decoder().decode(integerSolution.variables(), length), "There is no admissible word");
    }

    /**
     * Executes the input words of the solutions in parallel if the SUL is executed in parallel, so that the following
     * {@link #evaluate} calls are answered from the cache. The executions are counted as the evaluations of this
     * problem.
     *
     * @param solutions the solutions to be evaluated
     */
    void prefetch(List<IntegerSolution> solutions) {
        if (memOracle.getParallelism() <= 1) {
            return;
        }
        int oldCount = memOracle.getEvaluateCount();
        memOracle.prefetch(solutions.stream().map(this::decode).toList());
        evaluateCount += memOracle.getEvaluateCount() - oldCount;
    }

    DefaultQuery<String, Word<String>> getCexQuery() {
        return cexQuery;
    }

    void setHypothesis(MealyMachine<?, String, ?, String> hypothesis) {
        this.hypothesis = hypothesis;
        stopped = false;
    }

    boolean isStopped() {
        return stopped;
    }
}
