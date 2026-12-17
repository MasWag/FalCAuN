package net.maswag.falcaun.oracle;

import de.learnlib.oracle.EquivalenceOracle;
import de.learnlib.query.DefaultQuery;
import de.learnlib.sul.SUL;
import lombok.extern.slf4j.Slf4j;
import net.automatalib.automaton.transducer.MealyMachine;
import net.automatalib.word.Word;
import net.automatalib.word.WordBuilder;
import org.jetbrains.annotations.Nullable;

import java.util.Collection;
import java.util.List;
import java.util.Objects;
import java.util.Random;

/**
 * Equivalence oracle by random walks choosing only the inputs enabled by an {@link AdmissibleLanguage}.
 * <p>
 * This is the counterpart of {@link de.learnlib.oracle.equivalence.mealy.RandomWalkEQOracle} for a restricted
 * admissible language. A walk restarts with a fixed probability before each step, and whenever no input is enabled. As
 * in LearnLib, the number of the steps is accumulated over the hypotheses.
 * <p>
 * The SUL is executed step by step. <b>It must not terminate early</b>: this oracle cannot observe the termination,
 * because {@link SUL} does not tell it, and the caches of LearnLib may answer a step without executing the SUL.
 */
@Slf4j
public class AdmissibleRandomWalkEQOracle implements EquivalenceOracle.MealyEquivalenceOracle<String, String> {
    private final SUL<String, String> sul;
    private final AdmissibleLanguage<String> language;
    private final double restartProbability;
    private final long maxSteps;
    private final Random random;
    private long steps = 0;

    /**
     * @param sul                the abstract system under learning, which must not terminate early
     * @param language           the language of the words that can be executed by {@code sul}
     * @param restartProbability the probability to restart before each step
     * @param maxSteps           the maximum number of the steps
     */
    public AdmissibleRandomWalkEQOracle(SUL<String, String> sul, AdmissibleLanguage<String> language,
                                        double restartProbability, long maxSteps, Random random) {
        this.sul = sul;
        this.language = language;
        this.restartProbability = restartProbability;
        this.maxSteps = maxSteps;
        this.random = random;
    }

    /** {@inheritDoc} */
    @Nullable
    @Override
    public DefaultQuery<String, Word<String>> findCounterExample(MealyMachine<?, String, ?, String> hypothesis,
                                                                 Collection<? extends String> inputs) {
        return walk(hypothesis, new AdmissibleWordDecoder(language, inputs, LengthMode.BOUNDED));
    }

    @Nullable
    private <S, T> DefaultQuery<String, Word<String>> walk(MealyMachine<S, String, T, String> hypothesis, AdmissibleWordDecoder decoder) {
        if (!decoder.hasCandidate(1)) {
            log.warn("No input is enabled at the beginning; no counterexample can be found!");
            return null;
        }
        while (steps < maxSteps) {
            final DefaultQuery<String, Word<String>> cex = walkOnce(hypothesis, decoder);
            if (cex != null) {
                return cex;
            }
        }
        return null;
    }

    /**
     * Walks from the initial state until a counterexample is found, the walk restarts, or the steps are exhausted. At
     * least one step is executed.
     */
    @Nullable
    private <S, T> DefaultQuery<String, Word<String>> walkOnce(MealyMachine<S, String, T, String> hypothesis, AdmissibleWordDecoder decoder) {
        final AdmissibleWordDecoder.Cursor cursor = decoder.cursor(Integer.MAX_VALUE);
        final WordBuilder<String> output = new WordBuilder<>();
        S state = hypothesis.getInitialState();
        sul.pre();
        try {
            do {
                final List<String> enabled = cursor.eligible();
                if (enabled.isEmpty()) {
                    return null;
                }
                steps++;
                final String input = enabled.get(random.nextInt(enabled.size()));
                cursor.append(input);
                final String observed = sul.step(input);
                output.append(observed);
                final T transition = hypothesis.getTransition(state, input);
                // The hypothesis may be partial
                if (transition == null || !Objects.equals(observed, hypothesis.getTransitionOutput(transition))) {
                    final DefaultQuery<String, Word<String>> cex = new DefaultQuery<>(cursor.word());
                    cex.answer(output.toWord());
                    return cex;
                }
                state = hypothesis.getSuccessor(transition);
            } while (steps < maxSteps && random.nextDouble() >= restartProbability);
            return null;
        } finally {
            sul.post();
        }
    }
}
