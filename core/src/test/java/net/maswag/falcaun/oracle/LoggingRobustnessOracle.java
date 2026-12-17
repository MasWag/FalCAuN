package net.maswag.falcaun.oracle;

import de.learnlib.query.DefaultQuery;
import de.learnlib.query.Query;
import net.automatalib.alphabet.impl.Alphabets;
import net.automatalib.word.Word;

import java.util.Collection;
import java.util.List;

/**
 * A wrapper of a {@link RobustnessOracle} logging the scores consumed by an equivalence oracle in their logical order.
 * <p>
 * The log is the reference for the tests of the reported observations: it is made only from what the equivalence oracle
 * receives. The requests that fail are not logged.
 */
public final class LoggingRobustnessOracle extends RobustnessOracle {
    /**
     * A score received by the equivalence oracle.
     *
     * @param requested  the input word of the query
     * @param executed   the inputs with a genuine output
     * @param robustness the score
     */
    public record Consumed(Word<String> requested, Word<String> executed, double robustness) {
    }

    private final RobustnessOracle delegate;
    private final List<Consumed> log;

    public LoggingRobustnessOracle(RobustnessOracle delegate, List<Consumed> log) {
        super(null, delegate.getCostFunc(), Alphabets.singleton("unused"));
        this.delegate = delegate;
        this.log = log;
    }

    @Override
    double processQueryWithCost(Query<String, Word<String>> query) {
        double robustness = delegate.processQueryWithCost(query);
        Word<String> output = ((DefaultQuery<String, Word<String>>) query).getOutput();
        log.add(new Consumed(query.getInput(), query.getInput().prefix(NumericMembershipOracle.executedLength(output.asList())), robustness));
        return robustness;
    }

    @Override
    Evaluation evaluate(Query<String, Word<String>> query) {
        throw new UnsupportedOperationException("The equivalence oracles use processQueryWithCost");
    }

    @Override
    void prefetch(Collection<Word<String>> words) {
        delegate.prefetch(words);
    }

    @Override
    AdmissibleLanguage<String> getAdmissibleLanguage() {
        return delegate.getAdmissibleLanguage();
    }

    @Override
    int getParallelism() {
        return delegate.getParallelism();
    }

    @Override
    boolean requiresExecution(Word<String> input) {
        return delegate.requiresExecution(input);
    }

    @Override
    public int getEvaluateCount() {
        return delegate.getEvaluateCount();
    }
}
