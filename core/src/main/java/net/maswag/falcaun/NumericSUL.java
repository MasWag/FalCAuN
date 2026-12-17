package net.maswag.falcaun;

import de.learnlib.sul.SUL;
import net.automatalib.word.Word;
import net.maswag.falcaun.signal.IODiscreteSignal;
import net.maswag.falcaun.signal.IOSignal;
import net.maswag.falcaun.signal.IOSignalPiece;

import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.ExecutionException;

/**
 * A {@link SUL} with numerical inputs and outputs.
 * <p>
 * In addition to the step-wise execution defined by {@link SUL}, this interface supports
 * full-word execution through {@link #execute(Word)}.
 * <p>
 * If {@link #canFork()} returns {@code true}, {@link #fork()} must return a {@code NumericSUL}. Each fork is used by a
 * single thread at a time and closed on that thread.
 *
 * @see net.maswag.falcaun.oracle.NumericMembershipOracle#setParallelism(int)
 * @author Masaki Waga {@literal <masakiwaga@gmail.com>}
 */
public interface NumericSUL extends SUL<List<Double>, IOSignalPiece<List<Double>>>, AutoCloseable {
    /**
     * Executes an input word from the initial state and returns its input/output signal.
     * <p>
     * The default implementation calls {@link #pre()}, executes each input using {@link #step(Object)},
     * and calls {@link #post()} in a {@code finally} block. Thus, {@code post()} is called even if
     * a step fails, provided {@code pre()} completed successfully.
     * <p>
     * Implementations may override this method for backend-specific batch execution without individually
     * calling {@code pre()}, {@code step()}, or {@code post()}.
     * <p>
     * Batch execution must not be interleaved with an active step-wise execution session.
     *
     * @param inputSignal the input word
     * @return the corresponding input/output signal, with one output per input symbol
     */
    default IOSignal<List<Double>> execute(Word<List<Double>> inputSignal) throws InterruptedException, ExecutionException {
        List<List<Double>> outputs = new ArrayList<>();
        this.pre();
        try {
            for (List<Double> input : inputSignal) {
                outputs.add(this.step(input).getOutputSignal());
            }
        } finally {
            this.post();
        }
        assert inputSignal.size() == outputs.size();
        return new IODiscreteSignal<>(inputSignal, Word.fromList(outputs));
    }

    /**
     * Returns whether the system can terminate before all the given inputs are executed, e.g., because it fails to
     * complete an instruction. If this is {@code true}, {@link #isTerminated()} must be implemented.
     * <p>
     * This is a static property of the SUL, shared by its forks. The default implementation returns {@code false}.
     */
    default boolean canTerminateEarly() {
        return false;
    }

    /**
     * Returns whether the system terminated in the current step-wise execution session, i.e., {@link #step(Object)}
     * must not be called any more until the next session. The output of the last step is still a genuine observation.
     * <p>
     * A termination is a behavior of the system. A failure of the execution, e.g., an error of the simulator, must be
     * reported by an exception.
     */
    default boolean isTerminated() {
        return false;
    }

    /**
     * Executes an input word from the initial state until all the inputs are executed or the system terminates.
     * <p>
     * If the SUL cannot terminate early ({@link #canTerminateEarly()}), the default implementation is the same as
     * {@link #execute(Word)}. Otherwise, the inputs are executed using {@link #step(Object)} until
     * {@link #isTerminated()} holds. Unlike this method, {@link #execute(Word)} does not check the termination.
     *
     * @param inputSignal the input word
     * @return the input/output signal of the executed inputs. At least one input is executed unless
     * {@code inputSignal} is empty.
     */
    default PrefixExecution executePrefix(Word<List<Double>> inputSignal) throws InterruptedException, ExecutionException {
        if (!canTerminateEarly()) {
            return new PrefixExecution(this.execute(inputSignal), false);
        }
        List<List<Double>> outputs = new ArrayList<>();
        boolean terminated = false;
        this.pre();
        try {
            while (!terminated && outputs.size() < inputSignal.size()) {
                outputs.add(this.step(inputSignal.getSymbol(outputs.size())).getOutputSignal());
                terminated = this.isTerminated();
            }
        } finally {
            this.post();
        }
        return new PrefixExecution(new IODiscreteSignal<>(inputSignal.prefix(outputs.size()), Word.fromList(outputs)), terminated);
    }

    /**
     * Returns the number of the executions of the SUL.
     * <p>
     * What is counted as an execution is backend specific. Typically, it is the number of the sessions, i.e.,
     * the calls of {@link #pre()} or {@link #execute(Word)}. The executions of the forks of this SUL are included.
     */
    int getExecutionCount();

    /**
     * Returns the execution time for the simulations. The execution time of the forks of this SUL is included.
     */
    double getSimulationTimeSecond();

    /**
     * Clear the counter and the time measure.
     */
    void clear();

    /** {@inheritDoc} */
    default void pre() {
        // do nothing
    }

    /** {@inheritDoc} */
    default void post() {
        // do nothing
    }
}
