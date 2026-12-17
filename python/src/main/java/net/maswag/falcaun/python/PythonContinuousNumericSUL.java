package net.maswag.falcaun.python;

import de.learnlib.exception.SULException;
import de.learnlib.sul.SUL;
import jep.JepException;
import net.automatalib.word.Word;
import net.maswag.falcaun.ContinuousNumericSUL;
import net.maswag.falcaun.PrefixExecution;
import net.maswag.falcaun.signal.ExtendedIOSignalPiece;
import net.maswag.falcaun.signal.IOContinuousSignal;
import net.maswag.falcaun.signal.IOSignalPiece;
import net.maswag.falcaun.signal.Signal;
import net.maswag.falcaun.signal.ValueWithTime;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;

import java.io.Closeable;
import java.util.ArrayList;
import java.util.List;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Collectors;
import java.util.stream.Stream;


public class PythonContinuousNumericSUL implements ContinuousNumericSUL, Closeable {
    /**
     * The signal step of the input signal.
     */
    protected final Double signalStep;

    /**
     * Use raw types because Class objects do not support generic type parameters.
     */
    @SuppressWarnings("rawtypes")
    protected final PythonModel<List<Double>, ArrayList> model;
    protected Signal inputSignal = null;
    /**
     * The index of the step of the first observation in the current step-wise execution, or null before it.
     */
    @Nullable
    private Integer firstStep = null;

    /**
     * The number of the executions of this SUL and its forks.
     */
    private final AtomicInteger executionCount;

    /**
     * @param initScript The Python script to initialize the model. It defines a
     *                   class SUL with methods pre(), post(), step(I inputSignal)
     *                   -> O, and close().
     * @throws JepException If there is an error initializing the Python interpreter
     *                      or running the script.
     */
    @SuppressWarnings("rawtypes")
    public PythonContinuousNumericSUL(String initScript, Double signalStep)
            throws JepException {
        this.model = new PythonModel<List<Double>, ArrayList>(initScript, ArrayList.class);
        this.signalStep = signalStep;
        this.executionCount = new AtomicInteger();
    }

    /**
     * Constructs a fork with a fork of the Python model, sharing the counters with the original SUL.
     */
    @SuppressWarnings("rawtypes")
    private PythonContinuousNumericSUL(PythonModel<List<Double>, ArrayList> model, Double signalStep, AtomicInteger executionCount) {
        this.model = model;
        this.signalStep = signalStep;
        this.executionCount = executionCount;
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public int getExecutionCount() {
        return executionCount.get();
    }

    /**
     * The current time of the simulation
     */
    public double getCurrentTime() {
        return inputSignal.duration();
    }

    /**
     * {@inheritDoc}
     * <p>
     * The SUL can be forked if the Python SUL declares it by {@code can_fork()} (see {@link PythonModel#canFork()}).
     */
    @Override
    public boolean canFork() {
        return this.model.canFork();
    }

    /**
     * {@inheritDoc}
     * <p>
     * The SUL can terminate early if the Python SUL has a method {@code is_terminated()} (see
     * {@link PythonModel#isTerminated()}).
     */
    @Override
    public boolean canTerminateEarly() {
        return this.model.canTerminateEarly();
    }

    /**
     * {@inheritDoc}
     *
     * @throws SULException if {@code is_terminated()} of the Python SUL fails
     */
    @Override
    public boolean isTerminated() throws SULException {
        try {
            return this.model.isTerminated();
        } catch (JepException e) {
            throw new SULException(e);
        }
    }

    /**
     * Clear the executionCount and the time measure.
     */
    @Override
    public void clear() {
        this.model.getSimulationTime().reset();
        executionCount.set(0);
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public void pre() {
        inputSignal = new Signal(signalStep);
        firstStep = null;
        this.model.pre();
        executionCount.incrementAndGet();
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public void post() {
        this.model.post();
    }

    /**
     * Try to convert a raw {@link ArrayList} returned by Jep to 2D list {@code List<List<Double>>}
     * and construct a {@link ValueWithTime} object.
     *
     * @param ary The raw list returned by Jep.
     *            It is a 2D list where the first column is the timestamp and the
     *            rest columns are the output values.
     * @return A {@link ValueWithTime} object that contains the timestamps and the output
     *         values.
     * @throws IllegalStateException if the shape of the array is unexpected.
     */
    private ValueWithTime<List<Double>> constructValueWithTime(@Nullable @SuppressWarnings("rawtypes") ArrayList<?> ary) {
        if (ary == null) {
            throw new IllegalArgumentException("The Python SUL returned no observations.");
        }
        // Convert the raw list to a typed list with runtime type checking
        List<List<Double>> data = ary.stream().map(e1 -> {
                Stream<?> s = List.class.cast(e1).stream();
                return s.map(e2 -> Double.class.cast(e2)).collect(Collectors.toList());
            }).collect(Collectors.toList());

        var length1 = data.size();
        if (length1 == 0) {
            throw new IllegalArgumentException("Input data is empty.");
        }
        var length2 = data.get(0).size();
        if (length2 < 2) {
            throw new IllegalArgumentException("Each row must contain at least a timestamp and one output value.");
        }

        var timestamps = new ArrayList<Double>();
        var result = new ArrayList<List<Double>>();
        for (int i = 0; i < length1; i++) {
            timestamps.add(data.get(i).get(0));
            result.add(data.get(i).subList(1, length2));
        }
        return new ValueWithTime<List<Double>>(timestamps, result);
    }

    /**
     * Make one step on the SUL in Python.
     * The step function in Python must return a 2D NumPy array
     * whose first column is the timestamp and whose remaining columns are the output values.
     * It may have all the observations from the beginning or only the new ones.
     * The output is the last observation of the step, as in {@link #execute(Word)}.
     *
     * @param inputSignal The input signal to the SUL
     * @return output of SUL
     *
     * @throws SULException
     *         if the input symbol cannot be executed on the SUL
     * @throws IllegalArgumentException
     *         if the SUL returned no observations of the step
     */
    @Nullable
    @Override
    public ExtendedIOSignalPiece<List<Double>> step(@Nullable List<Double> inputSignal) 
            throws SULException {
        if (inputSignal == null) {
            return null;
        }
        final List<List<Double>> observations;
        try {
            observations = observeStep(inputSignal).getValues();
        } catch (JepException e) {
            throw new SULException(e);
        }
        return new ExtendedIOSignalPiece<>(inputSignal, observations.get(observations.size() - 1), observations);
    }

    /**
     * Executes one step and returns its observations. The Python SUL may return all the observations from the beginning
     * or only the new ones.
     *
     * @throws IllegalArgumentException if the SUL returned no observations of the step
     */
    private ValueWithTime<List<Double>> observeStep(List<Double> input) throws JepException {
        this.inputSignal.add(input);
        final ValueWithTime<List<Double>> values = constructValueWithTime(this.model.step(input));
        // Use the same steps as IOContinuousSignal, which start from the step of the first observation
        if (firstStep == null) {
            firstStep = ValueWithTime.stepIndex(values.getTimestamps().get(0), this.signalStep);
        }
        final ValueWithTime<List<Double>> observations =
                values.valuesInStep(firstStep + this.inputSignal.size() - 1, this.signalStep);
        if (observations.isEmpty()) {
            throw new IllegalArgumentException("The Python SUL returned no observations of the last input.");
        }
        return observations;
    }

    /**
     * The result of {@link #executeStepwise(Word, boolean)}.
     */
    private record StepwiseExecution(IOContinuousSignal<List<Double>> signal, boolean terminated) {
    }

    /**
     * Executes the inputs by {@code step}.
     *
     * @param untilTermination whether to stop if the system terminates before all the inputs are executed
     */
    private StepwiseExecution executeStepwise(Word<List<Double>> inputSignal, boolean untilTermination) throws ExecutionException {
        final List<Double> timestamps = new ArrayList<>();
        final List<List<Double>> values = new ArrayList<>();
        int executed = 0;
        boolean terminated = false;

        pre();
        try {
            while (!terminated && executed < inputSignal.size()) {
                final ValueWithTime<List<Double>> observations = observeStep(inputSignal.getSymbol(executed));
                timestamps.addAll(observations.getTimestamps());
                values.addAll(observations.getValues());
                executed++;
                terminated = untilTermination && this.model.isTerminated();
            }
        } catch (JepException exc) {
            throw new ExecutionException(exc);
        } finally {
            post();
        }
        return new StepwiseExecution(constructSignal(inputSignal.prefix(executed), new ValueWithTime<>(timestamps, values)), terminated);
    }

    /**
     * Run all steps of the Python model by feeding {@code inputSignal}.
     * <p>
     * If the Python model has an {@code exec} method, it is used for the batch execution.
     * Otherwise, {@code step} is called for each input. In both cases, {@code post} is called after the execution,
     * even if the execution fails.
     *
     * @param inputSignal The input signal
     * @return The output signal. The size is same as the input.
     */
    @Override
    public IOContinuousSignal<List<Double>> execute(@Nonnull Word<List<Double>> inputSignal)
            throws InterruptedException, ExecutionException {
        // Use exec() if it is available in the model for batch processing.
        // Otherwise, use step() for each input signal.
        if (!this.model.hasExec()) {
            return executeStepwise(inputSignal, false).signal();
        }
        final ArrayList<?> ret;
        pre();
        try {
            this.inputSignal.addAll(inputSignal);
            ret = this.model.exec(inputSignal.asList());
        } catch (JepException exc) {
            throw new ExecutionException(exc);
        } finally {
            post();
        }
        return constructSignal(inputSignal, constructValueWithTime(ret));
    }

    /**
     * {@inheritDoc}
     * <p>
     * If the Python model has an {@code is_terminated} method, the inputs are executed by {@code step} even if the model
     * has an {@code exec} method, because {@code exec} does not tell how many inputs were executed. Each step
     * must have at least one observation, which does not have to be at the end of the step. The empty word is
     * not executed.
     */
    @Override
    public PrefixExecution executePrefix(@Nonnull Word<List<Double>> inputSignal)
            throws InterruptedException, ExecutionException {
        if (inputSignal.isEmpty()) {
            return new PrefixExecution(new IOContinuousSignal<>(Word.epsilon(), Word.epsilon(), new ValueWithTime<>(), this.signalStep), false);
        }
        if (!canTerminateEarly()) {
            return new PrefixExecution(execute(inputSignal), false);
        }
        final StepwiseExecution execution = executeStepwise(inputSignal, true);
        return new PrefixExecution(execution.signal(), execution.terminated());
    }

    /**
     * Constructs the input/output signal of an execution.
     *
     * @param inputSignal the executed inputs
     * @param values      the observations of the inputs
     * @throws IllegalArgumentException if the observations are not consistent with the inputs, e.g., if the system
     *                                  terminated without any observation of the last input
     */
    private IOContinuousSignal<List<Double>> constructSignal(Word<List<Double>> inputSignal, ValueWithTime<List<Double>> values) {
        return new IOContinuousSignal<>(inputSignal, Word.fromList(values.sample(inputSignal.size(), this.signalStep)),
                values, this.signalStep);
    }

    /**
     * {@inheritDoc}
     */
    @Nonnull
    @Override
    public SUL<List<Double>, IOSignalPiece<List<Double>>> fork() throws UnsupportedOperationException {
        if (!canFork()) {
            throw new UnsupportedOperationException("The Python SUL does not declare can_fork()");
        }
        return new PythonContinuousNumericSUL(this.model.fork(), this.signalStep, this.executionCount);
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public void close() {
        this.model.close();
    }

    /**
     * {@inheritDoc}
     */
    public double getSimulationTimeSecond() {
        return this.model.getSimulationTime().getSecond();
    }

}
