package net.maswag.falcaun.python;

import de.learnlib.exception.SULException;
import de.learnlib.sul.SUL;
import jep.JepException;
import net.automatalib.word.Word;
import net.automatalib.word.WordBuilder;
import net.maswag.falcaun.ContinuousNumericSUL;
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
    private ValueWithTime<List<Double>> constructValueWithTime(@SuppressWarnings("rawtypes") ArrayList<?> ary) {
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
     *
     * @param inputSignal The input signal to the SUL
     * @return output of SUL
     *
     * @throws SULException
     *         if the input symbol cannot be executed on the SUL
     */
    @Nullable
    @Override
    public ExtendedIOSignalPiece<List<Double>> step(@Nullable List<Double> inputSignal) 
            throws SULException {
        if (inputSignal == null) {
            return null;
        }
        this.inputSignal.add(inputSignal);

        ArrayList<?> ret;
        try {
            ret = this.model.step(inputSignal);
        } catch (JepException e) {
            throw new SULException(e);
        }

        var values = constructValueWithTime(ret);
        double endTime = getCurrentTime();
        return new ExtendedIOSignalPiece<>(inputSignal, values, endTime - this.signalStep, endTime);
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
        @SuppressWarnings("rawtypes")
        ArrayList<?> ret = null;

        pre();
        try {
            // Use exec() if it is available in the model for batch processing.
            // Otherwise, use step() for each input signal.
            if (this.model.hasExec()) {
                this.inputSignal.addAll(inputSignal);
                ret = this.model.exec(inputSignal.asList());
            } else {
                for (var e : inputSignal) {
                    this.inputSignal.add(e);
                    ret = this.model.step(e);
                }
            }
        } catch (JepException exc) {
            throw new ExecutionException(exc);
        } finally {
            post();
        }

        var values = constructValueWithTime(ret);

        WordBuilder<List<Double>> builder = new WordBuilder<>();
        for (int i = 0; i < inputSignal.size(); i++) {
            builder.add(values.at(i * this.signalStep));
        }
        return new IOContinuousSignal<>(inputSignal, builder.toWord(), values, this.signalStep);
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
