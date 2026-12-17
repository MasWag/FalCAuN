package net.maswag.falcaun;

import net.automatalib.word.Word;
import net.maswag.falcaun.signal.ExtendedIOSignalPiece;
import net.maswag.falcaun.signal.IOContinuousSignal;

import java.util.List;
import java.util.concurrent.ExecutionException;

/**
 * Continuous-time systems under learning with numerical I/O.
 */
public interface ContinuousNumericSUL extends NumericSUL {
    /**
     * Execute the SUL by feeding single step input.
     *
     * @param inputSignal the input signal at one time step
     * @return the output signal at one time step with the previous output signals
     */
    @Override
    ExtendedIOSignalPiece<List<Double>> step(List<Double> inputSignal);

    @Override
    IOContinuousSignal<List<Double>> execute(Word<List<Double>> inputSignal) throws InterruptedException, ExecutionException;

    /**
     * {@inheritDoc}
     * <p>
     * A continuous-time SUL that can terminate early must override this method to return an {@link IOContinuousSignal},
     * because the timestamps of the observations are not available from {@link #step(List)}.
     *
     * @throws UnsupportedOperationException if the SUL can terminate early but does not override this method
     */
    @Override
    default PrefixExecution executePrefix(Word<List<Double>> inputSignal) throws InterruptedException, ExecutionException {
        if (canTerminateEarly()) {
            throw new UnsupportedOperationException("A continuous-time SUL that can terminate early must override executePrefix");
        }
        return new PrefixExecution(this.execute(inputSignal), false);
    }
}
