package net.maswag.falcaun;

import net.maswag.falcaun.signal.IOSignal;

import java.util.List;
import java.util.Objects;

/**
 * The result of {@link NumericSUL#executePrefix}.
 *
 * @param trace      the input/output signal of the executed inputs. Its input signal is the executed prefix of the
 *                   requested input word, including the input that caused the termination, if any. It has only genuine
 *                   observations of the system.
 * @param terminated whether the system terminated by the last input of {@code trace}, i.e., no further input can be
 *                   executed after it. It must be {@code true} if {@code trace} is shorter than the requested input word.
 */
public record PrefixExecution(IOSignal<List<Double>> trace, boolean terminated) {
    public PrefixExecution {
        Objects.requireNonNull(trace);
    }
}
