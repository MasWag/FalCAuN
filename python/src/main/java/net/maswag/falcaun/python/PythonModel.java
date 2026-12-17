package net.maswag.falcaun.python;

import jep.JepConfig;
import jep.JepException;
import jep.SharedInterpreter;
import jep.python.PyCallable;
import jep.python.PyObject;
import lombok.Getter;
import net.maswag.falcaun.TimeMeasure;

import java.util.ArrayList;
import java.util.List;
import java.util.NoSuchElementException;
import java.util.Optional;
import java.util.concurrent.atomic.AtomicInteger;

/**
 * A PythonModel class wraps a model implemented by python.
 * The model is expected to have methods {@code pre()}, {@code post()}, {@code step(I inputSignal) -> O}, and {@code close()}.
 * If the model has an {@code exec(List<I> inputSignals) -> List<O>} method,
 * NumericSUL can be used to execute a batch of input signals for optimization.
 * If the system can terminate before all the inputs are executed, the model has an {@code is_terminated() -> bool} method
 * (see {@link #isTerminated()}).
 * This class uses Jep library to interact with Python.
 * <p>
 * A {@link SharedInterpreter} can be used only by the thread that created it. Therefore, each thread using this
 * model has its own binding, i.e., an instance of the Python class {@code SUL} and its callable methods, in an
 * interpreter of the thread. The binding of a thread is created when the thread uses the model for the first time.
 * {@link #close()} closes only the binding of the calling thread.
 * <p>
 * A model and its forks ({@link #fork()}) share one interpreter in each thread, which runs the initialization script
 * once, but each of them has its own instance of the Python class {@code SUL}. Thus, a model and its forks are
 * independent of each other even in the same thread, if the instances of the Python SUL are independent of each
 * other. The Python SUL declares it by a method {@code can_fork()} returning {@code True} (see {@link #canFork()}).
 * The interpreter of a thread is closed when all the bindings in the thread are closed. Note that the
 * {@link SharedInterpreter}s share the imported modules and the global interpreter lock of Python. Thus, the parallel
 * execution of the forks is effective only if the Python SUL releases the global interpreter lock, e.g., by running
 * the simulation in another process or in native code.
 *
 * @param <I> Type of the input at each step
 * @param <O> Type of the output at each step
 */
public class PythonModel<I, O> {
    /**
     * The per-thread binding of the Python model.
     *
     * @param interpreter the interpreter of the thread
     * @param pre         the {@code pre} method of the Python SUL
     * @param post        the {@code post} method of the Python SUL
     * @param step        the {@code step} method of the Python SUL
     * @param close       the {@code close} method of the Python SUL
     * @param exec        the {@code exec} method of the Python SUL if it exists
     */
    private record Binding(SharedInterpreter interpreter, PyCallable pre, PyCallable post, PyCallable step,
                           PyCallable close, Optional<PyCallable> exec) {
    }

    /**
     * The interpreter of a thread shared by a model and its forks.
     */
    private static final class ThreadInterpreter {
        private final SharedInterpreter interpreter;
        /**
         * The number of the open bindings using this interpreter.
         */
        private int bindings = 0;

        private ThreadInterpreter(SharedInterpreter interpreter) {
            this.interpreter = interpreter;
        }
    }

    /**
     * The interpreter of each thread, shared by this model and its forks.
     */
    private final ThreadLocal<ThreadInterpreter> interpreters;

    /**
     * The binding of each thread. It is created lazily by {@link #binding()}.
     */
    private final ThreadLocal<Binding> bindings = new ThreadLocal<>();

    /**
     * The name of the Python variable holding the instance of this model in each interpreter.
     */
    private final String variable;

    /**
     * The number of the forks of the original model, shared by the forks to name their variables.
     */
    private final AtomicInteger forkCount;

    /**
     * Whether the Python SUL declares that it can be forked by {@code can_fork()}. It is evaluated once by the
     * constructor of the original model and shared by its forks, so that {@link #canFork()} does not create a binding
     * on the calling thread, e.g., on a worker thread forking the SUL.
     */
    private final boolean canFork;

    /**
     * Whether the Python SUL has a method {@code is_terminated()}. It is evaluated once as {@link #canFork}.
     */
    private final boolean canTerminateEarly;

    /**
     * The class object of the output signal produced by the step method.
     */
    private final Class<O> outputClass;

    /**
     * The filename of the Python script that implements the SUL model.
     */
    private final String initScript;

    /**
     * The simulation time of this model and its forks.
     */
    @Getter
    private final TimeMeasure simulationTime;

    static {
        // JepConfig must be set before creating any SharedInterpreters
        var config = new JepConfig().redirectStdout(System.out)
                                    .redirectStdErr(System.err)
        // Explicitly set the Python path to include the module in the same directory
        // for abstract_sul.py using kotlin examples
                                    .addIncludePaths("./");
        SharedInterpreter.setConfig(config);
    }

    /**
     * Constructs a Python interpreter with the given initialization script as a Python model.
     * The script should define a class {@code SUL} with methods {@code pre()}, {@code post()}, {@code step(I inputSignal) -> O}, and {@code close()}.
     * The binding for the current thread is created eagerly so that errors in the script are reported here.
     *
     * @param initScript The Python script to initialize the model.
     * @param outputClass The class object of the output signal produced by the step method.
     * @throws JepException If there is an error initializing the Python interpreter or running the script.
     */
    public PythonModel(String initScript, Class<O> outputClass) throws JepException {
        this.outputClass = outputClass;
        this.initScript = initScript;
        this.interpreters = new ThreadLocal<>();
        this.simulationTime = new TimeMeasure();
        this.forkCount = new AtomicInteger();
        this.variable = "sul";
        Binding binding = binding();
        final boolean declared;
        final boolean terminable;
        try {
            Object canForkObj = binding.interpreter().getValue(
                    "bool(" + variable + ".can_fork()) if hasattr(" + variable + ", 'can_fork') else False");
            declared = canForkObj instanceof Boolean value && value;
            Object hasIsTerminatedObj = binding.interpreter().getValue("callable(getattr(" + variable + ", 'is_terminated', None))");
            terminable = hasIsTerminatedObj instanceof Boolean value && value;
        } catch (RuntimeException e) {
            // Close the binding so that the interpreter of this thread does not leak
            try {
                close();
            } catch (RuntimeException cleanup) {
                e.addSuppressed(cleanup);
            }
            throw e;
        }
        this.canFork = declared;
        this.canTerminateEarly = terminable;
    }

    private PythonModel(String initScript, Class<O> outputClass, ThreadLocal<ThreadInterpreter> interpreters,
                        TimeMeasure simulationTime, AtomicInteger forkCount, String variable, boolean canFork,
                        boolean canTerminateEarly) {
        this.outputClass = outputClass;
        this.initScript = initScript;
        this.interpreters = interpreters;
        this.simulationTime = simulationTime;
        this.forkCount = forkCount;
        this.variable = variable;
        this.canFork = canFork;
        this.canTerminateEarly = canTerminateEarly;
    }

    /**
     * Returns a fork of this model, which has its own instance of the Python SUL in each thread. The fork shares the
     * interpreter of each thread and the simulation time with this model. Its bindings are created lazily, i.e., the
     * instance of the Python SUL is created by the thread using the fork.
     */
    public PythonModel<I, O> fork() {
        return new PythonModel<>(initScript, outputClass, interpreters, simulationTime, forkCount,
                "sul_fork_" + forkCount.incrementAndGet(), canFork, canTerminateEarly);
    }

    /**
     * Returns the binding of the current thread, creating it if necessary.
     */
    private Binding binding() {
        Binding current = bindings.get();
        if (current == null) {
            current = createBinding();
            bindings.set(current);
        }
        return current;
    }

    /**
     * Creates the binding for the current thread.
     * It runs the initialization script if the thread has no interpreter for this model and its forks yet, creates an
     * instance of the Python class {@code SUL}, e.g., {@literal sul = SUL()}, and binds the methods of the instance.
     * <p>
     * Note that the code under the {@literal if __name__ == "__main__":} branch in Python is also executed.
     */
    private Binding createBinding() {
        ThreadInterpreter threadInterpreter = interpreters.get();
        if (threadInterpreter == null) {
            SharedInterpreter interp;
            try {
                interp = new SharedInterpreter();
            } catch (JepException e) {
                throw new IllegalStateException("Failed to create a Python interpreter", e);
            }
            try {
                interp.runScript(initScript);
            } catch (RuntimeException e) {
                interp.close();
                throw e;
            }
            threadInterpreter = new ThreadInterpreter(interp);
            interpreters.set(threadInterpreter);
        }
        final SharedInterpreter interp = threadInterpreter.interpreter;
        try {
            interp.exec(variable + " = SUL()");

            var pysul = interp.getValue(variable, PyObject.class);
            Object hasExecObj = interp.getValue("hasattr(" + variable + ", 'exec')");
            Optional<PyCallable> exec = hasExecObj instanceof Boolean hasExec && hasExec
                    ? Optional.of(pysul.getAttr("exec", PyCallable.class))
                    : Optional.empty();
            Binding binding = new Binding(interp,
                    pysul.getAttr("pre", PyCallable.class),
                    pysul.getAttr("post", PyCallable.class),
                    pysul.getAttr("step", PyCallable.class),
                    pysul.getAttr("close", PyCallable.class),
                    exec);
            threadInterpreter.bindings++;
            return binding;
        } catch (RuntimeException e) {
            releaseInterpreter(threadInterpreter);
            throw e;
        }
    }

    /**
     * Closes the interpreter of the current thread if no binding uses it.
     */
    private void releaseInterpreter(ThreadInterpreter threadInterpreter) {
        if (threadInterpreter.bindings == 0) {
            threadInterpreter.interpreter.close();
            interpreters.remove();
        }
    }

    /**
     * Call the {@code pre} method of the Python SUL model.
     */
    public void pre() {
        binding().pre().call();
    }

    /**
     * Call the {@code post} method of the Python SUL model.
     */
    public void post() {
        binding().post().call();
    }

    /**
     * Call the {@code step} method of the Python SUL model.
     * For the given {@code outputClass}, it converts the output object produced by Python to type {@code O} using Jep.
     *
     * @throws JepException if an error occurs while calling the Python step method.
     */
    public O step(I inputSignal) throws JepException {
        PyCallable step = binding().step();
        simulationTime.start();
        try {
            return step.callAs(this.outputClass, inputSignal);
        } finally {
            simulationTime.stop();
        }
    }

    /**
     * Call the {@code close} method of the instance of the Python SUL of the current thread, and close the interpreter
     * of the current thread if neither this model nor its forks use it any more. The bindings of the other threads are
     * not closed because an interpreter can be closed only by its thread. The forks of this model are not closed.
     */
    public void close() {
        Binding current = bindings.get();
        if (current == null) {
            // This thread has never used the model
            return;
        }
        bindings.remove();
        ThreadInterpreter threadInterpreter = interpreters.get();
        try {
            current.close().call();
        } finally {
            try {
                current.interpreter().exec("del " + variable);
            } finally {
                threadInterpreter.bindings--;
                releaseInterpreter(threadInterpreter);
            }
        }
    }

    /**
     * Returns true if the Python SUL has a method {@code can_fork()} returning {@code True}, i.e., its instances are
     * independent of each other, whether they are created in the same thread or in different threads. This does not
     * create a binding on the calling thread.
     */
    public boolean canFork() {
        return canFork;
    }

    /**
     * Returns true if the Python SUL has a method {@code is_terminated()}. This does not create a binding on the calling
     * thread.
     */
    public boolean canTerminateEarly() {
        return canTerminateEarly;
    }

    /**
     * Call the {@code is_terminated} method of the Python SUL model if it exists. It returns whether the system
     * terminated since the last call of {@code pre}, i.e., {@code step} must not be called any more. It is called after
     * each {@code step}, whose output is still a genuine observation.
     *
     * @return the truth value returned by {@code is_terminated}, or false if the Python SUL does not have it
     * @throws JepException if an error occurs while calling the Python method.
     */
    public boolean isTerminated() throws JepException {
        // We evaluate the truth value in Python because it is not necessarily a Python bool, e.g., numpy.bool_
        return canTerminateEarly
                && binding().interpreter().getValue("bool(" + variable + ".is_terminated())", Boolean.class);
    }

    /**
     * Returns true if the Python SUL model has {@code exec} method.
     */
    public boolean hasExec() {
        return binding().exec().isPresent();
    }

    /**
     * Call the {@code exec} method of the Python SUL model.
     *
     * @throws NoSuchElementException if the Python SUL model does not have {@code exec} method.
     * @throws JepException if an error occurs while calling the Python step method.
     */
    @SuppressWarnings("rawtypes")
    public ArrayList exec(List<I> inputSignals) throws NoSuchElementException, JepException {
        PyCallable exec = binding().exec().orElseThrow();
        simulationTime.start();
        try {
            return exec.callAs(ArrayList.class, inputSignals);
        } finally {
            simulationTime.stop();
        }
    }
}
