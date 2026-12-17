package net.maswag.falcaun;

import de.learnlib.sul.SUL;
import lombok.Getter;
import net.automatalib.alphabet.Alphabet;
import net.automatalib.automaton.fsa.impl.CompactDFA;
import net.automatalib.automaton.transducer.impl.CompactMealy;
import net.automatalib.word.Word;
import net.maswag.falcaun.abstraction.SignalDiscretizer;
import net.maswag.falcaun.signal.IOSignalPiece;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.function.DoubleFunction;

/**
 * A forkable numeric SUL simulating a partial Mealy machine. The i-th symbol of the alphabet is given as the number i.
 * <p>
 * An execution of an undefined transition or after the termination is recorded in {@link #getViolations()} and makes the
 * execution fail. The forks share the records with the original SUL.
 */
public class PartialMealySUL implements NumericSUL {
    @Getter
    private final CompactMealy<String, Double> mealy;
    /**
     * The symbols by which the system terminates if their outputs are the given values.
     */
    private final Map<String, Double> terminating;
    private final Set<String> failing;
    @Getter
    private final List<Word<String>> executed;
    @Getter
    private final List<String> violations;
    private final AtomicInteger executionCount;
    private Integer state;
    private boolean terminated;
    private Word<String> current;

    /**
     * @param mealy       the simulated Mealy machine
     * @param terminating the system terminates by a symbol if its output is the associated value
     * @param failing     the symbols making the execution fail
     */
    public PartialMealySUL(CompactMealy<String, Double> mealy, Map<String, Double> terminating, Set<String> failing) {
        this(mealy, terminating, failing, Collections.synchronizedList(new ArrayList<>()),
                Collections.synchronizedList(new ArrayList<>()), new AtomicInteger());
    }

    private PartialMealySUL(CompactMealy<String, Double> mealy, Map<String, Double> terminating, Set<String> failing,
                            List<Word<String>> executed, List<String> violations, AtomicInteger executionCount) {
        this.mealy = mealy;
        this.terminating = terminating;
        this.failing = failing;
        this.executed = executed;
        this.violations = violations;
        this.executionCount = executionCount;
    }

    /**
     * Constructs a robot with the inputs {@code a} (grasp), {@code b} (place), and {@code c} (finish). It can place an
     * object only after grasping it, and can finish only without holding an object. No input is available after
     * finishing. The outputs are 1.0, 2.0, and 5.0, respectively.
     */
    public static CompactMealy<String, Double> robot(Alphabet<String> alphabet) {
        CompactMealy<String, Double> mealy = new CompactMealy<>(alphabet);
        int empty = mealy.addInitialState();
        int holding = mealy.addState();
        int finished = mealy.addState();
        mealy.addTransition(empty, "a", holding, 1.0);
        mealy.addTransition(holding, "b", empty, 2.0);
        mealy.addTransition(empty, "c", finished, 5.0);
        return mealy;
    }

    /**
     * Returns the DFA recognizing the input words defined in a partial Mealy machine.
     *
     * @param complete if true, the DFA is complete with a rejecting sink state
     */
    public static CompactDFA<String> domain(CompactMealy<String, ?> mealy, boolean complete) {
        Alphabet<String> alphabet = mealy.getInputAlphabet();
        CompactDFA<String> dfa = new CompactDFA<>(alphabet);
        mealy.getStates().forEach(s -> dfa.addState(true));
        dfa.setInitial(mealy.getInitialState(), true);
        Integer sink = complete ? dfa.addState(false) : null;
        for (Integer s : dfa.getStates()) {
            for (String input : alphabet) {
                Integer successor = s.equals(sink) ? null : mealy.getSuccessor(s, input);
                if (successor != null || complete) {
                    dfa.addTransition(s, input, successor == null ? sink : successor);
                }
            }
        }
        return dfa;
    }

    /**
     * Returns the abstract output of the totalized machine, i.e., the sink completion of the Mealy machine, computed
     * without executing this SUL.
     *
     * @param abstraction the abstraction of the outputs
     */
    public Word<String> totalizedOutput(Word<String> input, DoubleFunction<String> abstraction) {
        List<String> result = new ArrayList<>();
        Integer s = mealy.getInitialState();
        for (String symbol : input) {
            Double output = s == null ? null : mealy.getOutput(s, symbol);
            if (output == null) {
                s = null;
                result.add(SignalDiscretizer.UNDEFINED_OUTPUT);
            } else {
                result.add(abstraction.apply(output));
                s = output.equals(terminating.get(symbol)) ? null : mealy.getSuccessor(s, symbol);
            }
        }
        return Word.fromList(result);
    }

    @Override
    public void pre() {
        executionCount.incrementAndGet();
        state = mealy.getInitialState();
        terminated = false;
        current = Word.epsilon();
    }

    @Override
    public void post() {
        executed.add(current);
    }

    @Override
    public IOSignalPiece<List<Double>> step(List<Double> input) {
        String symbol = mealy.getInputAlphabet().getSymbol(input.get(0).intValue());
        current = current.append(symbol);
        if (failing.contains(symbol)) {
            throw new IllegalStateException("simulator error");
        }
        Double output = mealy.getOutput(state, symbol);
        if (terminated || output == null) {
            violations.add(current + (terminated ? " after the termination" : " is not available"));
            throw new IllegalStateException(violations.toString());
        }
        state = mealy.getSuccessor(state, symbol);
        terminated = output.equals(terminating.get(symbol));
        return new IOSignalPiece<>(input, List.of(output));
    }

    @Override
    public boolean canTerminateEarly() {
        return !terminating.isEmpty();
    }

    @Override
    public boolean isTerminated() {
        return terminated;
    }

    @Override
    public int getExecutionCount() {
        return executionCount.get();
    }

    @Override
    public double getSimulationTimeSecond() {
        return 0.0;
    }

    @Override
    public void clear() {
        executionCount.set(0);
    }

    @Override
    public boolean canFork() {
        return true;
    }

    @Override
    public SUL<List<Double>, IOSignalPiece<List<Double>>> fork() {
        return new PartialMealySUL(mealy, terminating, failing, executed, violations, executionCount);
    }

    @Override
    public void close() {
        // There is no resource to release
    }
}
