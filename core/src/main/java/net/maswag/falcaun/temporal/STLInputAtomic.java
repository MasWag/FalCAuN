package net.maswag.falcaun.temporal;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.signal.IOSignal;

/**
 * This class represents an atomic formula in STL for input signals.
 * 
 * This class has the functions to construct the atomic propositions,
 * a set of alphabets representing the input signal,
 * from the atomic formula and its input mapper.
 * 
 * For example, let an atomic formula be {@literal input(0) > 1.0},
 * the 0-th input mapper be {@literal {a: 1.0, b: 2.0, c: 3.0}}, and
 * the set of alphabets of 1st input signal be {@literal {'x', 'y'}},
 * then the atomic propositions are {@literal {"bx", "by", "cx", "cy"}}.
 *
 * <p>
 * When the 0-th input mapper is {@literal {a: 1.0, b: 2.0, c: 3.0}},
 * <ul>
 * <li> Given {@literal input(0) <= 1.0}, the satisfying 0-th alphabets are {@literal {'a'}}.
 * <li> Given {@literal input(0) == 1.5}, {@code toAbstractString()} raises a {@link RuntimeException}.
 * </ul>
 * 
 * @author Masaki Waga {@literal <masakiwaga@gmail.com>}
 */
public class STLInputAtomic extends STLAbstractAtomic {
    private InputMapper inputMapper;

    /**
     * <p>Constructor for STLInputAtomic.</p>
     * Constructs an atomic proposition {@literal input(sigIndex) op comparator}.
     *
     * @param sigIndex   An index of input signals
     * @param op         The comparison operator {@link Operation}
     * @param comparator The value to compare against
     */
    public STLInputAtomic(int sigIndex, Operation op, double comparator) {
        super(sigIndex, op, comparator);
        iOType = IOType.INPUT;
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public Set<String> getAllAPs() {
        if (inputMapper == null) {
            return Collections.emptySet();
        }
        if (allAPs == null) {
            allAPs = new HashSet<>(inputMapper.constructAbstractAlphabet());
        }
        return allAPs;
    }

    @Override
    public void constructSatisfyingAtomicPropositions() {
        super.constructSatisfyingAtomicPropositions();
        if (satisfyingAtomicPropositions == null) {
            satisfyingAtomicPropositions = inputMapper.getSatisfyingInputs(sigIndex, op, comparator);
        }
    }

    void setInputMapper(InputMapper inputMapper) {
        this.inputMapper = inputMapper;
        allAPs = null;
        satisfyingAtomicPropositions = null;
        initialized = true;
    }

    @Override
    public RoSI getRoSI(IOSignal<List<Double>> signal) {
        return getRoSISingle(signal.getInputSignal());
    }

    @Override
    protected String getSignalName() {
        return "input";
    }

    @Override
    public STLCost toNnf(boolean negate){
        if (negate){
            return new TemporalNot.STLNot(this);
        } else {
            return this;
        }
    }

    @Override
    public STLCost toDisjunctiveForm(){
        return this;
    }

    @Override
    public List<TemporalLogic<List<Double>>> getAllConjunctions(){
        return new ArrayList<>();
    }
}
