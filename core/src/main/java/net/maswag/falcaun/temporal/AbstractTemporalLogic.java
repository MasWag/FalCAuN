package net.maswag.falcaun.temporal;

import lombok.Getter;
import net.maswag.falcaun.temporal.TemporalLogic.IOType;

import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.stream.Collectors;

/**
 * Abstract base class for temporal logic formulas.
 *
 * This class provides a framework for implementing temporal logic formulas, which can be used to specify properties of system behavior over time.
 *
 * @param <I> The type of the input at each step.
 * @author Masaki Waga {@literal <masakiwaga@gmail.com>}
 */
public abstract class AbstractTemporalLogic<I> implements TemporalLogic<I> {
    /**
     * Default constructor for AbstractTemporalLogic.
     * Initializes a new instance with default values. Subclasses should call this constructor
     * and then set appropriate values for their specific implementation.
     */
    protected AbstractTemporalLogic() {
        // Default constructor
    }
    /**
     * Indicates whether the formula is non-temporal.
     */
    @Getter
    protected boolean nonTemporal;
    
    /**
     * Indicates whether the formula has been initialized.
     */
    @Getter
    boolean initialized = false;
    
    /**
     * A set of atomic propositions such that the formula is satisfied if and only if one of these propositions is satisfied.
     * This field is null for temporal formulas.
     */
    protected Set<String> satisfyingAtomicPropositions;
    
    /**
     * The type of input/output (I/O) that the formula is concerned with, either {@link IOType#INPUT} or {@link IOType#OUTPUT}.
     */
    @Getter
    IOType iOType;

    /**
     * {@inheritDoc}
     *
     * <p>Formulas are equal if and only if they have the same {@link #structuralKind()} and equal
     * {@link #structuralFields()}. This is syntactic equality, not logical equivalence: e.g., {@code p && q} and
     * {@code q && p} are different. The STL/LTL-specific subclasses do not take part in equality, e.g., a generic
     * {@link TemporalGlobally} equals an {@code STLGlobally} with an equal operand. Derived state, caches, and the
     * abstraction configuration (e.g., the mappers of {@link STLAbstractAtomic}) are ignored, so a cache depending on
     * the configuration must include it in its key separately.</p>
     */
    @Override
    public final boolean equals(Object o) {
        if (this == o) return true;
        if (!(o instanceof AbstractTemporalLogic)) return false;
        AbstractTemporalLogic<?> that = (AbstractTemporalLogic<?>) o;

        return this.structuralKind() == that.structuralKind()
                && this.structuralFields().equals(that.structuralFields());
    }

    /**
     * {@inheritDoc}
     *
     * <p>The hash code is deterministic across executions.</p>
     */
    @Override
    public final int hashCode() {
        return 31 * this.structuralKind().getName().hashCode() + this.structuralFields().hashCode();
    }

    /**
     * Returns the class representing the operator of this formula, shared by its STL/LTL-specific subclasses.
     *
     * @return the class representing the operator of this formula, e.g., {@code TemporalGlobally.class}
     */
    protected abstract Class<?> structuralKind();

    /**
     * Returns the syntactic fields of this formula, e.g., the operands and the bounds of a bounded temporal operator.
     * Derived state, caches, and the abstraction configuration must not be included. Each element must have a
     * deterministic hash code, e.g., an enum constant must be represented by its {@link Enum#name()}.
     *
     * @return the syntactic fields of this formula in a fixed order
     */
    protected abstract List<Object> structuralFields();

    /**
     * Wraps the given string with parentheses.
     *
     * @param s the string to wrap
     * @return {@code "( " + s + " )"}
     */
    static String parenthesize(String s) {
        return "( " + s + " )";
    }

    /**
     * Constructs an abstract string representation of the formula using the strings of atomic propositions.
     *
     * This method is meaningful only for non-temporal formulas that contain constraints on either inputs or outputs.
     *
     * @return The abstract string representation of the formula.
     * @throws IllegalStateException If the formula is not initialized when this method is called.
     */
    protected String makeAbstractStringWithAtomicStrings() {
        return makeAbstractStringWithAtomicStrings(Optional.empty());
    }

    protected String makeAbstractStringWithAtomicStrings(Optional<Map<String, String>> mapper) {
        if (!this.isInitialized()) {
            throw new IllegalStateException("The formula is not initialized but the abstract string is requested.");
        }
        if (this.satisfyingAtomicPropositions == null) {
            constructSatisfyingAtomicPropositions();
        }
        if (this.iOType == IOType.INPUT)
            return this.satisfyingAtomicPropositions.stream().map(
                    s -> "( input == \"" + s + "\" )").collect(Collectors.joining(" || "));
        else {
            Set<String> mappedSatisfyingAtomicPropositions;
            if (mapper.isPresent()){
                mappedSatisfyingAtomicPropositions = satisfyingAtomicPropositions.stream().map(ap -> mapper.get().get(ap)).collect(Collectors.toCollection(LinkedHashSet::new));
            } else {
                mappedSatisfyingAtomicPropositions = satisfyingAtomicPropositions;
            }
            return mappedSatisfyingAtomicPropositions.stream().map(s -> "( output == \"" + s + "\" )").collect(Collectors.joining(" || "));
        }
    }

    /**
     * Returns the set of atomic propositions such that the formula is satisfied if and only if one of these propositions is satisfied.
     *
     * For temporal formulas, this method returns {@code null} because no such set exists.
     *
     * @return The set of satisfying atomic propositions, or {@code null} if the formula is temporal.
     */
    @Override
    public Set<String> getSatisfyingAtomicPropositions() {
        if (this.isNonTemporal() && satisfyingAtomicPropositions == null) {
            constructSatisfyingAtomicPropositions();
        }
        return satisfyingAtomicPropositions;
    }
}
