package net.maswag.falcaun.abstraction;

import java.util.List;
import java.util.Set;

import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.GrowingMapAlphabet;
import net.maswag.falcaun.temporal.STLAbstractAtomic.Operation;

/**
 * A finite alphabet of input letters and their numerical concretizations.
 * A letter is a whole string. Its length need not equal the numerical dimension.
 * Implementations should be immutable.
 * <pre>{@code
 * InputMapper mapper = new ProductInputMapper(List.of(
 *     new ScalarInputMapper(0.0, 1.0),
 *     new ScalarInputMapper(10.0, 20.0, 30.0)));
 * // mapper.mapInput("bc") returns [1.0, 30.0]
 * }</pre>
 */
public interface InputMapper {
    /** Returns the numerical vector for a letter, or null for null or unknown letters. */
    List<Double> mapInput(String input);

    /** Returns a fresh alphabet of all input letters. */
    Alphabet<String> constructAbstractAlphabet();

    /** Returns the alphabet of numerical vectors represented by the input letters. */
    default Alphabet<List<Double>> constructConcreteAlphabet() {
        return new GrowingMapAlphabet<>(constructAbstractAlphabet().stream().map(this::mapInput).toList());
    }

    /** Returns the number of numerical coordinates per vector. */
    int getDimension();

    /** Returns the complete letters satisfying input(index) op threshold, indexed from zero. */
    Set<String> getSatisfyingInputs(int index, Operation operation, double threshold);
}
