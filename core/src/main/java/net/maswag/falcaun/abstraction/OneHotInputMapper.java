package net.maswag.falcaun.abstraction;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.NoSuchElementException;
import java.util.Objects;
import java.util.Set;

import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.GrowingMapAlphabet;
import net.maswag.falcaun.temporal.STLAbstractAtomic.Operation;

/**
 * Encodes categorical inputs as scaled one-hot vectors. The i-th letter maps to
 * M times the i-th standard basis vector, where M is the scale.
 * This induces a discrete metric under the infinity norm: the distance is zero
 * for identical letters and M for any two distinct letters.
 */
public final class OneHotInputMapper implements InputMapper {
    private final int size;
    private final double scale;

    /**
     * Assigns consecutive characters starting at 'a', one per numerical coordinate.
     *
     * @param size number of categories
     * @param scale value of the selected coordinate
     * @throws IllegalArgumentException if size is nonpositive or exceeds the available
     *         character range, or if scale is nonpositive or nonfinite
     */
    public OneHotInputMapper(int size, double scale) {
        if (size <= 0 || size > Character.MAX_VALUE - 'a' + 1) {
            throw new IllegalArgumentException("Invalid one-hot alphabet size: " + size);
        }
        if (scale <= 0 || !Double.isFinite(scale)) {
            throw new IllegalArgumentException("Scale must be positive and finite");
        }
        this.size = size;
        this.scale = scale;
    }

    @Override
    public List<Double> mapInput(String input) {
        if (input == null || input.length() != 1) {
            return null;
        }
        int index = input.charAt(0) - 'a';
        if (index < 0 || index >= size) {
            return null;
        }
        List<Double> vector = new ArrayList<>(Collections.nCopies(size, 0.0));
        vector.set(index, scale);
        return List.copyOf(vector);
    }

    private String letter(int index) {
        return String.valueOf((char) ('a' + index));
    }

    @Override
    public Alphabet<String> constructAbstractAlphabet() {
        GrowingMapAlphabet<String> alphabet = new GrowingMapAlphabet<>();
        for (int i = 0; i < size; i++) {
            alphabet.addSymbol(letter(i));
        }
        return alphabet;
    }

    @Override
    public int getDimension() {
        return size;
    }

    /**
     * {@inheritDoc}
     * @throws NoSuchElementException if EQ or NE compares against a value that
     *         never occurs at this coordinate. A singleton alphabet has no zero entries.
     */
    @Override
    public Set<String> getSatisfyingInputs(int index, Operation operation, double threshold) {
        Objects.checkIndex(index, size);
        if ((operation == Operation.EQ || operation == Operation.NE)
                && threshold != scale && !(size > 1 && threshold == 0.0)) {
            throw new NoSuchElementException("No input value equal to " + threshold);
        }
        Set<String> result = new HashSet<>();
        for (int i = 0; i < size; i++) {
            double value = i == index ? scale : 0.0;
            boolean matches = switch (operation) {
                case EQ -> value == threshold;
                case NE -> value != threshold;
                case LE -> value <= threshold;
                case GT -> value > threshold;
            };
            if (matches) {
                result.add(letter(i));
            }
        }
        return result;
    }
}
