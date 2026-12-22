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
    private final List<String> letters;
    private final double scale;

    /**
     * Uses consecutive letters starting at {@code a} for up to 26 categories.
     * Larger alphabets use {@code cmd} followed by a zero-based index padded to
     * the width of the largest index, e.g. {@code cmd00} through {@code cmd30}.
     *
     * @param size number of categories, from 1 to 65,439
     * @param scale value of the selected coordinate
     * @throws IllegalArgumentException if size is outside this range or scale is nonpositive or nonfinite
     */
    public OneHotInputMapper(int size, double scale) {
        if (size <= 0 || size > Character.MAX_VALUE - 'a' + 1) {
            throw new IllegalArgumentException("Invalid one-hot alphabet size: " + size);
        }
        if (scale <= 0 || !Double.isFinite(scale)) {
            throw new IllegalArgumentException("Scale must be positive and finite");
        }
        List<String> names = new ArrayList<>(size);
        int width = Integer.toString(size - 1).length();
        for (int i = 0; i < size; i++) {
            if (size <= 26) {
                names.add(String.valueOf((char) ('a' + i)));
            } else {
                String digits = Integer.toString(i);
                names.add("cmd" + "0".repeat(width - digits.length()) + digits);
            }
        }
        letters = List.copyOf(names);
        this.scale = scale;
    }

    @Override
    public List<Double> mapInput(String input) {
        if (input == null) {
            return null;
        }
        // Fixed-width names sort in coordinate order.
        int index = Collections.binarySearch(letters, input);
        if (index < 0) {
            return null;
        }
        List<Double> vector = new ArrayList<>(Collections.nCopies(letters.size(), 0.0));
        vector.set(index, scale);
        return List.copyOf(vector);
    }

    @Override
    public Alphabet<String> constructAbstractAlphabet() {
        return new GrowingMapAlphabet<>(letters);
    }

    @Override
    public int getDimension() {
        return letters.size();
    }

    /**
     * {@inheritDoc}
     * @throws NoSuchElementException if EQ or NE compares against a value that
     *         never occurs at this coordinate. A singleton alphabet has no zero entries.
     */
    @Override
    public Set<String> getSatisfyingInputs(int index, Operation operation, double threshold) {
        Objects.checkIndex(index, letters.size());
        boolean available = threshold == scale || (letters.size() > 1 && threshold == 0.0);
        if ((operation == Operation.EQ || operation == Operation.NE) && !available) {
            throw new NoSuchElementException("No input value equal to " + threshold);
        }
        Set<String> result = new HashSet<>();
        for (int i = 0; i < letters.size(); i++) {
            double value = i == index ? scale : 0.0;
            boolean matches = switch (operation) {
                case EQ -> value == threshold;
                case NE -> value != threshold;
                case LE -> value <= threshold;
                case GT -> value > threshold;
            };
            if (matches) {
                result.add(letters.get(i));
            }
        }
        return result;
    }
}
