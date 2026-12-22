package net.maswag.falcaun.abstraction;

import java.util.*;

import com.google.common.primitives.Doubles;
import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.GrowingMapAlphabet;
import net.maswag.falcaun.temporal.STLAbstractAtomic.Operation;

/**
 * Maps individual characters to values of one numerical input signal.
 * The abstract alphabet is ordered by ascending character, independent of the
 * source map's iteration order, so seeded searches see stable letter indices.
 */
public final class ScalarInputMapper implements InputMapper {
    private final Map<String, List<Double>> mappings = new LinkedHashMap<>();
    private final List<String> sortedLetters;
    private final List<Double> sortedValues;

    /** Assigns consecutive characters starting at 'a' to one or more values. */
    public ScalarInputMapper(double... values) {
        this('a', values);
    }

    /** Assigns consecutive characters starting at 'a' in list order. */
    public ScalarInputMapper(List<Double> values) {
        this('a', values);
    }

    /** Assigns consecutive characters starting at firstCharacter to one or more values. */
    public ScalarInputMapper(char firstCharacter, double... values) {
        this(firstCharacter, Doubles.asList(values));
    }

    /** Assigns consecutive characters starting at firstCharacter in list order. */
    public ScalarInputMapper(char firstCharacter, List<Double> values) {
        this(assignCharacters(firstCharacter, values));
    }

    private static Map<Character, Double> assignCharacters(char first, List<Double> values) {
        if (values.size() > Character.MAX_VALUE - first + 1) {
            throw new IllegalArgumentException("Too many values for consecutive characters");
        }
        Map<Character, Double> result = new LinkedHashMap<>();
        for (Double value : values) {
            result.put(first++, value);
        }
        return result;
    }

    /** Copies a nonempty mapping, preserving custom character assignments. */
    public ScalarInputMapper(Map<Character, Double> values) {
        if (values.isEmpty()) {
            throw new IllegalArgumentException("A scalar input alphabet cannot be empty");
        }
        new TreeMap<>(values).forEach((letter, value) -> mappings.put(letter.toString(), List.of(value)));
        sortedLetters = mappings.keySet().stream()
                .sorted(Comparator.comparing(letter -> mappings.get(letter).get(0))).toList();
        sortedValues = sortedLetters.stream().map(letter -> mappings.get(letter).get(0)).toList();
    }

    @Override
    public List<Double> mapInput(String input) {
        return mappings.get(input);
    }

    @Override
    public Alphabet<String> constructAbstractAlphabet() {
        return new GrowingMapAlphabet<>(mappings.keySet());
    }

    @Override
    public int getDimension() {
        return 1;
    }

    @Override
    public Set<String> getSatisfyingInputs(int index, Operation operation, double threshold) {
        Objects.checkIndex(index, getDimension());
        int position = Collections.binarySearch(sortedValues, threshold);
        int split = position >= 0 ? position + 1 : ~position;
        return switch (operation) {
            case LE -> new HashSet<>(sortedLetters.subList(0, split));
            case GT -> new HashSet<>(sortedLetters.subList(split, sortedLetters.size()));
            case EQ, NE -> {
                if (position < 0) {
                    throw new NoSuchElementException("No input value equal to " + threshold);
                }
                String equal = sortedLetters.get(position);
                if (operation == Operation.EQ) {
                    yield Set.of(equal);
                }
                Set<String> others = new HashSet<>(sortedLetters);
                others.remove(equal);
                yield others;
            }
        };
    }
}
