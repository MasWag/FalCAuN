package net.maswag.falcaun.abstraction;

import java.util.*;

import com.google.common.collect.Lists;
import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.GrowingMapAlphabet;
import net.maswag.falcaun.temporal.STLAbstractAtomic.Operation;

/**
 * Cartesian product in component order. Both letters and vectors are concatenated.
 * A product with no components has dimension zero and an empty alphabet.
 *
 * <p>For example, if the first scalar mapper maps {@code b} to {@code 1.0} and
 * the second maps {@code c} to {@code 30.0}, their product maps {@code bc}
 * to {@code [1.0, 30.0]}.</p>
 */
public final class ProductInputMapper implements InputMapper {
    private final List<InputMapper> components;
    private final int dimension;
    private final Map<String, List<Double>> mappings = new HashMap<>();

    /** Copies and flattens the components. Concatenated letters must be unique. */
    public ProductInputMapper(List<? extends InputMapper> children) {
        List<InputMapper> flattened = new ArrayList<>();
        for (InputMapper child : children) {
            if (child instanceof ProductInputMapper product) {
                flattened.addAll(product.components);
            } else {
                flattened.add(child);
            }
        }
        components = List.copyOf(flattened);
        dimension = components.stream().mapToInt(InputMapper::getDimension).sum();
        if (components.isEmpty()) {
            return;
        }
        for (List<String> tuple : Lists.cartesianProduct(alphabets())) {
            List<Double> vector = new ArrayList<>(dimension);
            for (int i = 0; i < components.size(); i++) {
                vector.addAll(components.get(i).mapInput(tuple.get(i)));
            }
            String letter = String.join("", tuple);
            if (mappings.put(letter, List.copyOf(vector)) != null) {
                throw new IllegalArgumentException("Ambiguous product letter: " + letter);
            }
        }
    }

    private List<List<String>> alphabets() {
        List<List<String>> result = new ArrayList<>();
        for (InputMapper component : components) {
            result.add(List.copyOf(component.constructAbstractAlphabet()));
        }
        return result;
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
        return dimension;
    }

    @Override
    public Set<String> getSatisfyingInputs(int index, Operation operation, double threshold) {
        if (components.isEmpty()) {
            return Set.of();
        }
        Objects.checkIndex(index, dimension);
        List<List<String>> choices = alphabets();
        for (int i = 0; i < components.size(); i++) {
            InputMapper component = components.get(i);
            if (index < component.getDimension()) {
                choices.set(i, List.copyOf(component.getSatisfyingInputs(index, operation, threshold)));
                break;
            }
            index -= component.getDimension();
        }
        Set<String> result = new HashSet<>();
        for (List<String> tuple : Lists.cartesianProduct(choices)) {
            result.add(String.join("", tuple));
        }
        return result;
    }
}
