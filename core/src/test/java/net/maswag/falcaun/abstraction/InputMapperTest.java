package net.maswag.falcaun.abstraction;

import java.util.*;

import net.automatalib.alphabet.Alphabet;
import net.automatalib.alphabet.impl.GrowingMapAlphabet;
import net.maswag.falcaun.temporal.STLAbstractAtomic.Operation;
import org.junit.jupiter.api.Test;

import static org.junit.jupiter.api.Assertions.*;

class InputMapperTest {
    private final InputMapper first = new ScalarInputMapper(0.0, 1.0);
    private final InputMapper second = new ScalarInputMapper(10.0, 20.0, 30.0);

    @Test
    void scalar() {
        double[] values = {3.0, -1.0};
        InputMapper mapper = new ScalarInputMapper(values);
        values[0] = 42.0;
        assertEquals(1, mapper.getDimension());
        assertEquals(List.of(3.0), mapper.mapInput("a"));
        assertEquals(List.of(-1.0), mapper.mapInput("b"));
        assertEquals(Set.of("b"), mapper.getSatisfyingInputs(0, Operation.LE, 0.0));
        assertNull(mapper.mapInput("aa"));
        assertNull(mapper.mapInput(null));
        assertThrows(UnsupportedOperationException.class, () -> mapper.mapInput("b").clear());
        assertThrows(IllegalArgumentException.class, ScalarInputMapper::new);
        assertThrows(IllegalArgumentException.class, () -> new ScalarInputMapper(Map.of()));
    }

    @Test
    void scalarFromList() {
        List<Double> values = new ArrayList<>(List.of(3.0, -1.0));
        InputMapper mapper = new ScalarInputMapper(values);
        InputMapper custom = new ScalarInputMapper('x', values);
        values.clear();

        assertEquals(List.of(3.0), mapper.mapInput("a"));
        assertEquals(List.of(-1.0), mapper.mapInput("b"));
        assertEquals(List.of(3.0), custom.mapInput("x"));
        assertEquals(List.of(-1.0), custom.mapInput("y"));
        assertThrows(IllegalArgumentException.class, () -> new ScalarInputMapper(List.of()));
    }

    @Test
    void customCharacters() {
        Map<Character, Double> values = new HashMap<>(Map.of('X', 5.0, 'z', 2.0));
        InputMapper mapper = new ScalarInputMapper(values);
        values.clear();
        assertEquals(Set.of("X", "z"), Set.copyOf(mapper.constructAbstractAlphabet()));
        assertEquals(List.of(5.0), mapper.mapInput("X"));
        assertEquals(Set.of("z"), mapper.getSatisfyingInputs(0, Operation.NE, 5.0));
        assertEquals(List.of(2.0), new ScalarInputMapper('x', 1.0, 2.0).mapInput("y"));
    }

    @Test
    void scalarAlphabetOrderIsIndependentOfInsertionOrder() {
        LinkedHashMap<Character, Double> values = new LinkedHashMap<>();
        values.put('p', 2.0);
        values.put('g', 3.0);
        values.put('m', 1.0);

        for (Map<Character, Double> mapping : List.of(values, values.reversed())) {
            InputMapper mapper = new ScalarInputMapper(mapping);
            assertIterableEquals(List.of("g", "m", "p"), mapper.constructAbstractAlphabet());
            assertIterableEquals(List.of(List.of(3.0), List.of(1.0), List.of(2.0)),
                    mapper.constructConcreteAlphabet());
        }
    }

    @Test
    void product() {
        List<InputMapper> children = new ArrayList<>(List.of(first, second));
        InputMapper product = new ProductInputMapper(children);
        children.clear();
        Map<String, List<Double>> expected = Map.of(
                "aa", List.of(0.0, 10.0), "ab", List.of(0.0, 20.0), "ac", List.of(0.0, 30.0),
                "ba", List.of(1.0, 10.0), "bb", List.of(1.0, 20.0), "bc", List.of(1.0, 30.0));
        assertEquals(2, product.getDimension());
        assertEquals(expected.keySet(), Set.copyOf(product.constructAbstractAlphabet()));
        assertEquals(Set.copyOf(expected.values()), Set.copyOf(product.constructConcreteAlphabet()));
        expected.forEach((letter, vector) -> assertEquals(vector, product.mapInput(letter)));
        assertNull(product.mapInput(null));
        assertNull(product.mapInput("ad"));
        assertNull(product.mapInput("a"));
        assertEquals(Set.of("ac", "bc"), product.getSatisfyingInputs(1, Operation.GT, 20.0));
    }

    @Test
    void nestedProducts() {
        InputMapper third = new ScalarInputMapper('x', 4.0, 5.0);
        InputMapper flat = new ProductInputMapper(List.of(first, second, third));
        InputMapper nested = new ProductInputMapper(List.of(first, new ProductInputMapper(List.of(second, third))));
        assertEquals(3, nested.getDimension());
        assertEquals(List.of(1.0, 20.0, 5.0), nested.mapInput("bby"));
        assertIterableEquals(flat.constructAbstractAlphabet(), nested.constructAbstractAlphabet());
        assertIterableEquals(flat.constructConcreteAlphabet(), nested.constructConcreteAlphabet());
        for (String letter : flat.constructAbstractAlphabet()) {
            assertEquals(flat.mapInput(letter), nested.mapInput(letter));
        }
        for (Operation op : Operation.values()) {
            assertEquals(flat.getSatisfyingInputs(1, op, 20.0), nested.getSatisfyingInputs(1, op, 20.0));
        }
        assertEquals(Set.of("aax", "abx", "acx", "bax", "bbx", "bcx"),
                nested.getSatisfyingInputs(2, Operation.EQ, 4.0));
    }

    @Test
    void emptyProduct() {
        InputMapper empty = new ProductInputMapper(List.of());
        assertEquals(0, empty.getDimension());
        assertTrue(empty.constructAbstractAlphabet().isEmpty());
        assertTrue(empty.constructConcreteAlphabet().isEmpty());
        assertTrue(empty.getSatisfyingInputs(0, Operation.EQ, 0.0).isEmpty());
        assertNull(empty.mapInput(""));
        assertNull(empty.mapInput("a"));
    }

    @Test
    void numericalOffsetsAreIndependentOfLetterWidth() {
        InputMapper pair = new InputMapper() {
            public int getDimension() { return 2; }
            public Alphabet<String> constructAbstractAlphabet() { return new GrowingMapAlphabet<>(List.of("x")); }
            public List<Double> mapInput(String input) { return "x".equals(input) ? List.of(3.0, 7.0) : null; }
            public Set<String> getSatisfyingInputs(int index, Operation op, double threshold) {
                assertEquals(1, index);
                assertEquals(Operation.EQ, op);
                assertEquals(7.0, threshold);
                return Set.of("x");
            }
        };
        InputMapper product = new ProductInputMapper(List.of(first, pair, second));
        assertEquals(4, product.getDimension());
        assertEquals(List.of(1.0, 3.0, 7.0, 20.0), product.mapInput("bxb"));
        assertEquals(Set.copyOf(product.constructAbstractAlphabet()), product.getSatisfyingInputs(2, Operation.EQ, 7.0));
        assertEquals(Set.of("axc", "bxc"), product.getSatisfyingInputs(3, Operation.GT, 20.0));
        SignalAdapter adapter = new SignalAdapter(product, new OutputMapper(List.of()));
        assertEquals(List.of(0.0, 3.0, 7.0, 30.0), adapter.mapInput("axc"));
        assertEquals(6, adapter.constructConcreteAlphabet().size());
    }
}
