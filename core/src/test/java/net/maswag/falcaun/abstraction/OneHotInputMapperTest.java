package net.maswag.falcaun.abstraction;

import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.Set;
import java.util.function.DoublePredicate;
import java.util.stream.Collectors;

import de.learnlib.driver.simulator.MealySimulatorSUL;
import de.learnlib.oracle.membership.SULOracle;
import net.automatalib.automaton.transducer.impl.CompactMealy;
import net.automatalib.word.Word;
import net.maswag.falcaun.signal.IODiscreteSignal;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import net.maswag.falcaun.temporal.STLAbstractAtomic.Operation;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.StaticSTLList;
import net.maswag.falcaun.verification.BlackBoxVerifier;
import org.junit.jupiter.api.Test;
import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import static net.maswag.falcaun.temporal.STLAbstractAtomic.Operation.*;
import static org.junit.jupiter.api.Assertions.*;

class OneHotInputMapperTest {
    private final InputMapper commands = new OneHotInputMapper(3, 100.0);
    private final InputMapper scalar = new ScalarInputMapper(-1.0, 1.0);

    @Test
    void alphabets() {
        assertEquals(3, commands.getDimension());
        assertIterableEquals(List.of("a", "b", "c"), commands.constructAbstractAlphabet());
        assertIterableEquals(List.of(
                List.of(100.0, 0.0, 0.0),
                List.of(0.0, 100.0, 0.0),
                List.of(0.0, 0.0, 100.0)), commands.constructConcreteAlphabet());
        assertThrows(UnsupportedOperationException.class, () -> commands.mapInput("b").set(0, 1.0));
        assertEquals(List.of(0.0, 100.0, 0.0), commands.mapInput("b"));
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 2, 3, 5})
    void discreteMetric(int size) {
        InputMapper mapper = new OneHotInputMapper(size, 2.5);
        var letters = mapper.constructAbstractAlphabet();
        assertEquals(size, letters.size());
        for (String a : letters) {
            for (String b : letters) {
                var x = mapper.mapInput(a);
                var y = mapper.mapInput(b);
                double distance = 0.0;
                for (int i = 0; i < size; i++) {
                    distance = Math.max(distance, Math.abs(x.get(i) - y.get(i)));
                }
                assertEquals(a.equals(b) ? 0.0 : 2.5, distance);
            }
        }
    }

    @Test
    void invalidArgumentsAndLookups() {
        int limit = Character.MAX_VALUE - 'a' + 1;
        assertEquals(limit, new OneHotInputMapper(limit, 1.0).getDimension());
        for (int size : List.of(-1, 0, limit + 1, Integer.MAX_VALUE)) {
            assertThrows(IllegalArgumentException.class, () -> new OneHotInputMapper(size, 1.0));
        }
        for (double scale : List.of(-1.0, 0.0, Double.NaN, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY)) {
            assertThrows(IllegalArgumentException.class, () -> new OneHotInputMapper(3, scale));
        }
        assertNull(commands.mapInput(null));
        for (String input : List.of("", "A", "d", "aa")) {
            assertNull(commands.mapInput(input));
        }
        for (int index : List.of(-1, 3)) {
            assertThrows(IndexOutOfBoundsException.class, () -> commands.getSatisfyingInputs(index, EQ, 100.0));
        }
    }

    @Test
    void singleton() {
        InputMapper mapper = new OneHotInputMapper(1, 4.0);
        assertIterableEquals(List.of("a"), mapper.constructAbstractAlphabet());
        assertEquals(List.of(4.0), mapper.mapInput("a"));
        assertEquals(Set.of("a"), mapper.getSatisfyingInputs(0, EQ, 4.0));
        assertTrue(mapper.getSatisfyingInputs(0, NE, 4.0).isEmpty());
        for (Operation op : List.of(EQ, NE)) {
            assertThrows(NoSuchElementException.class, () -> mapper.getSatisfyingInputs(0, op, 0.0));
            assertThrows(NoSuchElementException.class, () -> commands.getSatisfyingInputs(1, op, 50.0));
        }
    }

    private void checkPredicate(InputMapper mapper, int index, Operation op, double threshold,
                                DoublePredicate predicate) {
        Set<String> expected = mapper.constructAbstractAlphabet().stream()
                .filter(letter -> predicate.test(mapper.mapInput(letter).get(index)))
                .collect(Collectors.toSet());
        assertEquals(expected, mapper.getSatisfyingInputs(index, op, threshold),
                () -> "input(" + index + ") " + op + " " + threshold);
    }

    @ParameterizedTest
    @ValueSource(ints = {1, 2, 3, 5})
    void predicatesAgreeWithConcreteValues(int size) {
        InputMapper mapper = new OneHotInputMapper(size, 100.0);
        for (int i = 0; i < size; i++) {
            for (double t : List.of(-1.0, 0.0, 50.0, Math.nextDown(100.0), 100.0, Math.nextUp(100.0))) {
                checkPredicate(mapper, i, LE, t, x -> x <= t);
                checkPredicate(mapper, i, GT, t, x -> x > t);
            }
            for (double t : size == 1 ? List.of(100.0) : List.of(0.0, 100.0)) {
                checkPredicate(mapper, i, EQ, t, x -> x == t);
                checkPredicate(mapper, i, NE, t, x -> x != t);
            }
        }
    }

    @Test
    void fixedWidthCommandNames() {
        assertEquals("z", new OneHotInputMapper(26, 1.0).constructAbstractAlphabet().getSymbol(25));
        InputMapper inputs = new OneHotInputMapper(101, 1.0);
        var alphabet = inputs.constructAbstractAlphabet();
        assertEquals("cmd000", alphabet.getSymbol(0));
        assertEquals("cmd099", alphabet.getSymbol(99));
        assertEquals("cmd100", alphabet.getSymbol(100));
        for (String invalid : List.of("a", "cmd0", "cmd00", "cmd0000", "cmd101", "cmd-01")) {
            assertNull(inputs.mapInput(invalid));
        }
        InputMapper mixed = new ProductInputMapper(List.of(inputs, scalar));
        assertEquals(Set.of("cmd099a", "cmd099b"), mixed.getSatisfyingInputs(99, EQ, 1.0));
        assertEquals(1.0, mixed.mapInput("cmd099b").get(101));
    }

    @Test
    void specificationGuidedAbstractionWith27Commands() {
        InputMapper inputs = new OneHotInputMapper(27, 1.0);
        OutputMapper outputs = new OutputMapper(List.of(List.of(0.0), List.of()));
        var property = new STLFactory().parse("[] (input(26) == 1.0 -> output(0) <= 0.0)", inputs, outputs);
        var mapper = new NumericSULMapperWithSGA(inputs, outputs, new SimpleSignalMapper(), List.of(property), false);
        assertNotEquals(mapper.mapAbstractOutput("aa"), mapper.mapAbstractOutput("ba"));
        assertEquals(1.0, mapper.mapInput("cmd26").get(26));
    }

    @Test
    void standardVerificationWith31Commands() {
        InputMapper inputs = new OneHotInputMapper(31, 1.0);
        var alphabet = inputs.constructAbstractAlphabet();
        var model = new CompactMealy<String, String>(alphabet);
        var state = model.addInitialState();
        for (String letter : alphabet) {
            model.addTransition(state, letter, state, inputs.mapInput(letter).get(30) == 1.0 ? "ba" : "aa");
        }
        var sul = new MealySimulatorSUL<>(model);
        var oracle = new SULOracle<>(sul);
        OutputMapper outputs = new OutputMapper(List.of(List.of(0.0), List.of()));
        var property = new STLFactory().parse("[] (output(0) <= 0.0)", inputs, outputs);
        var properties = new StaticSTLList<List<Double>>(List.of(property));
        properties.setMemOracle(oracle);
        var result = new BlackBoxVerifier<>(oracle, sul, properties, alphabet).run();
        assertTrue(result.allTargetsFalsified());
        assertEquals(Word.fromLetter("cmd30"), result.counterexamples().getFirst().abstractInput());
    }

    @Test
    void mixedProductThroughSignalAdapter() {
        InputMapper mixed = new ProductInputMapper(List.of(commands, scalar));
        SignalAdapter adapter = new SignalAdapter(mixed, new OutputMapper(List.of()));
        Map<String, List<Double>> expected = Map.of(
                "aa", List.of(100.0, 0.0, 0.0, -1.0), "ab", List.of(100.0, 0.0, 0.0, 1.0),
                "ba", List.of(0.0, 100.0, 0.0, -1.0), "bb", List.of(0.0, 100.0, 0.0, 1.0),
                "ca", List.of(0.0, 0.0, 100.0, -1.0), "cb", List.of(0.0, 0.0, 100.0, 1.0));
        assertEquals(4, mixed.getDimension());
        assertEquals(expected.keySet(), Set.copyOf(adapter.constructAbstractAlphabet()));
        assertEquals(Set.copyOf(expected.values()), Set.copyOf(adapter.constructConcreteAlphabet()));
        expected.forEach((letter, vector) -> assertEquals(vector, adapter.mapInput(letter)));
        assertEquals(Set.of("aa", "ab", "ca", "cb"), mixed.getSatisfyingInputs(1, EQ, 0.0));
        assertEquals(Set.of("ab", "bb", "cb"), mixed.getSatisfyingInputs(3, GT, 0.0));
    }

    @Test
    void nestedProducts() {
        InputMapper mode = new OneHotInputMapper(2, 5.0);
        InputMapper nested = new ProductInputMapper(List.of(scalar, new ProductInputMapper(List.of(commands, mode))));
        InputMapper flat = new ProductInputMapper(List.of(scalar, commands, mode));
        assertEquals(6, nested.getDimension());
        assertEquals(12, nested.constructAbstractAlphabet().size());
        assertEquals(List.of(-1.0, 0.0, 0.0, 100.0, 0.0, 5.0), nested.mapInput("acb"));
        for (String letter : flat.constructAbstractAlphabet()) {
            assertEquals(flat.mapInput(letter), nested.mapInput(letter));
        }
        for (int i = 0; i < nested.getDimension(); i++) {
            checkPredicate(nested, i, GT, 0.0, x -> x > 0.0);
        }
    }

    @Test
    void stlEqualityAndRobustness() {
        InputMapper mixed = new ProductInputMapper(List.of(commands, scalar));
        var predicate = new STLFactory().parse("input(1) == 100.0", mixed, new OutputMapper(List.of()));
        assertEquals(Set.of("ba", "bb"), predicate.getSatisfyingAtomicPropositions());
        for (String letter : mixed.constructAbstractAlphabet()) {
            Word<List<Double>> signal = Word.fromLetter(mixed.mapInput(letter));
            double robustness = predicate.apply(new IODiscreteSignal<>(signal, signal));
            assertEquals(letter.startsWith("b") ? 0.0 : -100.0, robustness, 0.0);
        }
    }
}
