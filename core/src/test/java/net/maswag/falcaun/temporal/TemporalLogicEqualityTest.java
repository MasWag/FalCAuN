package net.maswag.falcaun.temporal;

import net.maswag.falcaun.temporal.TemporalAnd.STLAnd;
import net.maswag.falcaun.temporal.TemporalEventually.STLEventually;
import net.maswag.falcaun.temporal.TemporalGlobally.STLGlobally;
import net.maswag.falcaun.temporal.TemporalImply.STLImply;
import net.maswag.falcaun.temporal.TemporalLogic.LTLFormula;
import net.maswag.falcaun.temporal.TemporalLogic.STLCost;
import net.maswag.falcaun.temporal.TemporalNext.STLNext;
import net.maswag.falcaun.temporal.TemporalNot.STLNot;
import net.maswag.falcaun.temporal.TemporalOr.STLOr;
import net.maswag.falcaun.temporal.TemporalRelease.STLRelease;
import net.maswag.falcaun.temporal.TemporalSub.STLSub;
import net.maswag.falcaun.temporal.TemporalUntil.STLUntil;
import org.junit.jupiter.api.Nested;
import org.junit.jupiter.api.Test;

import java.util.*;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Tests of the structural equality and hash codes of temporal logic formulas.
 */
class TemporalLogicEqualityTest {
    private final STLFactory stlFactory = new STLFactory();
    private final LTLFactory ltlFactory = new LTLFactory();

    private static void assertStructurallyEqual(Object expected, Object actual) {
        assertEquals(expected, actual);
        assertEquals(actual, expected);
        assertEquals(expected.hashCode(), actual.hashCode());
    }

    private static void assertStructurallyDifferent(Object left, Object right) {
        assertNotEquals(left, right);
        assertNotEquals(right, left);
    }

    @Test
    void separatelyParsedFormulasAreEqual() {
        String formula = "[] ((output(0) <= 1.5 && input(1) > 2.0) -> <>_[0, 5] (output(1) != -3.25 U output(2) == 0.1))";
        assertStructurallyEqual(stlFactory.parse(formula), stlFactory.parse(formula));
        String ltl = "[] ((input == a && output == p) -> X (output == q R input == b))";
        assertStructurallyEqual(ltlFactory.parse(ltl), ltlFactory.parse(ltl));
    }

    @Test
    void hashCollisionOfSymbols() {
        assertEquals("Aa".hashCode(), "BB".hashCode());
        LTLFormula aa = ltlFactory.parse("output == Aa");
        LTLFormula bb = ltlFactory.parse("output == BB");
        // The former implementation regarded these formulas as equal because of this hash collision
        assertEquals("output == Aa".hashCode(), "output == BB".hashCode());
        assertStructurallyDifferent(aa, bb);
        assertStructurallyDifferent(ltlFactory.parse("[] (output == Aa)"), ltlFactory.parse("[] (output == BB)"));
        assertEquals(2, new HashSet<>(Arrays.asList(aa, bb)).size());
    }

    @Test
    void thresholdsBeyondSixDecimalPlaces() {
        STLCost left = stlFactory.parse("output(0) <= 0.1234561");
        STLCost right = stlFactory.parse("output(0) <= 0.1234562");
        assertStructurallyDifferent(left, right);
        assertNotEquals(left.toString(), right.toString());
        assertStructurallyDifferent(new STLOutputAtomic(0, STLAbstractAtomic.Operation.GT, 1e-7),
                new STLOutputAtomic(0, STLAbstractAtomic.Operation.GT, 2e-7));
    }

    @Test
    void inputAndOutputAtomsAreDifferent() {
        STLInputAtomic input = new STLInputAtomic(0, STLAbstractAtomic.Operation.LE, 1.0);
        STLOutputAtomic output = new STLOutputAtomic(0, STLAbstractAtomic.Operation.LE, 1.0);
        assertStructurallyDifferent(input, output);
        assertStructurallyDifferent(new LTLAtomic(Optional.of("a"), Optional.empty()),
                new LTLAtomic(Optional.empty(), Optional.of("a")));
    }

    private static final String[] DIFFERENT_PAIRS = {
            // Atomic formulas
            "output(0) <= 1.0; output(1) <= 1.0",
            "output(0) <= 1.0; output(0) > 1.0",
            "output(0) == 1.0; output(0) != 1.0",
            "output(0) <= 1.0; output(0) <= -1.0",
            // Boolean operators
            "output(0) <= 1.0 && output(1) > 2.0; output(0) <= 1.0 || output(1) > 2.0",
            "output(0) <= 1.0 && output(1) > 2.0; output(0) <= 1.0 -> output(1) > 2.0",
            "output(0) <= 1.0 && output(1) > 2.0; output(1) > 2.0 && output(0) <= 1.0",
            "output(0) <= 1.0 -> output(1) > 2.0; output(1) > 2.0 -> output(0) <= 1.0",
            "!(output(0) <= 1.0); output(0) <= 1.0",
            // Temporal operators
            "[] (output(0) <= 1.0); <> (output(0) <= 1.0)",
            "X (output(0) <= 1.0); [] (output(0) <= 1.0)",
            "output(0) <= 1.0 U output(1) > 2.0; output(0) <= 1.0 R output(1) > 2.0",
            "output(0) <= 1.0 U output(1) > 2.0; output(1) > 2.0 U output(0) <= 1.0",
            "[] <> (output(0) <= 1.0); <> [] (output(0) <= 1.0)",
            // Bounded temporal operators
            "[]_[0, 10] (output(0) <= 1.0); []_[0, 11] (output(0) <= 1.0)",
            "[]_[0, 10] (output(0) <= 1.0); []_[1, 10] (output(0) <= 1.0)",
            "[]_[0, 10] (output(0) <= 1.0); <>_[0, 10] (output(0) <= 1.0)",
            "[]_[0, 10] (output(0) <= 1.0); [] (output(0) <= 1.0)",
            // Nesting
            "[] (output(0) <= 1.0 && (output(1) <= 2.0 || output(2) <= 3.0)); [] ((output(0) <= 1.0 && output(1) <= 2.0) || output(2) <= 3.0)",
            "(output(0) <= 1.0 U output(1) <= 2.0) U output(2) <= 3.0; output(0) <= 1.0 U (output(1) <= 2.0 U output(2) <= 3.0)",
    };

    @Test
    void structurallyDifferentFormulas() {
        for (String pair : DIFFERENT_PAIRS) {
            String[] formulas = pair.split(";");
            STLCost left = stlFactory.parse(formulas[0].trim());
            STLCost right = stlFactory.parse(formulas[1].trim());
            assertNotNull(left, formulas[0]);
            assertNotNull(right, formulas[1]);
            assertNotEquals(left, right, pair);
            assertNotEquals(right, left, pair);
            assertNotEquals(left.toString(), right.toString(), pair);
        }
    }

    @Test
    void nestedConjunctionsAndDisjunctionsHaveDistinctStrings() {
        // With the former implementation, both were printed as "[] ( output(0) <= 1.0 && output(1) <= 2.0 || ... )"
        STLCost left = stlFactory.parse("[] (output(0) <= 1.0 && (output(1) <= 2.0 || output(2) <= 3.0))");
        STLCost right = stlFactory.parse("[] ((output(0) <= 1.0 && output(1) <= 2.0) || output(2) <= 3.0)");
        assertEquals("[] ( ( output(0) <= 1.0 ) && ( ( output(1) <= 2.0 ) || ( output(2) <= 3.0 ) ) )", left.toString());
        assertEquals("[] ( ( ( output(0) <= 1.0 ) && ( output(1) <= 2.0 ) ) || ( output(2) <= 3.0 ) )", right.toString());
    }

    @Test
    void nullPositiveOfNext() {
        STLOutputAtomic atomic = new STLOutputAtomic(0, STLAbstractAtomic.Operation.LE, 1.0);
        assertStructurallyEqual(new STLNext(atomic, true), new STLNext(atomic, true));
        assertStructurallyDifferent(new STLNext(atomic, true), new STLNext(atomic, false));
    }

    @Test
    void constants() {
        assertStructurallyEqual(new TemporalConst.STLConst(true), new TemporalConst.STLConst(true));
        assertStructurallyDifferent(new TemporalConst.STLConst(true), new TemporalConst.STLConst(false));
    }

    @Test
    void naryAndBinaryConjunctionsAreDifferent() {
        STLCost p = stlFactory.parse("output(0) <= 1.0");
        STLCost q = stlFactory.parse("output(1) <= 1.0");
        STLCost r = stlFactory.parse("output(2) <= 1.0");
        TemporalAnd<List<Double>> nary = new TemporalAnd<>(Arrays.asList(p, q, r));
        STLAnd nested = new STLAnd(new STLAnd(p, q), r);
        assertStructurallyDifferent(nary, nested);
        assertStructurallyEqual(nary, new STLAnd(Arrays.asList(p, q, r)));
    }

    @Nested
    class GenericAndSpecializedClasses {
        @Test
        void genericAndSTLSpecificOperatorsAreEqual() {
            STLCost p = stlFactory.parse("output(0) <= 1.0");
            STLCost q = stlFactory.parse("output(1) > 2.0");
            assertStructurallyEqual(stlFactory.parse("[] (output(0) <= 1.0)"), new TemporalGlobally<>(p));
            assertStructurallyEqual(stlFactory.parse("<> (output(0) <= 1.0)"), new TemporalEventually<>(p));
            assertStructurallyEqual(stlFactory.parse("output(0) <= 1.0 && output(1) > 2.0"), new TemporalAnd<>(p, q));
            assertStructurallyEqual(stlFactory.parse("output(0) <= 1.0 || output(1) > 2.0"), new TemporalOr<>(p, q));
            assertStructurallyEqual(stlFactory.parse("output(0) <= 1.0 -> output(1) > 2.0"), new TemporalImply<>(p, q));
            assertStructurallyEqual(stlFactory.parse("!(output(0) <= 1.0)"), new TemporalNot<>(p));
            assertStructurallyEqual(stlFactory.parse("X (output(0) <= 1.0)"), new TemporalNext<>(p, true));
            assertStructurallyEqual(stlFactory.parse("output(0) <= 1.0 U output(1) > 2.0"), new TemporalUntil<>(p, q));
            assertStructurallyEqual(stlFactory.parse("output(0) <= 1.0 R output(1) > 2.0"), new TemporalRelease<>(p, q));
            assertStructurallyEqual(stlFactory.parse("[]_[2, 5] (output(0) <= 1.0)"),
                    new TemporalSub<>(new TemporalGlobally<>(p), 2, 5));
        }

        @Test
        void genericAndSpecializedOperatorsAreStillDistinguishedByOperator() {
            STLCost p = stlFactory.parse("output(0) <= 1.0");
            assertStructurallyDifferent(new STLGlobally(p), new TemporalEventually<>(p));
            assertStructurallyDifferent(new STLEventually(p), new TemporalGlobally<>(p));
        }

        @Test
        void nnfIsEqualToParsedFormula() {
            STLCost formula = stlFactory.parse("!([] (output(0) <= 1.0 && output(1) > 2.0))");
            // The STL grammar parses "!p || !q" as "!(p || !q)", so the negations need parentheses
            STLCost expected = stlFactory.parse("<> ((!(output(0) <= 1.0)) || (!(output(1) > 2.0)))");
            assertStructurallyEqual(expected, formula.toNnf(false));
        }
    }

    @Nested
    class MutableConfigurationAndCaches {
        private final List<Map<Character, Double>> outputMapper;
        private final List<Character> largest = Arrays.asList('c', 'c');

        MutableConfigurationAndCaches() {
            Map<Character, Double> map0 = new HashMap<>();
            map0.put('a', 1.0);
            map0.put('b', 2.0);
            Map<Character, Double> map1 = new HashMap<>();
            map1.put('a', 10.0);
            outputMapper = Arrays.asList(map0, map1);
        }

        @Test
        void mapperDoesNotAffectEquality() {
            STLOutputAtomic withoutMapper = new STLOutputAtomic(0, STLAbstractAtomic.Operation.LE, 1.0);
            STLOutputAtomic withMapper = new STLOutputAtomic(0, STLAbstractAtomic.Operation.LE, 1.0);
            int hashCodeBefore = withMapper.hashCode();
            withMapper.setAtomic(outputMapper, largest);
            assertEquals(hashCodeBefore, withMapper.hashCode());
            assertStructurallyEqual(withoutMapper, withMapper);
        }

        @Test
        void cachesDoNotAffectEquality() {
            STLOutputAtomic atomic = new STLOutputAtomic(0, STLAbstractAtomic.Operation.LE, 1.0);
            atomic.setAtomic(outputMapper, largest);
            STLOutputAtomic fresh = new STLOutputAtomic(0, STLAbstractAtomic.Operation.LE, 1.0);
            fresh.setAtomic(outputMapper, largest);
            STLGlobally formula = new STLGlobally(new STLNot(atomic));
            Set<STLCost> set = new HashSet<>(Collections.singleton(formula));
            int hashCodeBefore = formula.hashCode();

            // Populate the lazily constructed caches
            assertNotNull(atomic.getSatisfyingAtomicPropositions());
            assertNotNull(formula.getAllAPs());
            formula.toAbstractString();

            assertEquals(hashCodeBefore, formula.hashCode());
            assertTrue(set.contains(formula));
            assertStructurallyEqual(new STLGlobally(new STLNot(fresh)), formula);
        }
    }

    @Nested
    class Immutability {
        private final STLCost p = stlFactory.parse("output(0) <= 1.0");
        private final STLCost q = stlFactory.parse("output(1) <= 1.0");
        private final STLCost r = stlFactory.parse("output(2) <= 1.0");

        @Test
        void modifyingConstructorArgumentDoesNotChangeFormula() {
            List<TemporalLogic<List<Double>>> operands = new ArrayList<>(Arrays.asList(p, q));
            TemporalAnd<List<Double>> and = new TemporalAnd<>(operands);
            TemporalOr<List<Double>> or = new TemporalOr<>(operands);
            int andHashCode = and.hashCode();
            int orHashCode = or.hashCode();
            Set<TemporalLogic<List<Double>>> set = new HashSet<>(Arrays.asList(and, or));

            operands.add(r);
            operands.set(0, q);

            assertEquals(Arrays.asList(p, q), and.getSubFormulas());
            assertEquals(Arrays.asList(p, q), or.getSubFmls());
            assertEquals(andHashCode, and.hashCode());
            assertEquals(orHashCode, or.hashCode());
            assertTrue(set.contains(and));
            assertTrue(set.contains(or));
            assertEquals("( output(0) <= 1.0 ) && ( output(1) <= 1.0 )", and.toString());
        }

        @Test
        void operandListsCannotBeModifiedThroughGetters() {
            List<TemporalLogic<List<Double>>> naryOperands = new ArrayList<>(Arrays.asList(p, q, r));
            List<List<TemporalLogic<List<Double>>>> operandLists = Arrays.asList(
                    new TemporalAnd<>(p, q).getSubFormulas(),
                    new STLAnd(p, q).getSubFormulas(),
                    new TemporalAnd<>(naryOperands).getSubFormulas(),
                    new TemporalOr<>(p, q).getSubFmls(),
                    new TemporalOr<>(naryOperands).getSubFmls());
            for (List<TemporalLogic<List<Double>>> operands : operandLists) {
                assertThrows(UnsupportedOperationException.class, () -> operands.add(r));
                assertThrows(UnsupportedOperationException.class, () -> operands.set(0, r));
                assertThrows(UnsupportedOperationException.class, () -> operands.remove(0));
                assertThrows(UnsupportedOperationException.class, operands::clear);
            }
        }
    }

    @Nested
    class Collections_ {
        @Test
        void hashMapAndHashSet() {
            Map<TemporalLogic<List<Double>>, Integer> map = new HashMap<>();
            map.put(stlFactory.parse("[] (output(0) <= 0.1234561)"), 1);
            map.put(stlFactory.parse("[] (output(0) <= 0.1234562)"), 2);
            map.put(stlFactory.parse("[] (output(0) <= 1.0 && (output(1) <= 2.0 || output(2) <= 3.0))"), 3);
            map.put(stlFactory.parse("[] ((output(0) <= 1.0 && output(1) <= 2.0) || output(2) <= 3.0)"), 4);
            assertEquals(4, map.size());
            assertEquals(1, map.get(stlFactory.parse("[] (output(0) <= 0.1234561)")));
            assertEquals(2, map.get(stlFactory.parse("[] (output(0) <= 0.1234562)")));
            assertEquals(3, map.get(stlFactory.parse("[] (output(0) <= 1.0 && (output(1) <= 2.0 || output(2) <= 3.0))")));
            assertEquals(4, map.get(new TemporalGlobally<>(stlFactory.parse("(output(0) <= 1.0 && output(1) <= 2.0) || output(2) <= 3.0"))));

            Set<TemporalLogic<List<Double>>> set = new HashSet<>();
            assertTrue(set.add(stlFactory.parse("<>_[0, 3] (input(0) > 1.0)")));
            assertFalse(set.add(stlFactory.parse("<>_[0, 3] (input(0) > 1.0)")));
            assertTrue(set.add(stlFactory.parse("<>_[0, 3] (output(0) > 1.0)")));
            assertTrue(set.add(stlFactory.parse("<>_[0, 4] (input(0) > 1.0)")));
            assertEquals(3, set.size());
        }
    }

    /**
     * Property-based tests. The small pools of signals and thresholds make equal formulas frequent.
     */
    @Nested
    class PropertyBased {
        private static final int NUM_FORMULAS = 600;
        private static final double[] THRESHOLDS = {1.0, -2.5, 0.1234561, 0.1234562, 1e-7};
        private static final STLAbstractAtomic.Operation[] OPERATIONS = STLAbstractAtomic.Operation.values();

        /**
         * Generates a random formula, constructing each operator by either the STL-specific or the generic class.
         */
        private TemporalLogic<List<Double>> generate(Random random, int depth) {
            if (depth == 0 || random.nextInt(4) == 0) {
                int sigIndex = random.nextInt(2);
                STLAbstractAtomic.Operation op = OPERATIONS[random.nextInt(OPERATIONS.length)];
                double threshold = THRESHOLDS[random.nextInt(THRESHOLDS.length)];
                return random.nextBoolean() ? new STLOutputAtomic(sigIndex, op, threshold)
                        : new STLInputAtomic(sigIndex, op, threshold);
            }
            boolean generic = random.nextBoolean();
            TemporalLogic<List<Double>> left = generate(random, depth - 1);
            boolean specialized = !generic && left instanceof STLCost;
            switch (random.nextInt(10)) {
                case 0:
                    return specialized ? new STLNot((STLCost) left) : new TemporalNot<>(left);
                case 1:
                    return specialized ? new STLNext((STLCost) left, true) : new TemporalNext<>(left, true);
                case 2:
                    return specialized ? new STLGlobally((STLCost) left) : new TemporalGlobally<>(left);
                case 3:
                    return specialized ? new STLEventually((STLCost) left) : new TemporalEventually<>(left);
                case 4: {
                    int from = random.nextInt(3);
                    int to = from + random.nextInt(3);
                    TemporalOp<List<Double>> op = random.nextBoolean() ? new TemporalGlobally<>(left) : new TemporalEventually<>(left);
                    return specialized ? new STLSub(op, from, to) : new TemporalSub<>(op, from, to);
                }
                default: {
                    TemporalLogic<List<Double>> right = generate(random, depth - 1);
                    specialized = specialized && right instanceof STLCost;
                    STLCost l = specialized ? (STLCost) left : null;
                    STLCost r = specialized ? (STLCost) right : null;
                    switch (random.nextInt(5)) {
                        case 0:
                            return specialized ? new STLAnd(l, r) : new TemporalAnd<>(left, right);
                        case 1:
                            return specialized ? new STLOr(l, r) : new TemporalOr<>(left, right);
                        case 2:
                            return specialized ? new STLImply(l, r) : new TemporalImply<>(left, right);
                        case 3:
                            return specialized ? new STLUntil(l, r) : new TemporalUntil<>(left, right);
                        default:
                            return specialized ? new STLRelease(l, r) : new TemporalRelease<>(left, right);
                    }
                }
            }
        }

        private List<TemporalLogic<List<Double>>> generateFormulas() {
            Random random = new Random(20261129L);
            List<TemporalLogic<List<Double>>> formulas = new ArrayList<>();
            for (int i = 0; i < NUM_FORMULAS; i++) {
                formulas.add(generate(random, 1 + random.nextInt(3)));
            }
            return formulas;
        }

        @Test
        void equalityContract() {
            List<TemporalLogic<List<Double>>> formulas = generateFormulas();
            Map<String, List<TemporalLogic<List<Double>>>> byString = new HashMap<>();
            for (TemporalLogic<List<Double>> formula : formulas) {
                byString.computeIfAbsent(formula.toString(), k -> new ArrayList<>()).add(formula);
            }
            // Make sure that the generator produces both equal and different formulas.
            assertTrue(byString.size() < formulas.size(), "No structurally equal formulas are generated");
            assertTrue(byString.size() > formulas.size() / 2, "Too few distinct formulas are generated");

            for (TemporalLogic<List<Double>> a : formulas) {
                // Reflexivity and comparison with unrelated objects
                assertEquals(a, a);
                assertNotEquals(null, a);
                assertNotEquals(a.toString(), a);
                for (TemporalLogic<List<Double>> b : formulas) {
                    boolean equal = a.equals(b);
                    // Symmetry
                    assertEquals(equal, b.equals(a));
                    // Hash code contract
                    if (equal) {
                        assertEquals(a.hashCode(), b.hashCode());
                    }
                    // toString is unambiguous within this fragment, which also implies transitivity
                    assertEquals(a.toString().equals(b.toString()), equal,
                            () -> "Mismatch between equals and toString: " + a + " vs " + b);
                }
            }
            // Transitivity, checked explicitly within each equivalence class
            for (List<TemporalLogic<List<Double>>> group : byString.values()) {
                for (TemporalLogic<List<Double>> a : group) {
                    for (TemporalLogic<List<Double>> b : group) {
                        for (TemporalLogic<List<Double>> c : group) {
                            if (a.equals(b) && b.equals(c)) {
                                assertEquals(a, c);
                            }
                        }
                    }
                }
            }
        }

        @Test
        void parsePrintParseRoundTrip() {
            for (TemporalLogic<List<Double>> formula : generateFormulas()) {
                String printed = formula.toString();
                STLCost parsed = stlFactory.parse(printed);
                assertNotNull(parsed, printed);
                assertEquals(formula, parsed, printed);
                assertEquals(formula.hashCode(), parsed.hashCode(), printed);
                assertEquals(printed, parsed.toString());
            }
        }

        @Test
        void hashSetAgreesWithPairwiseEquality() {
            List<TemporalLogic<List<Double>>> formulas = generateFormulas();
            Set<TemporalLogic<List<Double>>> set = new HashSet<>(formulas);
            long distinct = formulas.stream().map(Object::toString).distinct().count();
            assertEquals(distinct, set.size());
            for (TemporalLogic<List<Double>> formula : formulas) {
                assertTrue(set.contains(stlFactory.parse(formula.toString())));
            }
        }
    }
}
