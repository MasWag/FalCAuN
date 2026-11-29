package net.maswag.falcaun.temporal;

import net.maswag.falcaun.temporal.TemporalLogic.LTLFormula;
import net.maswag.falcaun.temporal.TemporalLogic.STLCost;
import org.junit.jupiter.api.Nested;
import org.junit.jupiter.api.Test;

import java.util.Arrays;
import java.util.List;
import java.util.Locale;
import java.util.Optional;

import static org.junit.jupiter.api.Assertions.*;

/**
 * Tests of the string representation of temporal logic formulas.
 */
class TemporalLogicToStringTest {
    private final STLFactory stlFactory = new STLFactory();
    private final LTLFactory ltlFactory = new LTLFactory();

    @Nested
    class STL {
        private void assertPrinted(String expected, String formula) {
            STLCost parsed = stlFactory.parse(formula);
            assertEquals(expected, parsed.toString());
            // print-parse-print round trip
            STLCost reparsed = stlFactory.parse(parsed.toString());
            assertEquals(parsed, reparsed);
            assertEquals(expected, reparsed.toString());
        }

        @Test
        void atomic() {
            assertPrinted("output(0) <= 1.5", "output(0) <= 1.5");
            assertPrinted("output(0) <= 1.5", "signal(0) <= 1.5");
            assertPrinted("input(1) > 2.0", "input(1) > 2");
            assertPrinted("output(2) == -3.25", "output(2) == -3.25");
            assertPrinted("output(3) != 0.0", "output(3) != 0.0");
        }

        @Test
        void thresholdsBeyondSixDecimalPlaces() {
            assertPrinted("output(0) <= 0.1234561", "output(0) <= 0.1234561");
            assertPrinted("output(0) <= 0.1234562", "output(0) <= 0.1234562");
            assertPrinted("output(0) > 123456789.123456", "output(0) > 123456789.123456");
            assertPrinted("output(0) > -0.00000010", "output(0) > -0.0000001");
        }

        @Test
        void formatThreshold() {
            assertEquals("1.0", STLAbstractAtomic.formatThreshold(1.0));
            assertEquals("0.1", STLAbstractAtomic.formatThreshold(0.1));
            assertEquals("0.00000010", STLAbstractAtomic.formatThreshold(1e-7));
            assertEquals("10000000000", STLAbstractAtomic.formatThreshold(1e10));
            assertEquals("0.0", STLAbstractAtomic.formatThreshold(0.0));
            assertEquals("-0.0", STLAbstractAtomic.formatThreshold(-0.0));
            assertEquals("Infinity", STLAbstractAtomic.formatThreshold(Double.POSITIVE_INFINITY));
            assertEquals("NaN", STLAbstractAtomic.formatThreshold(Double.NaN));
            // Every finite value is printed exactly
            for (double value : new double[]{Math.PI, -Math.E, 1.0 / 3, Double.MIN_VALUE, Double.MAX_VALUE, 0.1 + 0.2}) {
                assertEquals(value, Double.parseDouble(STLAbstractAtomic.formatThreshold(value)));
            }
        }

        @Test
        void negativeZeroIsPreserved() {
            STLCost negativeZero = stlFactory.parse("output(0) <= -0.0");
            STLCost positiveZero = stlFactory.parse("output(0) <= 0.0");
            assertEquals("output(0) <= -0.0", negativeZero.toString());
            assertNotEquals(positiveZero, negativeZero);
        }

        @Test
        void booleanOperators() {
            assertPrinted("( output(0) <= 1.0 ) && ( output(1) > 2.0 )", "output(0) <= 1.0 && output(1) > 2.0");
            assertPrinted("( output(0) <= 1.0 ) || ( output(1) > 2.0 )", "output(0) <= 1.0 || output(1) > 2.0");
            assertPrinted("( output(0) <= 1.0 ) -> ( output(1) > 2.0 )", "output(0) <= 1.0 -> output(1) > 2.0");
            assertPrinted("!( output(0) <= 1.0 )", "!(output(0) <= 1.0)");
        }

        @Test
        void nestedConjunctionsAndDisjunctions() {
            assertPrinted("( output(0) <= 1.0 ) && ( ( output(1) <= 2.0 ) || ( output(2) <= 3.0 ) )",
                    "output(0) <= 1.0 && (output(1) <= 2.0 || output(2) <= 3.0)");
            assertPrinted("( ( output(0) <= 1.0 ) && ( output(1) <= 2.0 ) ) || ( output(2) <= 3.0 )",
                    "(output(0) <= 1.0 && output(1) <= 2.0) || output(2) <= 3.0");
            assertPrinted("( ( output(0) <= 1.0 ) || ( output(1) <= 2.0 ) ) && ( output(2) <= 3.0 )",
                    "(output(0) <= 1.0 || output(1) <= 2.0) && output(2) <= 3.0");
            assertPrinted("( output(0) <= 1.0 ) || ( ( output(1) <= 2.0 ) && ( output(2) <= 3.0 ) )",
                    "output(0) <= 1.0 || (output(1) <= 2.0 && output(2) <= 3.0)");
        }

        @Test
        void untilAndRelease() {
            assertPrinted("( output(0) <= 1.0 ) U ( output(1) > 2.0 )", "output(0) <= 1.0 U output(1) > 2.0");
            assertPrinted("( output(0) <= 1.0 ) R ( output(1) > 2.0 )", "output(0) <= 1.0 R output(1) > 2.0");
            assertPrinted("( ( output(0) <= 1.0 ) U ( output(1) > 2.0 ) ) R ( output(2) == 3.0 )",
                    "(output(0) <= 1.0 U output(1) > 2.0) R output(2) == 3.0");
            assertPrinted("( output(0) <= 1.0 ) U ( ( output(1) > 2.0 ) R ( output(2) == 3.0 ) )",
                    "output(0) <= 1.0 U (output(1) > 2.0 R output(2) == 3.0)");
        }

        @Test
        void nestedTemporalOperators() {
            assertPrinted("[] ( <> ( output(0) <= 1.0 ) )", "[] <> (output(0) <= 1.0)");
            assertPrinted("<> ( [] ( output(0) <= 1.0 ) )", "<> [] (output(0) <= 1.0)");
            assertPrinted("X ( X ( input(0) > 1.0 ) )", "X X (input(0) > 1.0)");
            assertPrinted("[] ( ( output(0) <= 1.0 ) -> ( <> ( !( output(1) > 2.0 ) ) ) )",
                    "alw (output(0) <= 1.0 -> ev (!(output(1) > 2.0)))");
        }

        @Test
        void boundedTemporalOperators() {
            assertPrinted("[]_[0, 10] ( output(0) <= 1.0 )", "[]_[0, 10] (output(0) <= 1.0)");
            assertPrinted("<>_[3, 5] ( input(1) > 2.0 )", "<>_[3, 5] (input(1) > 2.0)");
            assertPrinted("[]_[0, 10] ( ( output(0) <= 1.0 ) && ( <>_[1, 2] ( output(1) > 2.0 ) ) )",
                    "G_[0, 10] (output(0) <= 1.0 && F_[1, 2] (output(1) > 2.0))");
        }

        @Test
        void naryConjunctionIsPrintedFlat() {
            STLCost p = stlFactory.parse("output(0) <= 1.0");
            STLCost q = stlFactory.parse("output(1) <= 1.0");
            STLCost r = stlFactory.parse("output(2) <= 1.0");
            TemporalAnd<List<Double>> nary = new TemporalAnd<>(Arrays.asList(p, q, r));
            assertEquals("( output(0) <= 1.0 ) && ( output(1) <= 1.0 ) && ( output(2) <= 1.0 )", nary.toString());
            // An n-ary conjunction is parsed back as a left-nested binary conjunction (documented limitation)
            assertEquals(new TemporalAnd<>(new TemporalAnd<>(p, q), r), stlFactory.parse(nary.toString()));
        }
    }

    @Nested
    class LTL {
        private void assertPrinted(String expected, String formula) {
            LTLFormula parsed = ltlFactory.parse(formula);
            assertEquals(expected, parsed.toString());
            LTLFormula reparsed = ltlFactory.parse(parsed.toString());
            assertEquals(parsed, reparsed);
            assertEquals(expected, reparsed.toString());
        }

        @Test
        void symbols() {
            assertPrinted("input == a", "input == a");
            assertPrinted("output == Aa", "output == Aa");
            assertPrinted("output == abc123", "output == abc123");
        }

        @Test
        void operators() {
            assertPrinted("( input == a ) && ( ( output == p ) || ( output == q ) )",
                    "input == a && (output == p || output == q)");
            assertPrinted("( ( input == a ) && ( output == p ) ) || ( output == q )",
                    "(input == a && output == p) || output == q");
            assertPrinted("[] ( ( input == a ) -> ( X ( !( output == p ) ) ) )", "[] (input == a -> X (!(output == p)))");
            assertPrinted("( input == a ) U ( ( output == p ) R ( output == q ) )", "input == a U (output == p R output == q)");
            assertPrinted("[]_[0, 2] ( <>_[1, 3] ( output == p ) )", "[]_[0, 2] (<>_[1, 3] (output == p))");
        }

        @Test
        void atomicWithInputAndOutput() {
            LTLAtomic both = new LTLAtomic(Optional.of("a"), Optional.of("p"));
            assertEquals("( input == a && output == p )", both.toString());
        }

        @Test
        void symbolsOutsideTheGrammarAreQuoted() {
            assertEquals("output == \"a b\"", new LTLAtomic(Optional.empty(), Optional.of("a b")).toString());
            assertEquals("output == \"1a\"", new LTLAtomic(Optional.empty(), Optional.of("1a")).toString());
            assertEquals("input == \"q\\\"r\\\\s\"", new LTLAtomic(Optional.of("q\"r\\s"), Optional.empty()).toString());
            // Keywords of the grammar are not identifiers
            assertEquals("output == \"G\"", new LTLAtomic(Optional.empty(), Optional.of("G")).toString());
            assertEquals("input == \"output\"", new LTLAtomic(Optional.of("output"), Optional.empty()).toString());
        }

        @Test
        void abstractStringIsUnchanged() {
            // The string for the model checkers keeps the former format
            assertEquals("output == \"p\" ", ltlFactory.parse("output == p").toAbstractString());
        }
    }

    /**
     * The documented limitations of the string representation outside the fragment supported by the parsers.
     */
    @Nested
    class Limitations {
        private final STLCost p = stlFactory.parse("output(0) <= 1.0");
        private final STLCost q = stlFactory.parse("output(1) <= 1.0");
        private final STLCost r = stlFactory.parse("output(2) <= 1.0");

        private void assertSameStringButDifferent(Object left, Object right) {
            assertEquals(left.toString(), right.toString());
            assertNotEquals(left, right);
        }

        @Test
        void emptyAndSingletonConjunctionsAndDisjunctions() {
            assertSameStringButDifferent(new TemporalAnd<List<Double>>(List.of()), new TemporalOr<List<Double>>(List.of()));
            assertEquals("", new TemporalAnd<List<Double>>(List.of()).toString());
            assertSameStringButDifferent(new TemporalAnd<>(List.of(p)), new TemporalOr<>(List.of(p)));
            assertEquals("( output(0) <= 1.0 )", new TemporalAnd<>(List.of(p)).toString());
            // A singleton conjunction is parsed back as its only operand
            assertEquals(p, stlFactory.parse(new TemporalAnd<>(List.of(p)).toString()));
        }

        @Test
        void naryAndBinaryConjunctions() {
            TemporalAnd<List<Double>> nary = new TemporalAnd<>(List.of(p, q, r));
            TemporalAnd<List<Double>> nested = new TemporalAnd<>(new TemporalAnd<>(p, q), r);
            assertNotEquals(nary, nested);
            assertEquals(nested, stlFactory.parse(nary.toString()));
        }

        @Test
        void nullPositiveOfNext() {
            assertSameStringButDifferent(new TemporalNext<>(p, true), new TemporalNext<>(p, false));
        }

        @Test
        void ltlAtomicWithInputAndOutput() {
            LTLAtomic both = new LTLAtomic(Optional.of("a"), Optional.of("p"));
            LTLFormula parsed = ltlFactory.parse(both.toString());
            assertInstanceOf(TemporalAnd.class, parsed);
            assertNotEquals(both, parsed);
        }

        @Test
        void ltlSymbolsOutsideTheGrammarAreRejected() {
            LTLAtomic atomic = new LTLAtomic(Optional.empty(), Optional.of("a b"));
            assertThrows(IllegalArgumentException.class, () -> ltlFactory.parse(atomic.toString()));
        }

        @Test
        void nonFiniteThresholdsAreRejected() {
            for (double value : new double[]{Double.NaN, Double.POSITIVE_INFINITY, Double.NEGATIVE_INFINITY}) {
                STLOutputAtomic atomic = new STLOutputAtomic(0, STLAbstractAtomic.Operation.LE, value);
                assertThrows(IllegalArgumentException.class, () -> stlFactory.parse(atomic.toString()), atomic::toString);
            }
        }

        @Test
        void constantsAreRejected() {
            assertEquals("true", new TemporalConst<List<Double>>(true).toString());
            assertThrows(IllegalArgumentException.class, () -> stlFactory.parse("true"));
            assertThrows(IllegalArgumentException.class, () -> ltlFactory.parse("false"));
        }
    }

    @Test
    void localeIndependence() {
        Locale defaultLocale = Locale.getDefault();
        Locale formatLocale = Locale.getDefault(Locale.Category.FORMAT);
        Locale displayLocale = Locale.getDefault(Locale.Category.DISPLAY);
        Locale thai = Locale.forLanguageTag("th-TH-u-nu-thai");
        // The precondition of this test: the locale uses non-ASCII digits
        assertNotEquals("12", String.format(thai, "%d", 12));
        try {
            Locale.setDefault(thai);
            STLCost formula = stlFactory.parse("[]_[10, 12] (output(12) <= 3.5 && input(10) > -2.25)");
            assertEquals("[]_[10, 12] ( ( output(12) <= 3.5 ) && ( input(10) > -2.25 ) )", formula.toString());
            assertEquals(formula, stlFactory.parse(formula.toString()));
        } finally {
            Locale.setDefault(defaultLocale);
            Locale.setDefault(Locale.Category.FORMAT, formatLocale);
            Locale.setDefault(Locale.Category.DISPLAY, displayLocale);
        }
    }
}
