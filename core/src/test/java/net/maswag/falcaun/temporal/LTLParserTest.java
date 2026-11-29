package net.maswag.falcaun.temporal;

import org.junit.jupiter.api.Nested;
import org.junit.jupiter.api.Test;
import net.maswag.falcaun.temporal.TemporalAnd.LTLAnd;
import net.maswag.falcaun.temporal.TemporalEventually.LTLEventually;
import net.maswag.falcaun.temporal.TemporalGlobally.LTLGlobally;
import net.maswag.falcaun.temporal.TemporalImply.LTLImply;
import net.maswag.falcaun.temporal.TemporalLogic.LTLFormula;
import net.maswag.falcaun.temporal.TemporalNext.LTLNext;
import net.maswag.falcaun.temporal.TemporalOr.LTLOr;
import net.maswag.falcaun.temporal.TemporalRelease.LTLRelease;
import net.maswag.falcaun.temporal.TemporalSub.LTLSub;
import net.maswag.falcaun.temporal.TemporalUntil.LTLUntil;

import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

import static org.junit.jupiter.api.Assertions.assertDoesNotThrow;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

class LTLParserTest {
    LTLFactory factory = new LTLFactory();

    @Test
    void atomic() {
        List<String> inputs = Arrays.asList(
                "input == a", "(input == b)",
                "output == p", "output == q");
        List<LTLAtomic> expectedList = Arrays.asList(
                new LTLAtomic(Optional.of("a"), Optional.empty()),
                new LTLAtomic(Optional.of("b"), Optional.empty()),
                new LTLAtomic(Optional.empty(), Optional.of("p")),
                new LTLAtomic(Optional.empty(), Optional.of("q")));

        for (int i = 0; i < inputs.size(); i++) {
            LTLFormula result = factory.parse(inputs.get(i));

            assertEquals(expectedList.get(i).toString(), result.toString());
        }
    }

    @Test
    void expr() {
        List<String> inputs = Arrays.asList(
                "input == a",
                "output == p",
                "input == a || output == p",
                "input == a -> output == p",
                "input == a && output == p",
                "X (input == a)",
                "[] (output == p)",
                "<> (input == a)",
                "alw_[0,2] (output == p)",
                "ev_[10,20] (input == a)",
                "(input == a) U (output == p)", // Until
                "(input == a) R (output == p)" // Release
        );
        LTLAtomic left = new LTLAtomic(Optional.of("a"), Optional.empty());
        LTLAtomic right = new LTLAtomic(Optional.empty(), Optional.of("p"));
        List<LTLFormula> expectedList = Arrays.asList(
                left, right,
                new LTLOr(left, right),
                new LTLImply(left, right),
                new LTLAnd(left, right),
                new LTLNext(left, true),
                new LTLGlobally(right),
                new LTLEventually(left),
                new LTLSub(new LTLGlobally(right), 0, 2),
                new LTLSub(new LTLEventually(left), 10, 20),
                new LTLUntil(left, right),
                new LTLRelease(left, right)
        );

        assert inputs.size() == expectedList.size();

        for (int i = 0; i < inputs.size(); i++) {
            LTLFormula result = factory.parse(inputs.get(i));
            assertEquals(expectedList.get(i).toString(), result.toString());
        }
    }

    @Test
    void toStringTest() {
        List<String> inputs = Arrays.asList(
                "input == a",
                "output == p",
                "( input == a ) || ( output == p )",
                "( input == a ) || ( input == a )",
                "( input == a ) -> ( output == p )",
                "( input == a ) && ( output == p )",
                "X ( input == a )",
                "[] ( output == p )",
                "<> ( input == a )",
                "[]_[0, 2] ( output == p )",
                "<>_[10, 20] ( input == a )",
                "( input == a ) U ( output == p )", // Until
                "( input == a ) R ( output == p )" // Release
        );
        LTLAtomic left = new LTLAtomic(Optional.of("a"), Optional.empty());
        LTLAtomic right = new LTLAtomic(Optional.empty(), Optional.of("p"));
        List<LTLFormula> expectedList = Arrays.asList(
                left, right,
                new LTLOr(left, right),
                new LTLOr(left, left),
                new LTLImply(left, right),
                new LTLAnd(left, right),
                new LTLNext(left, true),
                new LTLGlobally(right),
                new LTLEventually(left),
                new LTLSub(new LTLGlobally(right), 0, 2),
                new LTLSub(new LTLEventually(left), 10, 20),
                new LTLUntil(left, right),
                new LTLRelease(left, right)
        );

        assert inputs.size() == expectedList.size();

        for (int i = 0; i < inputs.size(); i++) {
            LTLFormula result = factory.parse(inputs.get(i));
            assertEquals(inputs.get(i), result.toString());
            assertEquals(expectedList.get(i), result);
            assertEquals(expectedList.get(i).toString(), inputs.get(i));
        }
    }

    @Test
    void toAbstractStringTest() {
        List<String> inputs = Arrays.asList(
                "input == a ",
                "output == p ",
                "( input == a  ) || ( output == p  )",
                "input == a ",
                "( input == a  ) -> ( output == p  )",
                "( input == a  ) && ( output == p  )",
                "X ( input == a  )",
                "[] ( output == p  )",
                "<> ( input == a  )",
                //" []_[0, 2] ( output == p  )",
                //" <>_[1, 3] ( input == a  )",
                "( input == a  ) U ( output == p  )", // Until
                "( input == a  ) R ( output == p  )" // Release
        );
        LTLAtomic left = new LTLAtomic(Optional.of("a"), Optional.empty());
        LTLAtomic right = new LTLAtomic(Optional.empty(), Optional.of("p"));
        List<LTLFormula> expectedList = Arrays.asList(
                left, right,
                new LTLOr(left, right),
                new LTLOr(left, left),
                new LTLImply(left, right),
                new LTLAnd(left, right),
                new LTLNext(left, true),
                new LTLGlobally(right),
                new LTLEventually(left),
                //new LTLSub(new LTLGlobally(right), 0, 2),
                //new LTLSub(new LTLEventually(left), 10, 20),
                new LTLUntil(left, right),
                new LTLRelease(left, right)
        );

        assert inputs.size() == expectedList.size();

        for (String input : inputs) {
            LTLFormula result = factory.parse(input);
            assertEquals(input, result.toAbstractString().replaceAll("\"", ""));
        }
    }

    @Test
    void toAbstractStringWithNestedNegationInsideGlobally() {
        String input = "[] ( (! output == p) || (! output == q))";
        LTLFormula parsed = factory.parse(input);
        
        // Need to prepare the formula to set up atomic propositions properly
        LTLFormulaHelper.prepareFormula(parsed);
        
        String actual = parsed.toAbstractString().replaceAll("\"", "");
        // After the fix, the negations are resolved to their satisfying APs
        // The expected output should match what TemporalNotTest shows
        assertEquals("[] ( ( output == p ) || ( output == q ) )", actual);
    }

    @Test
    void toAbstractLTLStringTest() {
        List<String> inputs = Arrays.asList(
                "input == p ",
                "output == p ",
                "( input == p  ) || ( output == p  )",
                "( output == p ) || ( output == r  )",
                "( input == a  ) -> ( output == p  )",
                "( input == a  ) && ( ( output == p ) || ( output == q ))",
                "X ( ( input == a ) && ( output == p ) )",
                "[] ( output == p  )",
                "<> ( ( input == p ) && ( output == p )  )",
                // " []_[0, 2] ( output == p  )",
                //" <>_[1, 3] ( input == a  )",
                "( input == a  ) U ( output == p  )", // Until
                "( input == a  ) R ( output == p  )" // Release
        );
        Map<String, String> mapper = new HashMap<>();
        mapper.put("a", "");
        mapper.put("p", "q");
        mapper.put("q", "q");
        mapper.put("r", "r");
        List<String> expectedList = Arrays.asList(
                "input == p ",
                "output == q ",
                "( input == p ) || ( output == q )",
                "( output == q ) || ( output == r )",
                "( input == a ) -> ( output == q )",
                "( input == a ) && ( output == q )",
                "X ( ( input == a ) && ( output == q ) )",
                "[] ( output == q )",
                "<> ( ( input == p ) && ( output == q )  )",
                // " []_[0, 2] ( output == p  )",
                //" <>_[1, 3] ( input == a  )",
                "( input == a ) U ( output == q )", // Until
                "( input == a ) R ( output == q )" // Release
        );

        assert inputs.size() == expectedList.size();

        for (int i = 0; i < inputs.size(); i++) {
            LTLFormula inputFormula = factory.parse(inputs.get(i));
            // inputFormula.mapWithSGA(mapper);
            // System.out.println("debug:" + inputFormula.toAbstractString());
            LTLFormula expectedFormula = factory.parse(expectedList.get(i));
            LTLFormula resultFormula = factory.parse(inputFormula.toAbstractLTLString(mapper).replaceAll("\"", ""));
            assertEquals(expectedFormula, resultFormula);
        }
    }

    @Nested
    class StrictParsing {
        @Test
        void lexerErrorsAreRejected() {
            // Quoted symbols are outside the grammar. They must not be silently parsed as other symbols.
            assertThrows(IllegalArgumentException.class, () -> factory.parse("output == \"p\""));
            assertThrows(IllegalArgumentException.class, () -> factory.parse("[] (input == \"a\" -> output == p)"));
            assertThrows(IllegalArgumentException.class, () -> factory.parse("output == p$"));
        }

        @Test
        void parserErrorsAreRejected() {
            assertThrows(IllegalArgumentException.class, () -> factory.parse(""));
            assertThrows(IllegalArgumentException.class, () -> factory.parse("output =="));
            assertThrows(IllegalArgumentException.class, () -> factory.parse("(input == a"));
            assertThrows(IllegalArgumentException.class, () -> factory.parse("input == a &&"));
            assertThrows(IllegalArgumentException.class, () -> factory.parse("[]_[0, ] (output == p)"));
        }

        @Test
        void trailingTokensAreRejected() {
            assertThrows(IllegalArgumentException.class, () -> factory.parse("input == a input == b"));
            assertThrows(IllegalArgumentException.class, () -> factory.parse("input == a )"));
            assertThrows(IllegalArgumentException.class, () -> factory.parse("[] (output == p) X"));
        }

        @Test
        void validFormulasAreAccepted() {
            assertDoesNotThrow(() -> factory.parse("[] ((input == a && output == p) -> X (output == q))"));
            assertDoesNotThrow(() -> factory.parse("  alw_[0, 2] (ev (output == p))  "));
        }
    }
}
