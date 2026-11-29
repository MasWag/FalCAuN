package net.maswag.falcaun.temporal;

import org.antlr.v4.runtime.BaseErrorListener;
import org.antlr.v4.runtime.CharStream;
import org.antlr.v4.runtime.CharStreams;
import org.antlr.v4.runtime.CommonTokenStream;
import org.antlr.v4.runtime.RecognitionException;
import org.antlr.v4.runtime.Recognizer;
import org.antlr.v4.runtime.Token;
import org.antlr.v4.runtime.tree.ParseTree;

import net.maswag.falcaun.temporal.TemporalLogic.LTLFormula;
import net.maswag.falcaun.temporal.TemporalLogic.STLCost;
import net.maswag.falcaun.temporal.parser.LTLVisitor;
import net.maswag.falcaun.temporal.parser.LTLLexer;
import net.maswag.falcaun.temporal.parser.LTLParser;

/**
 * This class provides a method to parse an LTL (Linear Temporal Logic) formula.
 * The format is compatible with LTSmin. Its parser is generated using ANTLR.
 *
 * @see TemporalLogic
 *
 */
public class LTLFactory {
    /**
     * Rejects malformed LTL formulas, e.g., quoted symbols such as {@code output == "p"}, instead of letting ANTLR
     * silently recover from the syntax error.
     */
    private static final BaseErrorListener THROWING_ERROR_LISTENER = new BaseErrorListener() {
        @Override
        public void syntaxError(Recognizer<?, ?> recognizer, Object offendingSymbol,
                                int line, int charPositionInLine, String msg, RecognitionException e) {
            throw new IllegalArgumentException(
                    String.format("Invalid LTL formula at %d:%d: %s", line, charPositionInLine, msg), e);
        }
    };

    /**
     * <p>parse an LTL formula</p>
     *
     * @param formula a LTL formula as a string to parse
     * @return a {@link TemporalLogic.LTLFormula} object.
     * @throws IllegalArgumentException if the formula is syntactically invalid
     */
    public TemporalLogic.LTLFormula parse(String formula) {
        LTLVisitor<TemporalLogic.LTLFormula> visitor = new LTLVisitorImpl();
        CharStream stream = CharStreams.fromString(formula);
        LTLLexer lexer = new LTLLexer(stream);
        lexer.removeErrorListeners();
        lexer.addErrorListener(THROWING_ERROR_LISTENER);
        CommonTokenStream tokens = new CommonTokenStream(lexer);
        LTLParser parser = new LTLParser(tokens);
        parser.removeErrorListeners();
        parser.addErrorListener(THROWING_ERROR_LISTENER);
        ParseTree tree = parser.expr();
        // The grammar does not require EOF after expr; reject trailing input instead of ignoring it.
        Token trailing = parser.getCurrentToken();
        if (trailing.getType() != Token.EOF) {
            throw new IllegalArgumentException(String.format(
                    "Invalid LTL formula at %d:%d: unexpected trailing input '%s'",
                    trailing.getLine(), trailing.getCharPositionInLine(), trailing.getText()));
        }
        return visitor.visit(tree);
    }
}
