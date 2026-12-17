package net.maswag.falcaun.oracle;

import net.automatalib.alphabet.Alphabet;
import net.automatalib.automaton.concept.InputAlphabetHolder;
import net.automatalib.automaton.fsa.DFA;
import net.automatalib.automaton.fsa.impl.CompactDFA;
import net.automatalib.util.automaton.fsa.DFAs;
import net.automatalib.word.Word;
import org.jetbrains.annotations.Nullable;

import java.util.Collection;
import java.util.Collections;

/**
 * The {@link AdmissibleLanguage} recognized by a DFA of AutomataLib.
 * <p>
 * The DFA may be partial or complete: it is normalized by {@link DFAs#trim(DFA, Alphabet)}, which removes the
 * unreachable states and the states that cannot reach an accepting state, e.g., a rejecting sink. Without the
 * normalization, a transition to a rejecting sink would be confused with an enabled input. The given DFA is copied, so
 * its later modifications do not change this language.
 * <p>
 * The inputs not in the alphabet of the DFA are never enabled.
 *
 * @param <I> the type of the input symbols
 */
public class DFAAdmissibleLanguage<I> implements AdmissibleLanguage<I> {
    /**
     * The trimmed partial DFA. All its states are accepting because the language is prefix-closed.
     */
    private final CompactDFA<I> dfa;

    /**
     * Constructs the language of a DFA holding its input alphabet, e.g., {@link CompactDFA}.
     *
     * @param dfa a DFA recognizing a prefix-closed language containing the empty word
     * @throws IllegalArgumentException if the language of {@code dfa} does not contain the empty word or is not
     *                                  prefix-closed
     */
    public <S, A extends DFA<S, I> & InputAlphabetHolder<I>> DFAAdmissibleLanguage(A dfa) {
        this(dfa, dfa.getInputAlphabet());
    }

    /**
     * @param dfa      a DFA recognizing a prefix-closed language containing the empty word
     * @param alphabet the input alphabet of {@code dfa}
     * @throws IllegalArgumentException if the language of {@code dfa} does not contain the empty word or is not
     *                                  prefix-closed
     */
    public DFAAdmissibleLanguage(DFA<?, I> dfa, Alphabet<I> alphabet) {
        this.dfa = DFAs.trim(dfa, alphabet);
        if (!this.dfa.accepts(Word.epsilon())) {
            throw new IllegalArgumentException("The admissible language must contain the empty word");
        }
        if (!DFAs.isPrefixClosed(this.dfa, alphabet)) {
            throw new IllegalArgumentException("The admissible language must be prefix-closed");
        }
    }

    /**
     * {@inheritDoc}
     * <p>
     * This is empty if {@code prefix} is not admissible.
     */
    @Override
    public Collection<I> enabledInputs(Word<I> prefix) {
        Integer state = dfa.getInitialState();
        for (int i = 0; i < prefix.length() && state != null; i++) {
            state = successor(state, prefix.getSymbol(i));
        }
        return state == null ? Collections.emptyList() : dfa.getLocalInputs(state);
    }

    /**
     * {@inheritDoc}
     */
    @Override
    public Word<I> longestAdmissiblePrefix(Word<I> word) {
        Integer state = dfa.getInitialState();
        for (int length = 0; length < word.length(); length++) {
            state = successor(state, word.getSymbol(length));
            if (state == null) {
                return word.prefix(length);
            }
        }
        return word;
    }

    /**
     * @return the initial state of the trimmed DFA. Two words reaching the same state have the same continuations.
     */
    Integer initialState() {
        return dfa.getInitialState();
    }

    /**
     * @return the inputs enabled at a state of the trimmed DFA
     */
    Collection<I> enabledInputs(Integer state) {
        return dfa.getLocalInputs(state);
    }

    /**
     * @return the next state, or null if the input is not enabled
     */
    @Nullable
    Integer successor(Integer state, I input) {
        // AutomataLib throws an exception for the symbols not in the alphabet
        return dfa.getInputAlphabet().containsSymbol(input) ? dfa.getSuccessor(state, input) : null;
    }
}
