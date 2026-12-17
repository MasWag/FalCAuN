package net.maswag.falcaun.oracle;

import net.automatalib.automaton.concept.StateLocalInput;
import net.automatalib.word.Word;

import java.util.Collection;
import java.util.List;
import java.util.Set;

/**
 * A prefix-closed language L &sube; &Sigma;* of the admissible input words, i.e., the input words that can be executed
 * by the system under learning (SUL).
 * <p>
 * The language is represented by the inputs enabled after each admissible word u, i.e.,
 * E(u) = { a &isin; &Sigma; | ua &isin; L }. The empty word is always admissible. A word is admissible if and only if
 * each of its letters is enabled after the prefix before it. Therefore, the represented language is prefix-closed by
 * construction, and a user-defined language can be given by a lambda expression:
 * <pre>{@code
 * // "place" is enabled only after "grasp"
 * AdmissibleLanguage<String> language = prefix ->
 *         !prefix.isEmpty() && prefix.lastSymbol().equals("grasp") ? List.of("place") : List.of("grasp");
 * }</pre>
 * {@link #enabledInputs(Word)} must be deterministic and must not execute the SUL.
 * <p>
 * This is a {@link StateLocalInput} of AutomataLib whose states are the admissible words.
 *
 * @param <I> the type of the input symbols
 * @see DFAAdmissibleLanguage
 * @see NumericMembershipOracle
 */
@FunctionalInterface
public interface AdmissibleLanguage<I> extends StateLocalInput<Word<I>, I> {
    /**
     * Returns the inputs enabled after an admissible word.
     *
     * @param prefix an admissible word. The result is unspecified if it is not admissible.
     * @return the inputs {@code a} such that {@code prefix} followed by {@code a} is admissible. It is empty if
     * {@code prefix} has no admissible continuation.
     */
    Collection<I> enabledInputs(Word<I> prefix);

    /**
     * {@inheritDoc}
     * <p>
     * This is the same as {@link #enabledInputs(Word)}.
     */
    @Override
    default Collection<I> getLocalInputs(Word<I> prefix) {
        return enabledInputs(prefix);
    }

    /**
     * @return {@code true} if and only if the word is in this language
     */
    default boolean isAdmissible(Word<I> word) {
        return longestAdmissiblePrefix(word).length() == word.length();
    }

    /**
     * Returns the longest prefix of the word in this language. It is the empty word if the first letter is not enabled.
     */
    default Word<I> longestAdmissiblePrefix(Word<I> word) {
        for (int length = 0; length < word.length(); length++) {
            if (!enabledInputs(word.prefix(length)).contains(word.getSymbol(length))) {
                return word.prefix(length);
            }
        }
        return word;
    }

    /**
     * Returns whether this language is known to contain all the words over the alphabet. This may be {@code false} for a
     * language that happens to contain all of them.
     *
     * @param alphabet the input alphabet
     */
    default boolean isUnrestricted(Collection<? extends I> alphabet) {
        return false;
    }

    /**
     * Returns the language &Sigma;* of all the words over an alphabet. The inputs not in the alphabet are never enabled.
     *
     * @param alphabet the input alphabet &Sigma;
     */
    static <I> AdmissibleLanguage<I> unrestricted(Collection<? extends I> alphabet) {
        final Set<I> inputs = Set.copyOf(alphabet);
        return new AdmissibleLanguage<>() {
            @Override
            public Collection<I> enabledInputs(Word<I> prefix) {
                return inputs;
            }

            @Override
            public Word<I> longestAdmissiblePrefix(Word<I> word) {
                for (int length = 0; length < word.length(); length++) {
                    if (!inputs.contains(word.getSymbol(length))) {
                        return word.prefix(length);
                    }
                }
                return word;
            }

            @Override
            public boolean isUnrestricted(Collection<? extends I> alphabet) {
                return inputs.containsAll(alphabet);
            }
        };
    }
}
