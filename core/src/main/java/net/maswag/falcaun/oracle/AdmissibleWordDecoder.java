package net.maswag.falcaun.oracle;

import net.automatalib.word.Word;
import net.automatalib.word.WordBuilder;
import org.jetbrains.annotations.Nullable;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Deque;
import java.util.HashMap;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Random;
import java.util.function.IntBinaryOperator;

/**
 * Constructs nonempty admissible words from sequences of integers or random numbers.
 * <p>
 * This is the only place where the equivalence oracles choose the inputs, so that all the candidates are admissible
 * before they are executed. After each prefix u, the eligible inputs are the inputs of the configured alphabet enabled
 * by {@link AdmissibleLanguage#enabledInputs}, in the order of the alphabet. The hypothesis is not used because it may
 * be wrong. An integer g, called a gene, chooses the {@code floorMod(g, d)}-th of the d eligible inputs. Thus, the same
 * gene may choose different inputs after different prefixes, and any sequence of integers represents an admissible word.
 * <p>
 * The {@link LengthMode} decides when a word ends. With {@link LengthMode#BOUNDED}, a word ends at the given length or
 * when no input is eligible. With {@link LengthMode#EXACT}, the inputs after which the word cannot have the given length
 * are not eligible, either.
 * <p>
 * <b>Cost.</b> For an unrestricted language and for a {@link DFAAdmissibleLanguage}, the eligible inputs are cached, and
 * the size of the cache is linear in the numbers of the states and the remaining lengths. For the other languages, the
 * states are the prefixes. With {@link LengthMode#BOUNDED}, {@link AdmissibleLanguage#enabledInputs} is called for each
 * choice, and nothing is cached. With {@link LengthMode#EXACT}, the results are cached for each prefix, and all the
 * admissible prefixes up to the given length may be visited, i.e., O(|&Sigma;|<sup>n</sup>) prefixes in the worst case.
 * The search stops at the first completion, so this happens only if there are many dead ends.
 * <p>
 * This class is not thread safe.
 */
final class AdmissibleWordDecoder {
    /**
     * The states of a language, where the admissible words with the same state have the same continuations. A state must
     * have {@code equals} and {@code hashCode}.
     */
    private interface States {
        Object initial();

        Collection<String> enabledInputs(Object state);

        Object successor(Object state, String input);
    }

    /**
     * @param remaining the remaining length, or 0 if the eligible inputs do not depend on it
     */
    private record Position(Object state, int remaining) {
    }

    /**
     * A position in the search for a completion and its inputs not searched yet
     */
    private record Branch(Position position, Iterator<String> inputs) {
    }

    private final AdmissibleLanguage<String> language;
    private final List<String> alphabet;
    private final LengthMode mode;
    private final boolean unrestricted;
    private final States states;
    private final Map<Position, List<String>> eligibleInputs = new HashMap<>();
    /**
     * Whether a word of exactly the remaining length is admissible from the state
     */
    private final Map<Position, Boolean> completable = new HashMap<>();

    /**
     * @param language the admissible language
     * @param alphabet the inputs to be used. The inputs not in it are not used even if they are enabled.
     * @param mode     the interpretation of the length
     */
    AdmissibleWordDecoder(AdmissibleLanguage<String> language, Collection<? extends String> alphabet, LengthMode mode) {
        this.language = language;
        this.alphabet = List.copyOf(alphabet);
        this.mode = mode;
        this.unrestricted = language.isUnrestricted(this.alphabet);
        this.states = unrestricted ? constantState(this.alphabet)
                : language instanceof DFAAdmissibleLanguage<String> dfa ? dfaStates(dfa) : prefixes(language);
    }

    private static States constantState(List<String> alphabet) {
        return new States() {
            @Override
            public Object initial() {
                return 0;
            }

            @Override
            public Collection<String> enabledInputs(Object state) {
                return alphabet;
            }

            @Override
            public Object successor(Object state, String input) {
                return state;
            }
        };
    }

    private static States dfaStates(DFAAdmissibleLanguage<String> language) {
        return new States() {
            @Override
            public Object initial() {
                return language.initialState();
            }

            @Override
            public Collection<String> enabledInputs(Object state) {
                return language.enabledInputs((Integer) state);
            }

            @Override
            public Object successor(Object state, String input) {
                return language.successor((Integer) state, input);
            }
        };
    }

    @SuppressWarnings("unchecked")
    private static States prefixes(AdmissibleLanguage<String> language) {
        return new States() {
            @Override
            public Object initial() {
                return Word.<String>epsilon();
            }

            @Override
            public Collection<String> enabledInputs(Object state) {
                return language.enabledInputs((Word<String>) state);
            }

            @Override
            public Object successor(Object state, String input) {
                return ((Word<String>) state).append(input);
            }
        };
    }

    /**
     * Returns a decoder for the words evaluated by a {@link RobustnessOracle}.
     *
     * @param previous  the decoder returned by the previous call, which is reused with its caches if the arguments are
     *                  the same, or null
     * @param memOracle the oracle evaluating the words. If it is null, i.e., if the words are not evaluated, all the
     *                  words are admissible.
     */
    static AdmissibleWordDecoder of(@Nullable AdmissibleWordDecoder previous, @Nullable RobustnessOracle memOracle,
                                    List<? extends String> alphabet, LengthMode mode) {
        final AdmissibleLanguage<String> language =
                memOracle == null ? AdmissibleLanguage.unrestricted(alphabet) : memOracle.getAdmissibleLanguage();
        return previous != null && previous.language == language && previous.mode == mode && previous.alphabet.equals(alphabet)
                ? previous : new AdmissibleWordDecoder(language, alphabet, mode);
    }

    /**
     * @return whether all the words over the alphabet are known to be admissible
     */
    boolean isUnrestricted() {
        return unrestricted;
    }

    /**
     * Returns whether there is a word to be constructed. It is {@code false} if the length is not positive, if only the
     * empty word is admissible, or if no admissible word has the given length with {@link LengthMode#EXACT}.
     */
    boolean hasCandidate(int length) {
        return !new Cursor(length).eligible().isEmpty();
    }

    /**
     * Returns whether there is exactly one word to be constructed.
     */
    boolean isForced(int length) {
        Cursor cursor = new Cursor(length);
        if (cursor.eligible().isEmpty()) {
            return false;
        }
        while (cursor.eligible().size() == 1) {
            cursor.append(cursor.eligible().get(0));
        }
        return cursor.eligible().isEmpty();
    }

    /**
     * Returns the eligible inputs after a prefix.
     *
     * @param prefix an admissible word over the alphabet
     * @param length the length of the words to be constructed
     */
    List<String> eligibleInputs(Word<String> prefix, int length) {
        Cursor cursor = new Cursor(length);
        prefix.forEach(cursor::append);
        return cursor.eligible();
    }

    /**
     * Returns the word chosen by the genes. The genes after the end of the word are ignored, and the missing genes are 0.
     *
     * @return the word, or null if there is no candidate
     */
    @Nullable
    Word<String> decode(List<Integer> genes, int length) {
        return complete(new Cursor(length), (index, choices) -> index < genes.size() ? Math.floorMod(genes.get(index), choices) : 0);
    }

    /**
     * Returns a word such that each input is chosen uniformly from the eligible inputs. One random number is drawn for
     * each input, also if there is only one eligible input.
     *
     * @return the word, or null if there is no candidate
     */
    @Nullable
    Word<String> sample(Random random, int length) {
        return complete(new Cursor(length), (index, choices) -> random.nextInt(choices));
    }

    /**
     * Returns the genes of a word constructed by this decoder with the same length, i.e., the indices of its inputs in
     * the eligible inputs.
     *
     * @throws IllegalArgumentException if the word cannot be constructed
     */
    List<Integer> encode(Word<String> word, int length) {
        List<Integer> genes = new ArrayList<>(word.length());
        Cursor cursor = new Cursor(length);
        for (String input : word) {
            int gene = cursor.eligible().indexOf(input);
            if (gene < 0) {
                throw new IllegalArgumentException("The word is not a candidate of length " + length + ": " + word);
            }
            genes.add(gene);
            cursor.append(input);
        }
        return genes;
    }

    /**
     * Replaces an input of a word, and then chooses the following inputs by the genes of the original word. The missing
     * genes are 0 if the word can now be longer.
     * <p>
     * If the language is unrestricted, only the input at {@code index} is changed.
     *
     * @param word   a word constructed by this decoder with the same length
     * @param index  the index of the replaced input
     * @param input  an input eligible after the prefix of {@code word} before {@code index}
     * @param length the length of the words to be constructed
     */
    Word<String> replace(Word<String> word, int index, String input, int length) {
        if (unrestricted) {
            return word.prefix(index).append(input).concat(word.subWord(index + 1));
        }
        List<Integer> genes = encode(word, length);
        Cursor cursor = new Cursor(length);
        word.prefix(index).forEach(cursor::append);
        cursor.append(input);
        return complete(cursor, (i, choices) -> i < genes.size() ? Math.floorMod(genes.get(i), choices) : 0);
    }

    /**
     * Extends the word of a cursor until no input is eligible.
     *
     * @param choice returns the index of the chosen input from the length of the prefix and the number of the choices
     * @return the word, or null if it is empty
     */
    @Nullable
    private static Word<String> complete(Cursor cursor, IntBinaryOperator choice) {
        for (List<String> eligible = cursor.eligible(); !eligible.isEmpty(); eligible = cursor.eligible()) {
            cursor.append(eligible.get(choice.applyAsInt(cursor.word.size(), eligible.size())));
        }
        return cursor.word.isEmpty() ? null : cursor.word.toWord();
    }

    /**
     * Returns a cursor at the empty word to construct a word step by step.
     *
     * @param length the length of the words to be constructed
     */
    Cursor cursor(int length) {
        return new Cursor(length);
    }

    /**
     * An admissible word under construction
     */
    final class Cursor {
        private final WordBuilder<String> word = new WordBuilder<>();
        private final int length;
        private Object state = states.initial();

        private Cursor(int length) {
            this.length = length;
        }

        /**
         * Returns the inputs that can be appended, in the order of the alphabet. It is empty at the end of the word.
         */
        List<String> eligible() {
            return eligibleInputs(state, length - word.size());
        }

        /**
         * @return the word constructed so far
         */
        Word<String> word() {
            return word.toWord();
        }

        /**
         * @param input one of {@link #eligible()}
         */
        void append(String input) {
            state = states.successor(state, input);
            word.append(input);
        }
    }

    /**
     * @param remaining the remaining length, which decreases by one for each input
     */
    private List<String> eligibleInputs(Object state, int remaining) {
        if (remaining <= 0) {
            return List.of();
        }
        if (mode == LengthMode.BOUNDED && state instanceof Word) {
            // A cache for each prefix would be too large, e.g., for a long random walk
            return enabledInputs(state);
        }
        final Position key = new Position(state, mode == LengthMode.EXACT ? remaining : 0);
        List<String> result = eligibleInputs.get(key);
        if (result == null) {
            result = enabledInputs(state).stream()
                    .filter(input -> mode == LengthMode.BOUNDED || isCompletable(states.successor(state, input), remaining - 1))
                    .toList();
            eligibleInputs.put(key, result);
        }
        return result;
    }

    /**
     * Returns the enabled inputs in the alphabet, in the order of the alphabet.
     */
    private List<String> enabledInputs(Object state) {
        final Collection<String> enabled = states.enabledInputs(state);
        return alphabet.stream().filter(enabled::contains).toList();
    }

    /**
     * Returns whether a state has an admissible continuation of exactly the given length over the alphabet.
     */
    private boolean isCompletable(Object state, int remaining) {
        if (remaining == 0 || unrestricted) {
            return true;
        }
        final Position root = new Position(state, remaining);
        final Boolean cached = completable.get(root);
        if (cached != null) {
            return cached;
        }
        // The depth-first search with an explicit stack because its depth is the remaining length. The remaining length
        // of each position in the stack is one less than that of the position below it.
        final Deque<Branch> stack = new ArrayDeque<>();
        stack.push(new Branch(root, enabledInputs(state).iterator()));
        while (!stack.isEmpty()) {
            final Branch branch = stack.peek();
            if (!branch.inputs.hasNext()) {
                completable.put(branch.position, false);
                stack.pop();
                continue;
            }
            final Position next = new Position(states.successor(branch.position.state, branch.inputs.next()), branch.position.remaining - 1);
            final Boolean known = next.remaining == 0 ? Boolean.TRUE : completable.get(next);
            if (known == null) {
                stack.push(new Branch(next, enabledInputs(next.state).iterator()));
            } else if (known) {
                // All the positions in the stack have this completion
                stack.forEach(ancestor -> completable.put(ancestor.position, true));
                return true;
            }
        }
        return false;
    }
}
