package net.maswag.falcaun.oracle;

import com.google.common.collect.AbstractIterator;
import com.google.common.collect.Iterators;
import com.google.common.collect.Streams;
import de.learnlib.oracle.EquivalenceOracle;
import de.learnlib.oracle.equivalence.AbstractTestWordEQOracle;
import net.automatalib.automaton.transducer.MealyMachine;
import net.automatalib.word.Word;

import java.util.ArrayDeque;
import java.util.Collection;
import java.util.Deque;
import java.util.Iterator;
import java.util.List;
import java.util.Objects;
import java.util.Random;
import java.util.function.Function;
import java.util.stream.IntStream;
import java.util.stream.Stream;

/**
 * Equivalence oracles testing nonempty words in the admissible language of a {@link NumericMembershipOracle}.
 * <p>
 * These are the counterparts of {@link de.learnlib.oracle.equivalence.MealyRandomWordsEQOracle} and
 * {@link de.learnlib.oracle.equivalence.MealyCompleteExplorationEQOracle} for a restricted admissible language. They
 * do not waste the tests for the words that cannot be executed. Consequently, they do not test that the inputs not
 * enabled are actually disabled in the hypothesis. The learning algorithm and the Wp-method test it by the totalized
 * membership queries.
 * <p>
 * An admissible word without any continuation is tested even if it is shorter than the minimum length because it has no
 * longer extension to be tested.
 */
public class AdmissibleWordsEQOracle extends AbstractTestWordEQOracle<MealyMachine<?, String, ?, String>, String, Word<String>>
        implements EquivalenceOracle.MealyEquivalenceOracle<String, String> {
    private final AdmissibleLanguage<String> language;
    private final Function<AdmissibleWordDecoder, Stream<Word<String>>> generator;

    private AdmissibleWordsEQOracle(NumericMembershipOracle memOracle, int batchSize,
                                    Function<AdmissibleWordDecoder, Stream<Word<String>>> generator) {
        super(memOracle, batchSize);
        this.language = memOracle.getAdmissibleLanguage();
        this.generator = generator;
    }

    /**
     * Returns an equivalence oracle testing random words. The length of each word is chosen uniformly, and then each
     * input is chosen uniformly from the enabled inputs. The same word is tested only once for each hypothesis.
     *
     * @param minLength the minimum length of the words, except for the words without any continuation
     * @param maxLength the maximum length of the words
     * @param maxTests  the number of the words generated for each hypothesis, including the duplicated ones
     * @param batchSize the number of the membership queries processed at once
     */
    public static AdmissibleWordsEQOracle randomWords(NumericMembershipOracle memOracle, int minLength, int maxLength,
                                                      int maxTests, Random random, int batchSize) {
        return new AdmissibleWordsEQOracle(memOracle, batchSize, decoder ->
                Stream.generate(() -> decoder.sample(random, minLength + random.nextInt(maxLength - minLength + 1)))
                        .limit(maxTests).filter(Objects::nonNull).distinct());
    }

    /**
     * Returns an equivalence oracle testing all the admissible words of the given lengths, in the order of the lengths
     * and the alphabet. The admissible words without any continuation shorter than {@code minDepth} are tested together
     * with the words of {@code minDepth}.
     *
     * @param minDepth  the minimum length of the words, except for the words without any continuation
     * @param maxDepth  the maximum length of the words
     * @param batchSize the number of the membership queries processed at once
     */
    public static AdmissibleWordsEQOracle completeExploration(NumericMembershipOracle memOracle, int minDepth,
                                                              int maxDepth, int batchSize) {
        final int from = Math.max(1, Math.min(minDepth, maxDepth));
        final int to = Math.max(minDepth, maxDepth);
        return new AdmissibleWordsEQOracle(memOracle, batchSize, decoder ->
                // Stream.flatMap would construct all the words of each length at once when the queries are batched
                Streams.stream(Iterators.concat(Iterators.transform(IntStream.rangeClosed(from, to).iterator(),
                        length -> words(decoder, length, length == from)))));
    }

    /** {@inheritDoc} */
    @Override
    public Stream<Word<String>> generateTestWords(MealyMachine<?, String, ?, String> hypothesis, Collection<? extends String> inputs) {
        return generator.apply(new AdmissibleWordDecoder(language, inputs, LengthMode.BOUNDED));
    }

    /**
     * Enumerates the admissible words of the given length lazily by the depth-first search.
     *
     * @param withDeadEnds whether the shorter nonempty words without any continuation are also enumerated
     */
    private static Iterator<Word<String>> words(AdmissibleWordDecoder decoder, int length, boolean withDeadEnds) {
        final Deque<Word<String>> stack = new ArrayDeque<>(List.of(Word.epsilon()));
        return new AbstractIterator<>() {
            @Override
            protected Word<String> computeNext() {
                while (!stack.isEmpty()) {
                    final Word<String> word = stack.pop();
                    final List<String> eligible = decoder.eligibleInputs(word, length);
                    for (String input : eligible.reversed()) {
                        stack.push(word.append(input));
                    }
                    if (word.length() == length || (withDeadEnds && eligible.isEmpty() && !word.isEmpty())) {
                        return word;
                    }
                }
                return endOfData();
            }
        };
    }
}
