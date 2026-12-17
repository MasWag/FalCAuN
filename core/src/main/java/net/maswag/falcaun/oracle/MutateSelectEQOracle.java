package net.maswag.falcaun.oracle;

import net.automatalib.word.Word;

import java.util.ArrayList;
import java.util.List;
import java.util.Random;
import java.util.stream.Collectors;
import java.util.stream.IntStream;

/**
 * <p>MutateSelectEQOracle class.</p>
 *
 * @author Masaki Waga {@literal <masakiwaga@gmail.com>}
 */
public class MutateSelectEQOracle extends AbstractSelectEQOracle {
    private int changeSize;

    public MutateSelectEQOracle(RobustnessOracle memOracle, int length, Random random, int maxTests, int generationSize, int childrenSize, boolean resetWord, int changeSize) {
        super(memOracle, length, random, maxTests, generationSize, childrenSize, resetWord);
        this.changeSize = changeSize;
    }

    /** {@inheritDoc} */
    protected List<Word<String>> createNextGeneration(List<Word<String>> goodSamples) {
        ArrayList<Word<String>> nextGeneration = new ArrayList<>(generationSize * childrenSize);

        for (Word<String> sample : goodSamples) {
            for (int i = 0; i < childrenSize; i++) {
                nextGeneration.add(mutateWord(sample, symbolList));
            }
        }
        return nextGeneration;
    }

    /**
     * Changes inputs of a word {@code changeSize} times.
     * <p>
     * If the admissible language is restricted, the indices with another eligible input are computed again for each
     * change because a change may affect all the following inputs. The word is returned as it is if there is none.
     */
    Word<String> mutateWord(Word<String> original, List<? extends String> symbolList) {
        return decoder().isUnrestricted() ? mutateFreely(original, symbolList) : mutateAdmissibly(original);
    }

    private Word<String> mutateAdmissibly(Word<String> original) {
        Word<String> result = original;
        for (int i = 0; i < changeSize; i++) {
            final Word<String> current = result;
            final List<Integer> indices = IntStream.range(0, current.length())
                    .filter(index -> eligibleInputs(current.prefix(index)).size() > 1).boxed().toList();
            if (indices.isEmpty()) {
                break;
            }
            final int changedIndex = indices.get(random.nextInt(indices.size()));
            final List<String> others = eligibleInputs(current.prefix(changedIndex)).stream()
                    .filter(input -> !input.equals(current.getSymbol(changedIndex))).toList();
            result = replaceInput(current, changedIndex, others.get(random.nextInt(others.size())));
        }
        return result;
    }

    private Word<String> mutateFreely(Word<String> original, List<? extends String> symbolList) {
        final int numSyms = symbolList.size();
        final List<String> result = original.stream().collect(Collectors.toList());

        for (int i = 0; i < changeSize; i++) {
            final int changedIndex = random.nextInt(result.size());

            int symidx = random.nextInt(numSyms);
            String sym = symbolList.get(symidx);
            result.set(changedIndex, sym);
        }

        return Word.fromList(result);
    }
}
