package net.maswag.falcaun.oracle;

import de.learnlib.oracle.PropertyOracle;
import net.automatalib.word.Word;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Random;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;

/**
 * <p>HillClimbingEQOracle class.</p>
 *
 * @author Masaki Waga {@literal <masakiwaga@gmail.com>}
 */
public class HillClimbingEQOracle extends AbstractSelectEQOracle {
    public HillClimbingEQOracle(RobustnessOracle memOracle, int length, Random random, int maxTests, int generationSize, int childrenSize, boolean resetWord) {
        super(memOracle, length, random, maxTests, generationSize, childrenSize, resetWord);
    }

    public HillClimbingEQOracle(RobustnessOracle memOracle, int length, Random random, int maxTests, int generationSize, int childrenSize, boolean resetWord, PropertyOracle.MealyPropertyOracle<String, String, String> ltlOracle) {
        super(memOracle, length, random, maxTests, generationSize, childrenSize, resetWord, ltlOracle);
    }

    /** {@inheritDoc} */
    @Override
    protected List<Word<String>> createNextGeneration(List<Word<String>> goodSamples) {
        return goodSamples.stream().flatMap(w -> neighborhoodStream(w).limit(this.childrenSize)).collect(Collectors.toList());
    }

    /**
     * Generate the stream returning the neighborhood of the given word
     * <p>
     * A neighbor is obtained by replacing one input with another input eligible after the same prefix. If the admissible
     * language is restricted, the inputs after it are chosen again by their indices in the eligible inputs, so all the
     * neighbors are admissible. Otherwise, the other inputs are unchanged. The neighbors are distinct, and the
     * neighborhood is empty if there is no other input at any index.
     *
     * @param input the input word
     * @return the stream returning the neighborhood of the given word
     */
    Stream<Word<String>> neighborhoodStream(Word<String> input) {
        List<Integer> indices = IntStream.range(0, input.length()).boxed().collect(Collectors.toList());
        Collections.shuffle(indices, this.random);
        return indices.stream().flatMap(
                index -> {
                    List<String> choices = new ArrayList<>(eligibleInputs(input.prefix(index)));
                    Collections.shuffle(choices, this.random);
                    return choices.stream().filter(s -> !s.equals(input.getSymbol(index)))
                            .map(s -> replaceInput(input, index, s));
                });
    }
}
