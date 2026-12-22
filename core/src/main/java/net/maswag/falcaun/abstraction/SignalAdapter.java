package net.maswag.falcaun.abstraction;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;

import lombok.Getter;
import lombok.extern.slf4j.Slf4j;
import net.automatalib.alphabet.Alphabet;
import net.maswag.falcaun.signal.IOSignalPiece;


/**
 * I/O Mapper between abstract/concrete signals using InputMapper and OutputMapper.
 * <p>
 * Delegates input concretization and alphabet construction to {@link InputMapper}
 * and discretizes outputs using the thresholds in {@link OutputMapper}.
 *
 * @author Masaki Waga {@literal <masakiwaga@gmail.com>}
 */
@Slf4j
public class SignalAdapter implements ComponentWiseSignalDiscretizer {
    private final InputMapper inputMapper;
    @Getter
    private final List<Character> largestOutputs;
    @Getter
    private final List<List<Character>> abstractOutputs;
    private final List<List<Double>> concreteOutputs;

    /**
     * Constructor for SignalAdapter without SignalMapper.
     *
     * @param inputMapper  The InputMapper for mapping abstract inputs to concrete inputs.
     * @param outputMapper The OutputMapper for mapping concrete outputs to abstract outputs.
     */
    public SignalAdapter(InputMapper inputMapper, OutputMapper outputMapper) {
        this.inputMapper = inputMapper;
        this.largestOutputs = outputMapper.getLargest();

        abstractOutputs = new ArrayList<>();
        concreteOutputs = new ArrayList<>();

        for (Map<Character, Double> entry : outputMapper.getOutputMapper()) {
            ArrayList<Character> cList = new ArrayList<>();
            ArrayList<Double> dList = new ArrayList<>();

            // Sort the entry by value and add keys and values to cList and dList in sorted order
            entry.entrySet()
                    .stream()
                    .sorted(Map.Entry.comparingByValue())
                    .forEachOrdered(e -> {
                        cList.add(e.getKey());
                        dList.add(e.getValue());
                    });

            assert cList.size() == dList.size();
            abstractOutputs.add(cList);
            concreteOutputs.add(dList);
        }
    }

    @Override
    public List<Double> mapInput(String s) {
        return inputMapper.mapInput(s);
    }

    @Override
    public String mapOutput(IOSignalPiece<List<Double>> concreteIO) {
        // Handle empty output mapper case
        if (concreteOutputs.isEmpty()) {
            return "";
        }

        List<Double> concreteOutput = this.mapConcrete(concreteIO);

        if (concreteOutput.size() != this.concreteOutputs.size()) {
            throw new IllegalArgumentException(
                    "Concrete output size does not match expected size: " + concreteOutput.size() + " != " + concreteOutputs.size()
            );
        }
        StringBuilder result = new StringBuilder(concreteOutputs.size());

        // Process each dimension of the output
        for (int i = 0; i < concreteOutput.size(); i++) {
            double cOuti = concreteOutput.get(i);

            int searchResult = Collections.binarySearch(concreteOutputs.get(i), cOuti);
            int index = searchResult >= 0 ? searchResult : ~searchResult;
            if (index >= abstractOutputs.get(i).size()) {
                result.append(this.largestOutputs.get(i));
            } else {
                result.append(abstractOutputs.get(i).get(index));
            }
        }

        return result.toString();
    }

    @Override
    public Alphabet<String> constructAbstractAlphabet() {
        return inputMapper.constructAbstractAlphabet();
    }

    @Override
    public Alphabet<List<Double>> constructConcreteAlphabet() {
        return inputMapper.constructConcreteAlphabet();
    }
}