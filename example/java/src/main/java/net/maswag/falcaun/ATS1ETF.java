package net.maswag.falcaun;

import net.maswag.falcaun.abstraction.InputMapper;
import net.maswag.falcaun.abstraction.ProductInputMapper;
import net.maswag.falcaun.abstraction.ScalarInputMapper;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.TemporalLogic.STLCost;
import net.maswag.falcaun.signal.SimpleSignalMapper;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.temporal.StaticSTLList;
import net.maswag.falcaun.simulink.SimulinkSULVerifier;

import java.io.FileOutputStream;
import java.util.*;

/**
 * Generates ETF file of AT_S1
 */
public class ATS1ETF {
    public static void main(String[] args) throws Exception {
        /// Configure the output
        final String etfFileName = "/tmp/ATS1.etf";

        /// Configure Simulink
        String initScript = "cd ./src/resources/MATLAB/; initAT";
        final List<String> paramName = Arrays.asList("throttle", "brake");
        final double signalStep = 2.0;

        Map<Character, Double> throttleMapper = new HashMap<>();
        throttleMapper.put('a', 0.0);
        throttleMapper.put('f', 100.0);

        Map<Character, Double> brakeMapper = new HashMap<>();
        brakeMapper.put('a', 0.0);
        brakeMapper.put('h', 325.0);

        InputMapper inputMapper = new ProductInputMapper(List.of(
                new ScalarInputMapper(throttleMapper), new ScalarInputMapper(brakeMapper)));

        //{120, 160, 170, 200}.
        Map<Character, Double> velocityMapper = new HashMap<>();
        velocityMapper.put('a', 80.0);
        velocityMapper.put('b', 100.0);
        velocityMapper.put('c', 120.0);


        //{4500, 5000, 5200, 5500}.
        Map<Character, Double> rotationMapper = new HashMap<>();

        Map<Character, Double> gearMapper = new HashMap<>();

        List<Map<Character, Double>> outputMapper = Arrays.asList(velocityMapper, rotationMapper, gearMapper);

        List<Character> largest = new ArrayList<>(Arrays.asList('d', 'X', 'X'));

        NumericSULMapper mapper = new NumericSULMapper(inputMapper, largest, outputMapper, new SimpleSignalMapper());

        STLCost costFunc = new STLFactory().parse("alw(signal(0) <= 120.0)", inputMapper, outputMapper, largest);
        final var properties = new StaticSTLList<>(Collections.singletonList(costFunc));

        try (SimulinkSULVerifier verifier = new SimulinkSULVerifier(initScript, paramName, signalStep, 0.0025, properties, mapper);
             FileOutputStream stream = new FileOutputStream(etfFileName)) {
            verifier.addHillClimbingEQOracle(costFunc,
                    15,
                    new Random(),
                    500,
                    5,
                    15 * 4,
                    false);

            verifier.run();
            verifier.writeETFLearnedMealy(stream);
        }
    }
}
