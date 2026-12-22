package net.maswag.falcaun.simulink;

import net.maswag.falcaun.abstraction.InputMapper;
import ch.qos.logback.classic.Level;
import ch.qos.logback.classic.Logger;
import lombok.extern.slf4j.Slf4j;
import net.automatalib.modelchecker.ltsmin.LTSminVersion;
import net.automatalib.modelchecker.ltsmin.AbstractLTSmin;
import net.automatalib.word.Word;
import net.maswag.falcaun.temporal.AdaptiveSTLList;
import net.maswag.falcaun.temporal.AdaptiveSTLUpdater;
import net.maswag.falcaun.ArgParser;
import net.maswag.falcaun.ArgParser.EquivType;
import net.maswag.falcaun.oracle.EQSearchProblem;
import net.maswag.falcaun.oracle.EQSteadyStateGeneticAlgorithm;
import net.maswag.falcaun.oracle.GAEQOracle;
import net.maswag.falcaun.abstraction.InputMapperReader;
import net.maswag.falcaun.abstraction.NumericSULMapper;
import net.maswag.falcaun.abstraction.OutputMapperReader;
import net.maswag.falcaun.signal.Signal;
import net.maswag.falcaun.temporal.StaticSTLList;
import net.maswag.falcaun.TimeMeasure;
import net.maswag.falcaun.verification.VerificationResult;
import net.maswag.falcaun.temporal.STLFactory;
import net.maswag.falcaun.temporal.TemporalLogic;

import org.apache.commons.cli.MissingOptionException;
import org.slf4j.LoggerFactory;

import java.io.FileOutputStream;
import java.io.FileWriter;
import java.nio.file.FileSystems;
import java.nio.file.Files;
import java.util.*;
import java.util.stream.Collectors;

/**
 * <p>FalCAuN class.</p>
 *
 * @author Masaki Waga {@literal <masakiwaga@gmail.com>}
 */
@Slf4j
public class FalCAuN {
    private static int generationSize = 5;
    private static int childrenSize = 15 * 4;
    private static boolean resetWord = false;

    private static void printEquivSetting(ArgParser argParser, List<TemporalLogic.STLCost> stl) {
        final EnumMap<EquivType, String> equivName = new EnumMap<>(EquivType.class);
        equivName.put(EquivType.SA, "Simulated Annealing");
        equivName.put(EquivType.RANDOM, "Random Test");
        equivName.put(EquivType.HC, "Hill Climbing");
        equivName.put(EquivType.GA, "Genetic Algorithm");

        EquivType equiv = argParser.getEquiv();
        String readableName = equivName.containsKey(equiv) ? equivName.get(equiv) : equiv.name();

        System.out.println(readableName + " is used");

        System.out.println("STL size: " + stl.size());
        System.out.println("Length: " + argParser.getLength());
        System.out.println("maxTest: " + argParser.getMaxTest());

        switch (equiv) {
            case SA:
                System.out.println("alpha:" + argParser.getAlpha());
            case HC:
                System.out.println("Generation size: " + generationSize);
                System.out.println("Children size:" + childrenSize);
                System.out.println("Reset word: " + resetWord);
                break;
            case GA:
                System.out.println("Population size: " + argParser.getPopulationSize());
                System.out.println("Crossover probability:" + argParser.getCrossoverProb());
                System.out.println("Mutation probability: " + argParser.getMutationProb());
                System.out.println("Selection kind: " + argParser.getSelectionKind());
                break;
            case WP:
                System.out.println("Maximum depth:" + argParser.getMaxDepth());
                break;
            case PURE_RANDOM:
            case RANDOM:
            default:
                break;
        }
    }

    /**
     * <p>main.</p>
     *
     * @param args an array of {@link java.lang.String} objects.
     * @throws java.lang.Exception if any.
     */
    public static void main(String[] args) throws Exception {
        // The MATLAB Engine API for Java is not bundled with FalCAuN. It must be supplied by the user's MATLAB installation.
        try {
            Class.forName("com.mathworks.engine.MatlabEngine", false, FalCAuN.class.getClassLoader());
        } catch (ClassNotFoundException e) {
            System.err.println("Error: The MATLAB Engine API for Java (com.mathworks.engine) is not in the classpath.");
            System.err.println("       Add $MATLAB_HOME/extern/engines/java/jar/engine.jar of your MATLAB installation to the classpath,");
            System.err.println("       for example, by running FalCAuN with the ./falcaun script.");
            System.exit(1);
        }
        ArgParser argParser = new ArgParser(args);
        if (argParser.isQuit()) {
            return;
        }

        if (!argParser.isVerbose()) {
            Logger MainLogger = (Logger) log;
            MainLogger.setLevel(Level.INFO);
            Logger LTSminVersionLogger = (Logger) LoggerFactory.getLogger(LTSminVersion.class);
            LTSminVersionLogger.setLevel(Level.INFO);
            Logger AbstractLTSminLogger = (Logger) LoggerFactory.getLogger(AbstractLTSmin.class);
            AbstractLTSminLogger.setLevel(Level.INFO);
            Logger EQSearchProblemLogger = (Logger) LoggerFactory.getLogger(EQSearchProblem.class);
            EQSearchProblemLogger.setLevel(Level.INFO);
            Logger GAEQOracleLogger = (Logger) LoggerFactory.getLogger(GAEQOracle.class);
            GAEQOracleLogger.setLevel(Level.INFO);
            Logger SimulinkSteadyStateGeneticAlgorithmLogger = (Logger) LoggerFactory.getLogger(EQSteadyStateGeneticAlgorithm.class);
            SimulinkSteadyStateGeneticAlgorithmLogger.setLevel(Level.INFO);
        }

        // Parse Simulink mapper
        InputMapper inputMapper = InputMapperReader.parse(argParser.getInputMapperFile());
        OutputMapperReader outputMapperReader = new OutputMapperReader(argParser.getOutputMapperFile());
        outputMapperReader.parse();
        List<Character> largest = outputMapperReader.getLargest();
        List<Map<Character, Double>> outputMapper = outputMapperReader.getOutputMapper();
        log.debug("InputMapper: {}", inputMapper);
        log.debug("OutputMapper: {}", outputMapper);
        log.debug("Largest: {}", largest);

        NumericSULMapper sulMapper = new NumericSULMapper(inputMapper, largest, outputMapper, argParser.getSigMap());

        // Parse STL formulas
        List<TemporalLogic.STLCost> stl;
        STLFactory factory = new STLFactory();
        if (argParser.getStlFormula() != null) {
            stl = Collections.singletonList(factory.parse(argParser.getStlFormula(), inputMapper, outputMapper, largest));
        } else if (argParser.getStlFile() != null) {
            stl = Files.lines(FileSystems.getDefault().getPath(argParser.getStlFile())).map(line ->
                    factory.parse(line, inputMapper, outputMapper, largest)).collect(Collectors.toList());
        } else {
            throw new MissingOptionException("STL formula is not given");
        }
        List<String> ltlString = new ArrayList<>(stl.size());
        for (TemporalLogic.STLCost fml : stl) {
            ltlString.add(fml.toAbstractString());
        }
        if (argParser.isVerbose()) {
            log.debug("STL formulas: " + stl);
            log.debug("LTL formulas: " + ltlString);
        }
        int maxLTLLength = ltlString.stream().map(String::length).max(Integer::compareTo).orElse(0);
        if (maxLTLLength >= 8194) {
            log.warn("Size of the longest LTL string is " + maxLTLLength + ". This is probably too long.");
        }

        AdaptiveSTLUpdater<List<Double>> adaptiveSTLUpdater;
        if (argParser.isAdaptiveSTL()) {
            log.info("adaptive STL updater is enabled");
            adaptiveSTLUpdater = new AdaptiveSTLList<>(stl, argParser.getLength());
        } else {
            log.info("adaptive STL updater is disabled");
            adaptiveSTLUpdater = new StaticSTLList<>(stl);
        }

        SimulinkSULVerifier verifier = new SimulinkSULVerifier(
                argParser.getInitScript(),
                argParser.getParamNames(),
                argParser.getStepTime(),
                argParser.getSimulinkSimulationStep(),
                adaptiveSTLUpdater,
                sulMapper);

        if (Objects.nonNull(argParser.getTimeout())) {
            if (argParser.isVerbose()) {
                log.debug("Timeout is set: " + argParser.getTimeout() + " seconds.");
            }
            verifier.setTimeout(argParser.getTimeout());
        } else {
            if (argParser.isVerbose()) {
                log.debug("Timeout is not set");
            }
        }
        EquivType equivMain = argParser.getEquiv();
        switch (equivMain) {
            case HC:
                verifier.addHillClimbingEQOracleAll(argParser.getLength(), new Random(), argParser.getMaxTest(), generationSize, childrenSize, resetWord);
                break;
            case WP:
                verifier.addWpMethodEQOracle(argParser.getMaxDepth());
                break;
            case RANDOM:
                verifier.addRandomWordEQOracle(argParser.getLength(), argParser.getLength(), argParser.getMaxTest(), new Random(), 1);
                break;
            case SA:
                verifier.addSAEQOracleAll(argParser.getLength(), new Random(), argParser.getMaxTest(), generationSize, childrenSize, resetWord, argParser.getAlpha());
                break;
            case GA:
                verifier.addGAEQOracleAll(argParser.getLength(), argParser.getMaxTest(), argParser.getSelectionKind(), argParser.getPopulationSize(), argParser.getCrossoverProb(), argParser.getMutationProb());
                break;
            case PURE_RANDOM:
                SimulinkRandomTester tester = new SimulinkRandomTester(
                        argParser.getInitScript(),
                        argParser.getParamNames(),
                        argParser.getLength(),
                        argParser.getStepTime(),
                        ltlString,
                        stl,
                        sulMapper);
                if (Objects.nonNull(argParser.getTimeout())) {
                    if (argParser.isVerbose()) {
                        log.debug("Timeout is set: " + argParser.getTimeout() + " seconds.");
                    }
                    tester.setTimeout(argParser.getTimeout());
                } else {
                    if (argParser.isVerbose()) {
                        log.debug("Timeout is not set");
                    }
                }
                log.info("Pure random started");
                long startTime = System.nanoTime();
                boolean result = tester.run();
                long endTime = System.nanoTime();
                log.info("Pure random finished");
                log.info("Pure random Elapsed Time: " + ((endTime - startTime) / 1000000000.0) + " [sec]");
                if (result) {
                    log.info("All the given properties are verified");
                } else {
                    log.info("The following properties are falsified");
                    for (int i = 0; i < tester.getCexInput().size(); i++) {
                        if (tester.getCexInput().get(i) != null) {
                            printResult(i, tester.getCexProperty(), tester.getCexConcreteInput(), tester.getCexInput(), tester.getCexOutput());
                        }
                    }
                }
                return;
            default:
                throw new IllegalStateException("Unsupported equivalence oracle: " + equivMain);
        }
        if (argParser.isVerbose()) {
            printEquivSetting(argParser, stl);
        }

        log.info("BBC started");
        TimeMeasure totalTime = new TimeMeasure();
        totalTime.start();
        VerificationResult<List<Double>> result = verifier.run();
        totalTime.stop();
        log.info("BBC finished");
        log.info("BBC Elapsed Time: " + totalTime.getSecond() + " [sec]");
        log.info("Simulink Execution: " + verifier.getSutExecutionCount() + " times");
        log.info("Simulink Execution Time: " + verifier.getSimulationTimeSecond() + " [sec]");
        log.info("Simulink Execution for Equivalence Testing: " + verifier.getEqEvaluationCount() + " times");

        log.info("BBC termination reason: " + result.reason());
        List<VerificationResult.Counterexample<List<Double>>> counterexamples = result.confirmedCounterexamples();
        if (counterexamples.isEmpty()) {
            log.info("No counterexample is found");
        } else {
            log.info("The following properties are falsified");
            List<TemporalLogic<List<Double>>> cexProperties = counterexamples.stream().map(VerificationResult.Counterexample::property).toList();
            List<Signal> cexConcreteInputs = counterexamples.stream().map(verifier::concreteInput).toList();
            List<Word<String>> cexAbstractInputs = counterexamples.stream().map(VerificationResult.Counterexample::abstractInput).toList();
            List<Word<String>> cexOutputs = counterexamples.stream().map(VerificationResult.Counterexample::sutOutput).toList();
            for (int i = 0; i < counterexamples.size(); i++) {
                printResult(i, cexProperties, cexConcreteInputs, cexAbstractInputs, cexOutputs);
            }
            log.info("Step time: " + argParser.getStepTime());
        }

        if (argParser.getDotFile() != null) {
            FileWriter writer = new FileWriter(argParser.getDotFile());
            verifier.writeDOTLearnedMealy(writer);
            writer.close();
        }

        if (argParser.getEtfFile() != null) {
            FileOutputStream outputStream = new FileOutputStream(argParser.getEtfFile());
            verifier.writeETFLearnedMealy(outputStream);
            outputStream.close();
        }
    }

    private static <T extends TemporalLogic<List<Double>>> void printResult(int i, List<T> cexProperties, List<Signal> cexConcreteInput, List<Word<String>> cexAbstractInput, List<Word<String>> cexOutput) {
        log.info("Property STL: {}", cexProperties.get(i).toString());
        log.info("Property LTL: {}", cexProperties.get(i).toLTLString());
        log.info("Concrete Input: {}", cexConcreteInput.get(i));
        log.info("Abstract Input: {}", cexAbstractInput.get(i));
        log.info("Output: {}", cexOutput.get(i));
    }
}
