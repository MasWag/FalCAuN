#!/usr/bin/env kscript

// This script depends on FalCAuN-core and FalCAuN-python
@file:DependsOn("net.maswag.falcaun:FalCAuN-core:1.0-SNAPSHOT", "net.maswag.falcaun:FalCAuN-python:1.0-SNAPSHOT")
// And requires JEP library
// Below is an example path to the JEP library when using pyenv and python 3.10.15
// @file:KotlinOptions("-Djava.library.path=$PYENV_ROOT/versions/3.10.15/lib/python3.10/site-packages/jep")

import ch.qos.logback.classic.Level
import ch.qos.logback.classic.Logger
import net.automatalib.modelchecker.ltsmin.AbstractLTSmin
import net.automatalib.modelchecker.ltsmin.LTSminVersion
import net.maswag.falcaun.abstraction.*
import net.maswag.falcaun.oracle.*
import net.maswag.falcaun.python.PythonContinuousNumericSUL
import net.maswag.falcaun.signal.*
import net.maswag.falcaun.temporal.*
import net.maswag.falcaun.temporal.STLFactory
import net.maswag.falcaun.verification.*
import org.slf4j.LoggerFactory
import kotlin.streams.toList

var signalStep = 1.0
val initScript = "./autotrans_matlab.py"

// The following surprises the debug log
var updaterLogger = LoggerFactory.getLogger(AbstractAdaptiveSTLUpdater::class.java) as Logger
updaterLogger.level = Level.INFO
var updateListLogger = LoggerFactory.getLogger(AdaptiveSTLList::class.java) as Logger
updateListLogger.level = Level.INFO
var LTSminVersionLogger = LoggerFactory.getLogger(LTSminVersion::class.java) as Logger
LTSminVersionLogger.level = Level.INFO
var AbstractLTSminLogger = LoggerFactory.getLogger(AbstractLTSmin::class.java) as Logger
AbstractLTSminLogger.level = Level.INFO
var EQSearchProblemLogger = LoggerFactory.getLogger(EQSearchProblem::class.java) as Logger
EQSearchProblemLogger.level = Level.INFO
var SimulinkSteadyStateGeneticAlgorithmLogger = LoggerFactory.getLogger(EQSteadyStateGeneticAlgorithm::class.java) as Logger
SimulinkSteadyStateGeneticAlgorithmLogger.level = Level.INFO

// Define the input and output mappers
val throttleMapper = ScalarInputMapper(0.0, 100.0)
val brakeMapper = ScalarInputMapper(0.0, 325.0)
val inputMapper = ProductInputMapper(listOf(throttleMapper, brakeMapper))
val velocityValues = listOf(20.0, 40.0, 60.0, 80.0, 100.0, 120.0, null)
val accelerationValues = listOf(null)
val gearValues = listOf(null)
val outputMapperReader = OutputMapperReader(listOf(velocityValues, accelerationValues, gearValues))
outputMapperReader.parse()
val signalMapper = ExtendedSignalMapper()
val mapper =
    NumericSULMapper(inputMapper, outputMapperReader.largest, outputMapperReader.outputMapper, signalMapper)

// Define the STL properties
val stlFactory = STLFactory()
val stlList =
    listOf(
        "[] (signal(0) <= 120)",
        "[] (signal(0) <= 100)",
        "[] (signal(0) <= 80)",
        "[] (signal(0) <= 60)",
        "[] (signal(0) <= 40)",
        "[] (signal(0) <= 20)",
    ).map { stlString ->
        stlFactory.parse(
            stlString,
            inputMapper,
            outputMapperReader.outputMapper,
            outputMapperReader.largest,
        )
    }
val signalLength = 30
val properties = AdaptiveSTLList(stlList, signalLength)

// Constants for the GA-based equivalence testing
val maxTest = 50000
val populationSize = 200
val crossoverProb = 0.5
val mutationProb = 0.01

// Load the automatic transmission model. This automatically closes MATLAB
PythonContinuousNumericSUL(initScript, signalStep).use { autoTransSUL ->
    // Configure and run the verifier
    val verifier = NumericSULVerifier(autoTransSUL, signalStep, properties, mapper)
    // Timeout must be set before adding equivalence testing
    verifier.setTimeout(60 * 40) // 40 minutes
    verifier.addCornerCaseEQOracle(signalLength, signalLength / 2)
    verifier.addGAEQOracleAll(
        signalLength,
        maxTest,
        GASelectionKind.Tournament,
        populationSize,
        crossoverProb,
        mutationProb,
    )
    val result = verifier.run()

    // Print the result
    val counterexamples = result.confirmedCounterexamples()
    if (counterexamples.isEmpty()) {
        println("No counterexample is found (termination reason: ${result.reason()})")
    } else {
        for (cex in counterexamples) {
            println("${cex.property()} is falsified by the following counterexample")
            println("cex concrete input: ${verifier.concreteInput(cex)}")
            println("cex abstract input: ${cex.abstractInput()}")
            println("cex output: ${cex.sutOutput()}")
        }
    }
    println("Execution time for simulation: ${verifier.simulationTimeSecond} [sec]")
    println("Number of simulations: ${verifier.sutExecutionCount}")
    println("Number of simulations for equivalence testing: ${verifier.eqEvaluationCount}")
}
