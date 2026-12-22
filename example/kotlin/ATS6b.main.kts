#!/usr/bin/env kscript
/*****h* kotlin/ATS6b
 *  NAME
 *   ATS6b.main.kts
 *  DESCRIPTION
 *   Script to falsify the automatic transmission benchmark against the ATS6b formula by FalCAuN
 *  AUTHOR
 *   Masaki Waga
 *  HISTORY
 *    - 2024/04/20: Use ExtendedSignalMapper
 *  COPYRIGHT
 *   Copyright (c) 2024 Masaki Waga
 *   Released under the MIT license
 *   https://opensource.org/licenses/mit-license.php
 *
 *  PORTABILITY
 *   This script assumes the following:
 *   - FalCAuN is installed, for example, by mvn install.
 *   - The environment variable MATLAB_HOME is set to the root directory of MATLAB, e.g., /Applications/MATLAB_R2024b.app/ or /usr/local/MATLAB/R2024b.
 *
 *  USAGE
 *   ./ATS6b.main.kts
 *
 ********/

// Import the common utilities and constants
@file:Import("./Common.kt")
// Import the constants for AutoTrans
@file:Import("./AutoTrans.kt")
// This script depends on FalCAuN-core and FalCAuN-matlab
@file:DependsOn("net.maswag.falcaun:FalCAuN-core:1.0-SNAPSHOT", "net.maswag.falcaun:FalCAuN-matlab:1.0-SNAPSHOT")
// The MATLAB Engine API is not redistributed by FalCAuN. It is provided by your MATLAB installation
// and installed to the local Maven repository by `mvn clean --projects matlab`.
@file:DependsOn("com.mathworks:engine:1.1")
// We assume that the MATLAB_HOME environment variable is set
@file:KotlinOptions("-Djava.library.path=$MATLAB_HOME/bin/maca64/:$MATLAB_HOME/bin/maci64:$MATLAB_HOME/bin/glnxa64")

import net.maswag.falcaun.abstraction.*
import net.maswag.falcaun.oracle.*
import net.maswag.falcaun.signal.*
import net.maswag.falcaun.simulink.SimulinkSUL
import net.maswag.falcaun.temporal.*
import net.maswag.falcaun.temporal.STLFactory
import net.maswag.falcaun.verification.*
import java.io.BufferedReader
import java.io.StringReader
import kotlin.streams.toList

// Define the input and output mappers
val throttleMapper = ScalarInputMapper(0.0, 50.0, 100.0)
val brakeMapper = ScalarInputMapper(0.0, 325.0)
val inputMapper = ProductInputMapper(listOf(throttleMapper, brakeMapper))
val velocityValues = listOf(50.0, null)
val accelerationValues = listOf(3000.0, null)
val ignoreValues = listOf(null)
val gearValues = listOf(null)
// val outputMapperReader = OutputMapperReader(listOf(velocityValues, accelerationValues, gearValues, velocityValues, accelerationValues))
val outputMapperReader = OutputMapperReader(listOf(ignoreValues, ignoreValues, gearValues, velocityValues, accelerationValues))
val mapperString = listOf("previous_max_output(0)", "previous_max_output(1)").joinToString("\n")
val signalMapper: ExtendedSignalMapper = ExtendedSignalMapper.parse(BufferedReader(StringReader(mapperString)))
val mapper = NumericSULMapper(inputMapper, outputMapperReader, signalMapper)

// Define the output signal names
val velocity = "signal(0)"
val rotation = "signal(1)"
val gear = "signal(2)"
// Pseudo signals representing the maximum and minimum values between sampling points
// These signals exclude the begin time and include the end time
val prevMaxVelocity = "output(3)"
val prevMaxRotation = "output(4)"

// Define the STL properties
signalStep = 1.0
// val stlGRotationLt3000 = "$rotation <= 3000.0 && []_[0, ${(30 / signalStep).toInt()}] ($prevMaxRotation <= 3000.0)"
val stlGRotationLt3000 = "[]_[0, ${(30 / signalStep).toInt()}] ($prevMaxRotation <= 3000.0)"
val stlNotGRotationLt3000 = "<>_[0, ${(30 / signalStep).toInt()}] ($prevMaxRotation > 3000.0)"
// val STLGVelocityLt50 = "$velocity <= 50.0 && []_[0,${(8 / signalStep).toInt()}] ($prevMaxVelocity <= 50.0)"
val STLGVelocityLt50 = "[]_[0,${(8 / signalStep).toInt()}] ($prevMaxVelocity <= 50.0)"
val stlList =
    parseStlList(
        listOf(
            // "($stlGRotationLt3000) -> ($STLGVelocityLt35)",
            // We use || instead of -> because specification strengthening does not support -> yet
            // "(!($stlGRotationLt3000)) || ($STLGVelocityLt35)",
            // Similarly, we use <>! instead of ![]
            "($stlNotGRotationLt3000) || ($STLGVelocityLt50)",
        ),
        inputMapper,
        outputMapperReader,
    )
val signalLength = 30
val properties = AdaptiveSTLList(stlList, signalLength)

// Constants for the GA-based equivalence testing
val maxTest = 500000
val populationSize = 200
val crossoverProb = 0.5
val mutationProb = 0.01

// Load the automatic transmission model. This automatically closes MATLAB
SimulinkSUL(initScript, paramNames, signalStep, simulinkSimulationStep).use { autoTransSUL ->
    // Configure and run the verifier
    val verifier = NumericSULVerifier(autoTransSUL, signalStep, properties, mapper)
    // Timeout must be set before adding equivalence testing
    verifier.setTimeout(50 * 60) // 50 minutes
    // We first try equivalence testing based on corner case inputs
    verifier.addCornerCaseEQOracle(signalLength, signalLength / 2)
    // Then, we use genetic algorithm
    verifier.addGAEQOracleAll(
        signalLength,
        maxTest,
        GASelectionKind.Tournament,
        populationSize,
        crossoverProb,
        mutationProb,
    )
    val result = verifier.run()

    // Print the result and stats (shared helpers)
    printResults(verifier, result)
    printStats(verifier)
}
