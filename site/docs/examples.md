Examples
========

The following is a list of examples. To run the `Kotlin` examples, you need to install [kscript](https://github.com/kscripting/kscript). To run the `Jupyter` example, you need to set up [Jupyter](https://jupyter.org/) with the [kotlin-jupyter](https://github.com/Kotlin/kotlin-jupyter) kernel. Some examples use the Python binding and require [JEP](https://github.com/ninia/jep).

Examples not requiring MATLAB/Simulink
--------------------------------------

The following examples do not require MATLAB/Simulink.

| Name            | Description                                                | Links                                                                                                                                                                             |
|-----------------|------------------------------------------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| Mealy           | A small Mealy machine                                      | [Kotlin](https://github.com/MasWag/FalCAuN/blob/master/example/kotlin/mealy-nox.main.kts) [Jupyter](https://github.com/MasWag/FalCAuN/blob/master/example/kotlin/Mealy.ipynb) |
| Button Detector | A buggy button detector modeled as a Mealy machine         | [Kotlin](https://github.com/MasWag/FalCAuN/blob/master/example/kotlin/button_detector.main.kts)                                                                                 |
| Bouncing Ball   | The bouncing ball benchmark checked against an STL formula | [Kotlin](https://github.com/MasWag/FalCAuN/blob/master/example/kotlin/bouncing_ball.main.kts)                                                                                   |
| Pick and Place  | A synthetic robot with state-dependent inputs ([Admissible inputs](admissible-inputs.md)) | [Java](https://github.com/MasWag/FalCAuN/blob/master/examples/src/main/java/net/maswag/falcaun/example/PickAndPlace.java) |
| Counter         | A toy system with a counter                                | [Jupyter](https://github.com/MasWag/FalCAuN/blob/master/example/kotlin/counter.ipynb)                                                                                           |
| Python SUL      | A Mealy machine implemented in Python                      | [Python](https://github.com/MasWag/FalCAuN/blob/master/example/kotlin/mealy_python.py)                                                                                         |

Examples requiring MATLAB/Simulink
----------------------------------

The following examples require MATLAB/Simulink.


| Name   | Description                                                                 | Links                                                                                |
|--------|-----------------------------------------------------------------------------|--------------------------------------------------------------------------------------|
| AT1    | The automatic transmission benchmark against the S1 formula in ARCH-COMP    | [Kotlin](https://github.com/MasWag/FalCAuN-ARCH-COMP/blob/master/AT/AT1.main.kts)    |
| AT2    | The automatic transmission benchmark against the S2 formula in ARCH-COMP    | [Kotlin](https://github.com/MasWag/FalCAuN-ARCH-COMP/blob/master/AT/AT2.main.kts)    |
| AT6a   | The automatic transmission benchmark against the S6a formula in ARCH-COMP   | [Kotlin](https://github.com/MasWag/FalCAuN-ARCH-COMP/blob/master/AT/AT6a.main.kts)   |
| AT6b   | The automatic transmission benchmark against the S6b formula in ARCH-COMP   | [Kotlin](https://github.com/MasWag/FalCAuN-ARCH-COMP/blob/master/AT/AT6b.main.kts)   |
| AT6c   | The automatic transmission benchmark against the S6c formula in ARCH-COMP   | [Kotlin](https://github.com/MasWag/FalCAuN-ARCH-COMP/blob/master/AT/AT6c.main.kts)   |
| AT6abc | The automatic transmission benchmark against the S6abc formula in ARCH-COMP | [Kotlin](https://github.com/MasWag/FalCAuN-ARCH-COMP/blob/master/AT/AT6abc.main.kts) |
| CC1    | The chasing cars benchmark against the CC1 formula in ARCH-COMP             | [Kotlin](https://github.com/MasWag/FalCAuN-ARCH-COMP/blob/master/CC/CC1.main.kts)    |
| CC2    | The chasing cars benchmark against the CC2 formula in ARCH-COMP             | [Kotlin](https://github.com/MasWag/FalCAuN-ARCH-COMP/blob/master/CC/CC2.main.kts)    |
| CC3    | The chasing cars benchmark against the CC3 formula in ARCH-COMP             | [Kotlin](https://github.com/MasWag/FalCAuN-ARCH-COMP/blob/master/CC/CC3.main.kts)    |
| CC4    | The chasing cars benchmark against the CC4 formula in ARCH-COMP             | [Kotlin](https://github.com/MasWag/FalCAuN-ARCH-COMP/blob/master/CC/CC4.main.kts)    |
| CCx    | The chasing cars benchmark against the CCx formula in ARCH-COMP             | [Kotlin](https://github.com/MasWag/FalCAuN-ARCH-COMP/blob/master/CC/CCx.main.kts)    |
