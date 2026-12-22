FalCAuN
=======

[![JUnit](https://github.com/MasWag/FalCAuN/workflows/JUnit/badge.svg)](https://github.com/MasWag/FalCAuN/actions?query=workflow%3AJUnit)
[![CircleCI](https://circleci.com/gh/MasWag/FalCAuN/tree/master.svg?style=svg)](https://circleci.com/gh/MasWag/FalCAuN/tree/master)
[![Documentation](https://img.shields.io/badge/docs-FalCAuN-blue)](https://maswag.github.io/FalCAuN/)
[![Javadoc](https://img.shields.io/badge/Javadoc-latest-green)](https://maswag.github.io/FalCAuN/maven-site/latest/apidocs/)
[![License: GPL v3](https://img.shields.io/badge/License-GPLv3-blue.svg)](./LICENSE)

This is the source code repository for FalCAuN ---  Falsification of CPSs via Automata Learning.
FalCAuN is a toolkit for testing black-box systems (e.g., cyber-physical systems) based on automata learning and model checking. Currently, systems implemented in Java and Simulink are supported.

Installation
------------

FalCAuN is implemented in Java. We suppose FalCAuN works on many UNIX-like operating systems. We tested FalCAuN on macOS 14.4.1 Sonoma, Ubuntu 22.04, and Arch Linux.

### Requirements

The requirements for the core module of FalCAuN are as follows.

- Java 21
- Maven
- LTSMin 3.1.0
  - This is not officially released yet.
  - You can download it from [HERE](https://github.com/Meijuh/ltsmin/releases/tag/v3.1.0).
- Owl 21.0: https://owl.model.in.tum.de/

The matlab module also requires the following.

- MATLAB/Simulink R2024b or later
  - R2024b is the first release that supports Java 21, which FalCAuN uses.
  - On Linux, we recommend R2026b or later. With R2024b and R2025b, repeated simulations with Fast Restart in accelerator mode, which FalCAuN uses, can corrupt the MATLAB heap, and MATLAB crashes or hangs within a few simulations. We reproduced this on Ubuntu 24.04 in plain MATLAB without FalCAuN. R2026b does not have this problem.
  - If you use R2024b on Linux, use OpenJDK 21.0.2+13 or earlier, the newest version that R2024b supports on Linux. See [Versions of OpenJDK Compatible with MATLAB by Release](https://www.mathworks.com/support/requirements/openjdk.html).

### Installation of the core Module

Here, we provide the instructions to install the core module of FalCAuN.

#### 1. Install the Requirements

You need to install the requirements above. For example, on Ubuntu, you can install Java 21 and Maven by the following command.

```sh
sudo apt-get install maven openjdk-21-jdk-headless -y
```

You have to manually install LTSMin 3.1.0, Owl 21.0, and MATLAB/Simulink. For example, you can install LTSMin 3.1.0 and Owl 21.0 with the following commands after installing Maven.

```sh
wget https://github.com/Meijuh/ltsmin/releases/download/v3.1.0/ltsmin-v3.1.0-linux.tgz -O ltsmin-v3.1.0-linux.tgz
tar xvf ltsmin-v3.1.0-linux.tgz
sudo cp -r ./v3.1.0/share /usr/local/share
sudo cp -r ./v3.1.0/include /usr/local/include
sudo install ./v3.1.0/bin/* /usr/local/bin
```

```sh
./utils/install_owl.sh
```

We provide a script to check if some of the requirements are installed. You can run the script by the following command. Since this script also checks the dependencies of the matlab module, you can ignore the error messages related to the matlab module.

```sh
./utils/check_env.sh
```

#### 2. Build and Install FalCAuN

You can build and install FalCAuN using Maven. An example of installing the core module and the top-level module is as follows.

```sh
mvn install --also-make --projects core
```

### Installation of the matlab Module

Here, we provide the instructions to install the matlab module.

#### 1. Install the Requirements

You need to install MATLAB/Simulink manually. Please follow the instructions on the official website of MathWorks.

#### Simulink benchmark models (Git submodules)

The Simulink models used by the MATLAB tests and most MATLAB examples (automatic transmission, abstract fuel control, and chasing cars) are not part of FalCAuN. They are separate upstream projects, included as Git submodules under `./benchmarks/simulink/third_party` and pinned to specific commits. The scripts in `./benchmarks/simulink` set them up for FalCAuN. Clone FalCAuN with the submodules:

```sh
git clone --recurse-submodules https://github.com/MasWag/FalCAuN.git
```

If you have already cloned FalCAuN without them, initialize the submodules as follows:

```sh
git submodule update --init --recursive
```

Without the submodules, the MATLAB tests and examples using these models stop with an error explaining this command. See [`benchmarks/simulink/README.md`](benchmarks/simulink/README.md) for the benchmarks and [`benchmarks/simulink/third_party/README.md`](benchmarks/simulink/third_party/README.md) for the provenance, pinned revisions, and licenses of the models.

#### 2. Set up the environment variable

We assume that the environment variable `MATLAB_HOME` shows where MATLAB is installed. An example is as follows.

```sh
export MATLAB_HOME=<path/to/matlab/home>
## Example:
# export MATLAB_HOME=/usr/local/MATLAB/R2024b/
```

#### 3. Build and Install FalCAuN

You can build and install FalCAuN using Maven. You have to execute `mvn clean` to set up the Java API of MATLAB. An example to install the matlab module, as well as the others, is as follows.

```sh
mvn clean --projects matlab
mvn install
```

#### About the MATLAB Engine API for Java

FalCAuN's matlab module uses the MATLAB Engine API for Java (`$MATLAB_HOME/extern/engines/java/jar/engine.jar`). This JAR file is part of your MATLAB installation; FalCAuN does not redistribute it. You need an installation of MATLAB/Simulink with an appropriate license.

- `mvn clean --projects matlab` installs `engine.jar` of `$MATLAB_HOME` into your local Maven repository as `com.mathworks:engine:1.1`. Equivalently, you can run the following.

  ```sh
  mvn install:install-file -Dfile="$MATLAB_HOME/extern/engines/java/jar/engine.jar" \
      -DgroupId=com.mathworks -DartifactId=engine -Dversion=1.1 -Dpackaging=jar -DgeneratePom=true
  ```

- `FalCAuN-matlab` declares this dependency with Maven's `provided` scope: it is used to compile and test FalCAuN, but it is neither bundled in FalCAuN's JAR files (including `FalCAuN-matlab-*-jar-with-dependencies.jar`) nor passed to your application as a transitive dependency. An application using `FalCAuN-matlab` must supply it explicitly, e.g., `@file:DependsOn("com.mathworks:engine:1.1")` in Kotlin scripts or `$MATLAB_HOME/extern/engines/java/jar/engine.jar` in the classpath. See [`example/java/README.md`](example/java/README.md) for an example with Maven.
- The Java classpath (`engine.jar`) and the native library path of MATLAB (`-Djava.library.path=$MATLAB_HOME/bin/<arch>`, where `<arch>` is `glnxa64`, `maci64`, or `maca64`) are separate requirements. You need both.
- The `falcaun` script finds `engine.jar` through `MATLAB_HOME` automatically.

Note that the `provided` scope only controls how the JAR file is bundled and propagated. It does not by itself settle every licensing question about combining FalCAuN with proprietary software.

### Installation of the python binding Module

#### 1. Install the Requirements
You need to install Jep in the Python environment that Maven should use. For example, create and activate a virtual environment and install Jep there.

```shell
python3 -m venv venv
. venv/bin/activate
pip install jep
```

#### 2. Set up the environment variable
Set `PYTHONEXECUTABLE` to the absolute path of the Python executable that has Jep installed. This is required because Maven runs tests in forked JVMs, and Jep initializes Python from that executable. Do not use a relative path such as `./venv/bin/python`; use `$PWD/venv/bin/python` instead.

```shell
export PYTHONEXECUTABLE="$PWD/venv/bin/python"
```

The Python binding tests are skipped when `PYTHONEXECUTABLE` is not set to an absolute executable path.

#### 3. Build and Install FalCAuN
```sh
JAVA_HOME=/path/to/jdk21 PYTHONEXECUTABLE="$PWD/venv/bin/python" mvn clean install
```

To install only the Python binding module, run:

```sh
JAVA_HOME=/path/to/jdk21 PYTHONEXECUTABLE="$PWD/venv/bin/python" mvn install --also-make --projects python
```

If the tests fail with `UnsatisfiedLinkError: no jep in java.library.path`, pass the directory containing the native library of Jep to `java.library.path` explicitly. On Linux, you can instead add the directory to `LD_LIBRARY_PATH`. On macOS, this is necessary because `DYLD_LIBRARY_PATH` is removed when Maven starts.

```sh
JEP_PATH="$(venv/bin/python -c 'import sysconfig; print(sysconfig.get_paths()["purelib"])')/jep"
JAVA_HOME=/path/to/jdk21 PYTHONEXECUTABLE="$PWD/venv/bin/python" mvn install --also-make --projects python -DargLine="-Djava.library.path=$JEP_PATH"
```

### Installation of LTSMin 3.1.0 on macOS with ARM processors

FalCAuN works on macOS with ARM processors, but the setup of LTSMin is a bit tricky because it only supports `x86_64`. One can still run LTSMin using Rosetta and libtool for `x86_64`. You can also build and install LTSMin using Homebrew (for x86\_64): `brew install maswag/scientific/ltsmin-beta`.

1. Set up Rosetta on the macOS
2. Install Homebrew for Intel processors with `arch -x86_64 /bin/bash -c "$(curl -fsSL https://raw.githubusercontent.com/Homebrew/install/master/install.sh)"`
3. Install `libtool` for `x86_64` with `/usr/local/bin/brew install libtool`

### Notes

- For the matlab module, the unit test on `mvn install` is disabled by default because it takes much time. If you want, you can run it by `mvn test -DskipTests=false`.
    - Perhaps you have to explicitly specify `JAVA_HOME`, for example, `JAVA_HOME=$(/usr/libexec/java_home -v 21) mvn test -DskipTests=false`.
    - Also, the automatic transmission model requires parameters defined in an example by MathWorks. To load it, you probably need to set up the example by MathWorks and the path beforehand. 
        - The example by MathWorks can be opened with `openExample('simulink_automotive/ModelingAnAutomaticTransmissionControllerExample')`
        - `./benchmarks/simulink/AT/initAT.m` sets the path, loads the model from the Breach submodule, and converts the data of R2026b or later to the units the model assumes.

Examples
--------

We provide some examples in the `./example/kotlin` directory. The following is the list of examples. To run the examples, you need to install [kscript](https://github.com/kscripting/kscript) because the examples are written in Kotlin script.

The following example does not require MATLAB/Simulink.

- `./example/kotlin/mealy.main.kts`
  - This example is a simple example to test some properties of a Mealy machine, which is handled as black-box.
- `./example/kotlin/button_detector.main.kts`
  - This example checks LTL properties of a buggy button detector model from the `FalCAuN-examples` module.
- `./example/kotlin/bouncing_ball.main.kts`
  - This example checks an STL property of the bouncing ball benchmark from the `FalCAuN-examples` module.

The following examples require MATLAB/Simulink.

- `./example/kotlin/ATS1.main.kts`
- `./example/kotlin/ATS2.kts`
- `./example/kotlin/ATS6a.main.kts`
- `./example/kotlin/ATS6b.main.kts`

STL
---

The definition of signal temporal logic in FalCAuN is as follows.

```
expr : atomic
     | expr && expr
     | expr || expr
     | expr -> expr
     | ! expr
     | GLOBALLY expr
     | GLOBALLY _ INTERVAL expr
     | EVENTUALLY expr
     | EVENTUALLY _ INTERVAL expr
     | X expr
     | expr U expr
     | expr U _ INTERVAL expr
     | ( expr )

atomic : signal(NATURAL) == value
       | signal(NATURAL) <= value
       | signal(NATURAL) > value
       | signal(NATURAL) != value
       | input(NATURAL) == value
       | input(NATURAL) <= value
       | input(NATURAL) > value
       | input(NATURAL) != value
       | output(NATURAL) == value
       | output(NATURAL) <= value
       | output(NATURAL) > value
       | output(NATURAL) != value

value : -? NATURAL | -? FLOAT

GLOBALLY : '[]' | 'alw' | 'G'

EVENTUALLY : '<>' | 'ev' | 'F'

INTERVAL : [ NATURAL , NATURAL ]
```

The comparison `<=` is non-strict (less than or equal to). Strict `<` and non-strict `>=` are not supported and are rejected by the parser; `<>` denotes the eventually operator.

Javadoc
--------

The source code is partially commented using the Javadoc syntax. The documentation is hosted on [GitHub Pages](https://maswag.github.io/FalCAuN/maven-site/latest/apidocs/).

### Generating JavaDoc Locally

To generate the JavaDoc documentation locally, you need:

- Java 21 or later
- Maven

You can generate the documentation using the following Maven commands:

```sh
# Generate JavaDoc for all modules
mvn javadoc:aggregate

# Generate JavaDoc for a specific module (e.g., core)
mvn javadoc:javadoc --projects core
```

The generated documentation will be available at:
- All modules: `./target/site/apidocs/`
- Specific module: `./<module-name>/target/site/apidocs/`

You can open the documentation in your browser by opening the `index.html` file in the respective directory.

### Including JavaDoc in Maven Site

To include JavaDoc in the Maven site documentation:

```sh
# Generate the complete Maven site with JavaDoc included
mvn site
```

This will generate a comprehensive site including JavaDoc at `./target/site/` with the JavaDoc available in the `apidocs/` subdirectory.

Obsolete CLI interface
-----------------------

After FalCAuN 1.0, FalCAuN is mainly intended to be used as a library called from a program written in some JVM language, such as Kotlin. The CLI interface is still available for backward compatibility, but it is not actively maintained.

To execute FalCAuN via the CLI interface, you can use the helper shell script `falcaun` in the root directory of the repository. The script is a wrapper of the CLI interface of FalCAuN. The script is written in POSIX sh and should work on most UNIX-like operating systems.

The script requires the following.

- The environment variable `MATLAB_HOME` is set to the root directory of MATLAB R2024b or later.
- Java 21 is installed. The script uses `JAVA_HOME` if it points to Java 21. Otherwise, it looks for Java 21 using `/usr/libexec/java_home` on macOS and under `/usr/lib/jvm` (OpenJDK, Eclipse Temurin, or Amazon Corretto packages) on Linux.
- The matlab module is installed by `mvn install` because the script runs the JAR file with dependencies in the local Maven repository.
- `$MATLAB_HOME/extern/engines/java/jar/engine.jar` exists. The script adds this MATLAB Engine API for Java to the classpath because it is not bundled with FalCAuN.

An example of usage is as follows. This takes at least a few minutes for MATLAB to start up and another few minutes to falsify all the STL formulas in `./example/shell/AT_M4.stl`. Please be patient!!

```sh
./falcaun --stl-file=./example/shell/AT_M4.stl --output-mapper=./example/shell/AT_M4.omap.tsv --input-mapper=./example/shell/AT.imap.tsv --equiv=GA --step-time=1.0 --signal-length=30  --init='cd ./example/shell; initAT' --max-test=50000 --param-names="throttle brake" --ga-crossover-prob=0.5 --ga-mutation-prob=0.01 --population-size=150 --ga-selection-kind=Tournament
```

You can also install this script as follows.

```sh
sudo install falcaun /usr/local/bin
```

### Numerical input mapping

An `InputMapper` maps each abstract input letter to a vector of numerical values.
Use a `ScalarInputMapper` for one signal and a `ProductInputMapper` for simultaneous signals.

```java
InputMapper mapper = new ProductInputMapper(List.of(
    new ScalarInputMapper(0.0, 1.0),
    new ScalarInputMapper(10.0, 20.0, 30.0)
));
```

Here `mapper.mapInput("bc")` returns `[1.0, 30.0]`. Pass the mapper directly to
`SignalAdapter`, `NumericSULMapper`, or `STLFactory.parse`. Code that previously
built a list of character maps can pass each map to a scalar constructor,
for example `new ScalarInputMapper(Map.of('x', 0.0, 'z', 1.0))`.

Products concatenate letters and vectors in component order. Nesting
`new ProductInputMapper(List.of(mapper, new ScalarInputMapper(-1.0, 1.0)))`
adds a third signal. Use `getDimension()` to count numerical signals.
Each scalar needs at least one value. An empty product represents no inputs.
The CLI still reads one whitespace-separated row per signal and skips `inf`
placeholders. Each row must contain at least one numerical value.

### Usage of the CLI interface

#### Synopsis

     ./falcaun [OPTIONS] --stl=[STLFormula] --input-mapper=[InputMapperFile] --output-mapper=[OutputMapperFile] --equiv=[HC|random|WP|SA|GA]

#### General Options

**-h**, **--help** Print a help message. <br />
**-v**, **--verbose** It outputs extra information, mainly for debugging. <br />
**-V**, **--version** Print the version <br />
**-t** *timeout*, **--timeout** *timeout* Set timeout [seconds]
**-f** *file*, **--stl-file** *file* Read an STL formula from *file*. <br />
**-e** *STLFormula*, **--stl** *STLFormula* Specify *STLFormula* by signal temporal logic. <br />
**-I** *file*, **--input-mapper** *file* Read the input mapper configuration from *file*. <br />
**-O** *file*, **--output-mapper** *file* Read the output mapper configuration from *file*. <br />
**-S** *file*, **--signal-mapper** *file* Read the signal mapper from *file*. <br />
**-E** *algorithm*, **--equiv** *algorithm* Specify the equivalence testing algorithm. See below for the detail. <br />
**-o** *file*, **--output-dot** *file* Write the learned Mealy machine to *file* in DOT format. <br />
**--output-etf** *file* Write the learned Mealy machine to *file* in ETF format. <br />
**-s** *step-time*, **--step-time** *step-time* Specify the step time of the sampling. <br />
**-l** *length*, **--signal-length** *length* Specify the length of the sampled signals. <br />
**-i** *script*, **--init** *script* The initial script of MATLAB <br />
**-p** *param1 param2 ... paramN*, **--param-names** *param1 param2 ... paramN* The parameter names of the Simulink
model <br />
**-M** *test-size*, **--max-test** *test-size* The maximum test size <br />
**--disable-adaptive-stl** Disable the adaptive STL updater in [Shijubo+, RV'21]

#### Options Specific to the Equivalence Testing

When you use GA, SA, or WP for the equivalence testing, you have to specify the following options in addition.

#### GA (Genetic Algorithm)

**--population-size** *size* The size of the population <br />
**--ga-crossover-prob** *prob* The crossover probability (should be between 0 and 1) <br />
**--ga-mutation-prob** *prob* The mutation probability (should be between 0 and 1) <br />
**--ga-selection-kind** *[bestsolution|tournament]* The selection in the genetic algorithm. Either best solution selection or binary tournament.

#### SA (Simulated Annealing)

**--sa-alpha** *alpha* The alpha parameter for simulated annealing (should be between 0 and 1)

##### WP (Wp-method)

**--wp-max-depth** *depth* The maximum depth in the Wp-method

### File format of the mapper

Both input and output mappers are specified by TSV files.

#### Input mapper

Each row lists the possible numerical values of one input signal, such as throttle or brake.
Rows may have different lengths. Each row needs at least one numerical value.
The reader skips `inf` placeholders and assigns letters starting at `a` in each row.

```
<value 1 of signal(0)>	<value 2 of signal(0)>	...	<value N0 of signal(0)>
<value 1 of signal(1)>	<value 2 of signal(1)>	...	<value N1 of signal(1)>
...						
```

For example, the following shows that:

- the domain of `signal(0)` is 10 and 40; and
- the domain of `signal(1)` is 0, 50, and 100.

```
10	40
0	50	100
```

#### Output mapper

Output mapper specifies how we map the real-valued signal to an atomic proposition. Precisely, we split the vector space R^n by grids. Each grid is one atomic proposition. Since the maximum upper bound is the positive infinity, the last cell for each signal must be `inf`.

```
<upper bound of signal(0) for AP0-1>	<upper bound of signal(0) for AP0-2>	...	<upper bound of signal(0) for AP0-N0>
<upper bound of signal(0) for AP1-1>	<upper bound of signal(1) for AP1-2>	...	<upper bound of signal(1) for AP1-N1>
...
```
For example, the following output mapper stands for as follows.

- For `signal(0)`:
  - `AP0-1` holds if `signal(0)` <= 10;
  - `AP0-2` holds if 10 < `signal(0)` <= 40; and
  - `AP0-3` holds if 40 < `signal(0)`.
- For `signal(1)`:
  - `AP1-1` holds if `signal(1)` <= 0;
  - `AP1-2` holds if 0 < `signal(1)` <= 50;
  - `AP1-3` holds if 50 < `signal(1)` <= 100; and
  - `AP1-4` holds if 100 < `signal(1)`.
- For `signal(2)`, `AP2-1` always holds.

```
10	40	inf
0	50	100	inf
inf
```

Contributors
------------

- Masaki Waga: 2019--
- Junya Shijubo: 2021--2022
- Hiromasa Saito: 2024--
- Tsubasa Matsumoto: 2025--


FAQ
---

- FalCAuN says ``infinite robustness''. What should I do?
    - It can be because the generated signal is too short for the temporal formula. Please make "--signal-length" as
      long as the time window of the STL formulas.


References
----------

- [Shijubo+, RV'21] Efficient Black-Box Checking via Model Checking with Strengthened Specifications. Junya Shijubo, Masaki Waga, and Kohei Suenaga
- [Waga, HSCC'20] Falsification of cyber-physical systems with robustness-guided black-box checking. Masaki Waga
- [Matsumoto+, EMSOFT'25] Efficient Black-Box Checking with Specification-Guided Abstraction. Tsubasa Matsumoto, Kazuki Watanabe, Kohei Suenaga, and Masaki Waga.
