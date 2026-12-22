Obsolete CLI interface
======================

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

Usage of the CLI interface
--------------------------

### Synopsis

     ./falcaun [OPTIONS] --stl=[STLFormula] --input-mapper=[InputMapperFile] --output-mapper=[OutputMapperFile] --equiv=[HC|random|WP|SA|GA]

### General Options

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

### Options Specific to the Equivalence Testing

When you use GA, SA, or WP for the equivalence testing, you have to specify the following options in addition.

### GA (Genetic Algorithm)

**--population-size** *size* The size of the population <br />
**--ga-crossover-prob** *prob* The crossover probability (should be between 0 and 1) <br />
**--ga-mutation-prob** *prob* The mutation probability (should be between 0 and 1) <br />
**--ga-selection-kind** *[bestsolution|tournament]* The selection in the genetic algorithm. Either best solution selection or binary tournament.

### SA (Simulated Annealing)

**--sa-alpha** *alpha* The alpha parameter for simulated annealing (should be between 0 and 1)

#### WP (Wp-method)

**--wp-max-depth** *depth* The maximum depth in the Wp-method

File format of the mapper
-------------------------

Both input and output mappers are specified by TSV files.

### Input mapper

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

The product has six letters. For example, `bc` maps to `[40, 100]`.

### Output mapper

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
