FalCAuN Examples with Clojure
=============================

Install [Leiningen](https://leiningen.org/) and the [FalCAuN core prerequisites](../../README.md#installation-of-the-core-module),
including Java 21, Maven, LTSmin and Owl. Set `JAVA_HOME` to your JDK before installing Jep.
Run the setup commands below from the repository root.

Python Mealy machine
--------------------

This example uses Jep to call a Python implementation of a Mealy machine. It runs
without MATLAB, Simulink or any benchmark submodules.

```sh
unset MATLAB_HOME
python3 -m venv .venv
. .venv/bin/activate
python -m pip install jep==4.4.0
export PYTHONEXECUTABLE="$PWD/.venv/bin/python"
export JEP_JAVA_LIBRARY_PATH="$(python -c 'import sysconfig; print(sysconfig.get_path("purelib"))')/jep"

mvn install --also-make --projects core,examples,python -DargLine="-Djava.library.path=$JEP_JAVA_LIBRARY_PATH"
(cd example/clojure && lein exec -p mealy-python.clj)
```

The example should print a counterexample to the first property. For instance,
input `a b` produces `p p`, so the first `p` is followed by another `p`.
The verifier may find a different trace.

MATLAB and Simulink
-------------------

Set `MATLAB_HOME` to your MATLAB installation to enable the MATLAB examples.
When it is unset or blank, Leiningen omits both `FalCAuN-matlab` and the MATLAB
Engine API. The Jep native library path is independent of this setting.

```sh
export MATLAB_HOME=/usr/local/MATLAB/R2026b
mvn clean --projects matlab
mvn install --also-make --projects matlab,python -DskipTests
git submodule update --init --recursive
```

The clean step installs your MATLAB installation's `engine.jar` into the local
Maven repository. The Clojure project declares it as a provided dependency and
sets MATLAB's native library paths. See the [MATLAB installation instructions](../../README.md#installation-of-the-matlab-module).

Follow the [Simulink benchmark instructions](../../benchmarks/simulink/README.md)
to prepare the automatic transmission example data. Then run the example from
its directory so the script can locate the shared benchmark definitions.

```sh
(cd example/clojure && lein exec -p ATS1.clj)
```
