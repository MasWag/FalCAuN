# FalCAuN Docker images

Run the build commands from the **repository root**. Both recipes target Linux on x86-64. On an ARM host with x86-64 emulation, add `--platform=linux/amd64` to each Docker build and run command. The packaged LTSmin binaries require x86-64.

## FalCAuN without MATLAB

Build the current checkout and verify the image in a fresh container with networking disabled.

```sh
docker build -f docker/Dockerfile -t falcaun .
docker run --rm --network none falcaun smoke-test
```

The build needs Internet access. It installs the `core`, `examples` and `python` Maven modules, then runs the tests as the same unprivileged user used at runtime. The resulting image includes the Maven, kscript and Leiningen caches for these tests. A successful run ends with `FalCAuN smoke test passed.`

The smoke test exercises Owl through `SGAMapperTest` and Jep through `PythonSULTest`. It runs the Kotlin Mealy and bouncing-ball examples and the Clojure example with a Python Mealy machine. Each example must report a confirmed counterexample. To run them individually, start a shell with `docker run --rm -it --network none falcaun` and use these commands inside the container.

```sh
cd "$FALCAUN_HOME/example/kotlin"
kscript ./mealy-nox.main.kts
kscript ./bouncing_ball.main.kts
cd "$FALCAUN_HOME/example/clojure"
lein exec -p mealy-python.clj
```

The shell starts in `/workspace`. Mount your own files there with `-v "$PWD:/workspace"`. The included sources and scripts live under `/opt/falcaun`. Additional scripts may need extra dependencies or network access on first use.

The image uses Ubuntu 26.04, OpenJDK 21, Maven, Kotlin 1.9.24, kscript 4.2.3, Leiningen, Clojure 1.11.1, Python 3.14, Jep 4.4.0, Owl 21.0 and the LTSmin 3.1.0 tools used by AutomataLib. The build reads `matlab/pom.xml` to discover the Maven modules. It excludes the MATLAB sources, Engine API, benchmark models and model checkpoints.

## FalCAuN with MATLAB and Simulink (legacy)

This separate recipe uses the MathWorks image and clones FalCAuN from GitHub. It requires a MATLAB and Simulink license.

```sh
docker build -f docker/Dockerfile.matlab -t falcaun:matlab .
docker run --rm --shm-size=512M -p 127.0.0.1:5901:5901 -p 127.0.0.1:6080:6080 -it falcaun:matlab -vnc
```

### Connect to the VNC environment

Then, connect to the container via VNC. We have the following two methods.

- If you use a VNC client, connect to display 1 (or port 5901).
- If you do not use a VNC client, open http://localhost:6080 with a browser.

If you are asked to enter a password, please type `matlab`.

### Open MATLAB and activate

Click the MATLAB icon on the desktop and activate the MATLAB license.

### Enable MATLAB engine

Then, execute `matlab.engine.shareEngine` to share this MATLAB session with FalCAuN.

### (Optional) Set up AT environment

If you use the AT environment, run `openExample('simulink_automotive/ModelingAnAutomaticTransmissionControllerExample')` in MATLAB. A window of the AT model will open.

### Run the scripts

The Docker image clones FalCAuN **without** its Git submodules: the third-party Simulink models are not redistributed in the image (see `benchmarks/simulink/third_party/README.md`). To run the examples that use these models, initialize them in the container first: `cd /home/matlab/FalCAuN && git submodule update --init --recursive`.

Finally, you can run the Kotlin scripts. Open a terminal at the bottom of the desktop. Move to the directory containing examples of FalCAuN with `cd /home/matlab/FalCAuN/example/kotlin` and run a script, e.g., `./mealy-nox.main.kts` or `./ATS1.main.kts`. The examples using the Simulink benchmarks (e.g., `ATS1.main.kts`) run the shared definitions in `benchmarks/simulink` by their absolute paths, so the current directory of the MATLAB session does not matter for them.
