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

The image uses Ubuntu 26.04, OpenJDK 21, Maven, Kotlin 1.9.24, kscript 4.2.3, Leiningen, Clojure 1.11.1, Python 3.14, Jep 4.4.0, Owl 21.0 and the LTSmin 3.1.0 tools used by AutomataLib. Maven reads `matlab/pom.xml` to discover the modules. This image excludes the MATLAB sources, Engine API, benchmark models and model checkpoints.

## FalCAuN with MATLAB and Simulink

Build `falcaun:matlab` locally from this checkout. Use a Linux/amd64 host for the licensed test. This recipe extends the [MathWorks R2026b image](https://hub.docker.com/r/mathworks/matlab) with Simulink, OpenJDK 21 and all four FalCAuN modules. The build downloads dependencies and uses the Engine API in the container's MATLAB installation. It runs the common checks and uses `smoke-test-matlab --dry-run` to verify that JUnit finds the Simulink test. The build does not start MATLAB or require license credentials.

```sh
docker build -f docker/Dockerfile.matlab -t falcaun:matlab .
docker run --rm --network none falcaun:matlab smoke-test
docker run --rm --network none falcaun:matlab falcaun --help
```

The first check runs the same examples as the MATLAB-free image. The second checks that the command-line tool can load the Java Engine API. The image starts a shell in `/workspace` by default. It runs commands as the `matlab` user without requiring a desktop, VNC or a manually shared MATLAB session.

### Run the licensed check

Supply a license for MATLAB and Simulink at runtime. For a network license, set `MLM_LICENSE_FILE` on the host to the license server address supplied by your administrator. The container needs access to that server.

```sh
docker run --rm --init --shm-size=512m -e MLM_LICENSE_FILE falcaun:matlab smoke-test-matlab
```

For a license file, mount it read-only and point `MLM_LICENSE_FILE` at its path inside the container.

```sh
docker run --rm --init --shm-size=512m \
  --mount type=bind,src=/absolute/path/to/license.lic,dst=/licenses/license.lic,readonly \
  -e MLM_LICENSE_FILE=/licenses/license.lic falcaun:matlab smoke-test-matlab
```

The check starts a fresh MATLAB Engine from Java and runs the repository's `pass_through.slx` model with linear, constant, then linear interpolation. It checks that the two linear runs agree. Maven runs offline. Success ends with `FalCAuN MATLAB smoke test passed.`

### Sign in to MATLAB in a browser

For an individual MathWorks account, start an interactive session on the Docker host. The first command checks that the proxy can load offline and exits before starting MATLAB. The second starts the browser service.

```sh
docker run --rm --init --shm-size=512m --network none falcaun:matlab matlab-browser --version
docker run --rm -it --init --shm-size=512m --name falcaun-browser \
  -p 127.0.0.1:8888:8888 falcaun:matlab matlab-browser
```

Open the tokenized URL printed by the proxy on the Docker host and sign in. Use `127.0.0.1` as the hostname if needed. Keep the token private. The launcher clears `PYTHONEXECUTABLE` for the browser process so that the proxy uses its own Python environment. FalCAuN commands run with `docker exec` retain the Jep configuration.

The browser session is separate from the fresh Engine started by `smoke-test-matlab`. Opening the desktop alone does not run the Simulink check.

### Benchmark files

Keep the built image local. Both builds exclude third-party benchmark models and checkpoints. To use the automatic transmission (AT) benchmark, [prepare its files separately](../benchmarks/simulink/README.md) and mount them at runtime.
