# Local build only. Supply a MATLAB/Simulink license at runtime.
ARG MATLAB_RELEASE=R2026b
FROM mathworks/matlab:${MATLAB_RELEASE}

ARG MATLAB_RELEASE
USER root
ENV MATLAB_HOME=/opt/matlab/${MATLAB_RELEASE} \
    JAVA_HOME=/usr/lib/jvm/java-21-openjdk-amd64 \
    KOTLIN_HOME=/opt/kotlinc \
    VIRTUAL_ENV=/opt/venv
ENV PATH="${VIRTUAL_ENV}/bin:${JAVA_HOME}/bin:${KOTLIN_HOME}/bin:/opt/kscript/bin:${PATH}"

COPY docker/install-tools.sh /usr/local/bin/
RUN HOME=/root install-tools.sh

# Add Simulink to the existing installation. Configuring Java does not start MATLAB.
RUN test -x "$MATLAB_HOME/bin/matlab" \
    && curl -fsSL --retry 3 https://www.mathworks.com/mpm/glnxa64/mpm -o /tmp/mpm \
    && chmod +x /tmp/mpm \
    && HOME=/root /tmp/mpm install --release="${MATLAB_RELEASE}" \
        --destination="$MATLAB_HOME" --products=Simulink \
    && rm -f /tmp/mpm /tmp/mathworks_root.log \
    && test -d "$MATLAB_HOME/toolbox/simulink" \
    && test -r "$MATLAB_HOME/extern/engines/java/jar/engine.jar" \
    && "$MATLAB_HOME/bin/matlab_jenv" -allusers "$JAVA_HOME"

ENV FALCAUN_HOME=/opt/falcaun \
    HOME=/home/matlab \
    PATH="${MATLAB_HOME}/bin:${PATH}" \
    PYTHONEXECUTABLE=${VIRTUAL_ENV}/bin/python \
    JEP_JAVA_LIBRARY_PATH=${VIRTUAL_ENV}/jep \
    LD_LIBRARY_PATH=${VIRTUAL_ENV}/jep
RUN install -d -o matlab "$FALCAUN_HOME" /workspace
COPY docker/install-falcaun.sh /usr/local/bin/
COPY docker/smoke-test.sh /usr/local/bin/smoke-test
COPY docker/smoke-test-matlab.sh /usr/local/bin/smoke-test-matlab
COPY --chmod=755 falcaun /usr/local/bin/falcaun

USER matlab
WORKDIR ${FALCAUN_HOME}
COPY --chown=matlab LICENSE pom.xml ./
COPY --chown=matlab core/ core/
COPY --chown=matlab examples/ examples/
COPY --chown=matlab python/ python/
COPY --chown=matlab matlab/ matlab/
# The clean phase registers this installation's engine.jar as a provided dependency.
RUN mvn -B -ntp clean --projects matlab \
    && install-falcaun.sh core,examples,python,matlab \
    && falcaun --help

COPY --chown=matlab example/kotlin/Common.kt example/kotlin/mealy-nox.main.kts example/kotlin/bouncing_ball.main.kts example/kotlin/
COPY --chown=matlab example/clojure/project.clj example/clojure/common.clj example/clojure/mealy-python.clj example/clojure/abstract_sul.py example/clojure/mealy_python.py example/clojure/
WORKDIR /workspace
# Cache dependencies without checking out a license or starting an engine.
RUN smoke-test && smoke-test-matlab --dry-run

# Keep the browser opt-in and let matlab-proxy generate a fresh token at startup.
ENV MWI_ENABLE_TOKEN_AUTH=True
COPY docker/matlab-browser.sh /usr/local/bin/matlab-browser

# Pass commands straight to the shell or FalCAuN instead of launching MATLAB.
ENTRYPOINT []
CMD ["/bin/bash"]
