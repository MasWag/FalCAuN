FROM ubuntu:26.04

ENV JAVA_HOME=/usr/lib/jvm/java-21-openjdk-amd64 \
    KOTLIN_HOME=/opt/kotlinc \
    VIRTUAL_ENV=/opt/venv
ENV PATH="${VIRTUAL_ENV}/bin:${JAVA_HOME}/bin:${KOTLIN_HOME}/bin:/opt/kscript/bin:${PATH}"

COPY docker/install-tools.sh /usr/local/bin/
RUN install-tools.sh && useradd --create-home --shell /bin/bash falcaun \
    && install -d -o falcaun -g falcaun /opt/falcaun /workspace

ENV FALCAUN_HOME=/opt/falcaun \
    PYTHONEXECUTABLE=${VIRTUAL_ENV}/bin/python \
    JEP_JAVA_LIBRARY_PATH=${VIRTUAL_ENV}/jep \
    LD_LIBRARY_PATH=${VIRTUAL_ENV}/jep \
    HOME=/home/falcaun
COPY docker/install-falcaun.sh /usr/local/bin/
COPY docker/smoke-test.sh /usr/local/bin/smoke-test

USER falcaun
WORKDIR ${FALCAUN_HOME}
COPY --chown=falcaun:falcaun LICENSE pom.xml ./
# Maven reads every module descriptor even when the reactor omits MATLAB.
COPY --chown=falcaun:falcaun matlab/pom.xml matlab/
COPY --chown=falcaun:falcaun core/ core/
COPY --chown=falcaun:falcaun examples/ examples/
COPY --chown=falcaun:falcaun python/ python/
RUN install-falcaun.sh core,examples,python

COPY --chown=falcaun:falcaun example/kotlin/Common.kt example/kotlin/mealy-nox.main.kts example/kotlin/bouncing_ball.main.kts example/kotlin/
COPY --chown=falcaun:falcaun example/clojure/project.clj example/clojure/common.clj example/clojure/mealy-python.clj example/clojure/abstract_sul.py example/clojure/mealy_python.py example/clojure/
WORKDIR /workspace
# Populate the runtime user's Maven, kscript and Leiningen caches.
RUN smoke-test
CMD ["/bin/bash"]
