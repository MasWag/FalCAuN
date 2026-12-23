#!/bin/sh
# Exercise the same paths during the build and in a fresh, offline container.
set -eu
test "$(id -u)" -ne 0
test -x "$PYTHONEXECUTABLE"
etf2lts-mc --version
ltsmin-convert --version

cd "$FALCAUN_HOME"
mvn -B -ntp --projects core,python -Dtest=SGAMapperTest,PythonSULTest test

log=$(mktemp)
trap 'rm -f "$log"' EXIT
check_example() {
    echo "Running $*"
    if ! "$@" >"$log" 2>&1 || ! grep -q '^cex output: .' "$log"; then
        cat "$log" >&2
        echo "Expected a confirmed counterexample from $*" >&2
        exit 1
    fi
    grep '^cex output: ' "$log"
}

cd "$FALCAUN_HOME/example/kotlin"
check_example kscript ./mealy-nox.main.kts
check_example kscript ./bouncing_ball.main.kts
cd "$FALCAUN_HOME/example/clojure"
check_example lein exec -p mealy-python.clj
echo 'FalCAuN smoke test passed.'
