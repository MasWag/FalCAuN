#!/bin/sh
# Discover the same test at build time and run it with a license at runtime.
set -eu
reuse_engine=false
skipped=0
case "$#:${1-}" in
    0:)
        set -- -o
        ;;
    1:--dry-run)
        set -- -Djunit.platform.execution.dryRun.enabled=true
        skipped=1
        ;;
    1:--reuse-engine)
        set -- -o
        reuse_engine=true
        ;;
    *)
        echo 'Usage: smoke-test-matlab [--dry-run | --reuse-engine]' >&2
        exit 2
        ;;
esac

# SimulinkModelTest resolves the pass-through model relative to PWD.
cd "$FALCAUN_HOME/matlab"
test -r src/test/resources/MATLAB/pass_through.slx
log=$(mktemp)
trap 'rm -f "$log"' EXIT
if ! mvn -B -ntp "$@" test -DskipTests=false -DfailIfNoTests=true \
        -Dgroups=simulink-pass-through -Djava.awt.headless=true \
        -Dfalcaun.matlab.reuseEngine="$reuse_engine" >"$log" 2>&1; then
    cat "$log" >&2
    exit 1
fi
cat "$log"
# A successful Maven exit alone also covers skipped tests.
if ! grep -Fq "Tests run: 1, Failures: 0, Errors: 0, Skipped: $skipped" "$log"; then
    echo "Expected exactly one pass-through test with $skipped skipped." >&2
    exit 1
fi
if [ "$skipped" = 1 ]; then
    echo 'Found the MATLAB smoke test. No simulation was run.'
else
    echo 'FalCAuN MATLAB smoke test passed.'
fi
