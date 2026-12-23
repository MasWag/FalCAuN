#!/bin/sh
# Jep's Python override hides the proxy's own pipx environment.
unset PYTHONEXECUTABLE
exec /bin/run.sh -browser "$@"
