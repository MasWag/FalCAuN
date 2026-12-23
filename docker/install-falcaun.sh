#!/bin/sh
# Run as the runtime user in the checkout so all scripts share its local repository.
set -eu
modules=${1:?Specify the Maven modules to install}
mvn -B -ntp -N install:install-file -Dfile=/opt/owl-21.0.jar \
    -DgroupId=de.tum.in -DartifactId=owl -Dversion=21.0 -Dpackaging=jar -DgeneratePom=true
mvn -B -ntp install --also-make --projects "$modules" -DskipTests
