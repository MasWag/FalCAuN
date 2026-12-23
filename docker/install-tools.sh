#!/bin/sh
# Install the Linux toolchain as root. JAVA_HOME and VIRTUAL_ENV come from the image.
set -eu
if [ "$(dpkg --print-architecture)" != amd64 ]; then
    echo 'The LTSmin binary requires linux/amd64. Build with --platform=linux/amd64.' >&2
    exit 1
fi

apt-get update
DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    build-essential ca-certificates curl leiningen maven openjdk-21-jdk-headless \
    python3 python3-dev python3-venv unzip zip
rm -rf /var/lib/apt/lists/*

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"

download() {
    curl --retry 3 -fsSL "$1" -o "$2"
    printf '%s  %s\n' "$3" "$2" | sha256sum -c -
}

download https://github.com/JetBrains/kotlin/releases/download/v1.9.24/kotlin-compiler-1.9.24.zip \
    kotlin.zip eb7b68e01029fa67bc8d060ee54c12018f2c60ddc438cf21db14517229aa693b
unzip -q kotlin.zip -d /opt

download https://github.com/kscripting/kscript/releases/download/v4.2.3/kscript-4.2.3-bin.zip \
    kscript.zip 1dda3b041bc9af41bb0e3b78818ef5c99df845ee0e06a258d117ce70f1ec5941
unzip -q kscript.zip
mv kscript-4.2.3 /opt/kscript

download https://github.com/Meijuh/ltsmin/releases/download/v3.1.0/ltsmin-v3.1.0-linux.tgz \
    ltsmin.tgz 380ca32263915f1bbfbc0ab7af78290f7ab98a79849c31665df3a00fb93257d8
# GNU tar can fail to create nested paths under amd64 emulation on Apple
# Silicon (Ubuntu bug 2166326). Stream the two tools to stdout instead.
for tool in etf2lts-mc ltsmin-convert; do
    tar -xOzf ltsmin.tgz "v3.1.0/bin/$tool" > "$tool"
    test -s "$tool"
    install -m 0755 "$tool" /usr/local/bin/
done

download https://github.com/owl-toolkit/owl/releases/download/release-21.0/owl-linux-amd64-21.0.zip \
    owl.zip 00f3e4dbe0ea880cb6131a7b0ee5743fbe668b068b4d54246e078b2588999af2
unzip -qj owl.zip '*/jar/owl-21.0.jar' -d /opt

python3 -m venv "$VIRTUAL_ENV"
"$VIRTUAL_ENV/bin/pip" install --no-cache-dir setuptools wheel
echo 'jep==4.4.0 --hash=sha256:152e66e940ba4d17eebf04cdb973de25b1c5843612e51ebcbd4264065b806c8a' > jep.txt
"$VIRTUAL_ENV/bin/pip" install --no-cache-dir --no-build-isolation --require-hashes -r jep.txt
site_packages=$("$VIRTUAL_ENV/bin/python" -c 'import sysconfig; print(sysconfig.get_path("purelib"))')
ln -s "$site_packages/jep" "$VIRTUAL_ENV/jep"
test -f "$VIRTUAL_ENV/jep/libjep.so"
