#!/bin/sh
# usage: SARA2C=…/sara2c.exe SARALIB_STD=…/saralib-std/std sara/generate.sh
# Writes sara/gen/ (not committed), which `cabal build -f sara-rules` compiles.
set -eu
: "${SARA2C:?path of sara2c}" "${SARALIB_STD:?path of saralib-std/std}"
here=$(cd "$(dirname "$0")" && pwd)
lib=$(mktemp -d)
trap 'rm -rf "$lib"' EXIT
cp -r "$SARALIB_STD" "$lib/std"
cp -r "$here/hosi" "$lib/hosi"
mkdir -p "$here/gen"
SARALIB="$lib" "$SARA2C" --lib "$lib/hosi/impl/carry.sara" -o "$here/gen/SaraCarry"
# khana-rs's query planner (cargo feature sara-plan)
SARALIB="$lib" "$SARA2C" --lib "$lib/hosi/impl/plan.sara" -o "$here/gen/SaraPlan"
