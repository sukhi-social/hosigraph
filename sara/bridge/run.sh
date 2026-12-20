#!/bin/sh
# usage: SARA2C=…/sara2c.exe SARALIB_STD=…/saralib-std/std sara/bridge/run.sh
# Runs the sara tests through sara2c, generates the Haskell bindings into gen/, and checks them against the
# spec's fold (Main.hs).  Needs ghc and a C compiler that takes -std=c2x.
set -eu
: "${SARA2C:?path of sara2c}" "${SARALIB_STD:?path of saralib-std/std}"
here=$(cd "$(dirname "$0")" && pwd)
lib=$here/build/saralib
rm -rf "$here/build" "$here/gen"
mkdir -p "$lib" "$here/gen"
cp -r "$SARALIB_STD" "$lib/std"
cp -r "$here/../hosi" "$lib/hosi"
export SARALIB="$lib"
for t in core hosi tree; do
  "$SARA2C" "$lib/hosi/tests/$t.sara" -o "$here/build/$t.c"
  cc -std=c2x -O1 -pthread "$here/build/$t.c" -o "$here/build/$t"
  out=$("$here/build/$t")
  echo "$t: $out"
  # every entry is Up () when it holds
  case $out in "main = (Up () |"*) ;; *) exit 1 ;; esac
  if echo "$out" | grep -q Down; then exit 1; fi
done
"$SARA2C" --lib "$lib/hosi/impl/cell.sara" -o "$here/gen/Rules"
"$SARA2C" --lib "$here/FoldLog.sara" -o "$here/gen/Fold"
cd "$here"
ghc -v0 -O2 -threaded -rtsopts -optc-std=c2x -optc-O2 -igen -outputdir build -o build/check \
  Main.hs gen/Rules.hs gen/Rules_sara.c gen/Fold.hs gen/Fold_sara.c
./build/check +RTS -N4
