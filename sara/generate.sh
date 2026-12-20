#!/bin/sh
# usage: SARA2C=…/sara2c.exe SARALIB_STD=…/saralib-std/std sara/generate.sh
# Writes sara/gen/, which cabal compiles (flag sara-rules).  SaraCarry* is committed (CI checks it matches).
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

# Older clang (some that GHC brings, or Apple's) lacks nullptr, static_assert, thread_local and alignas in C.  gcc 12 cannot compile the rules at all: gcc 13 or newer.
for c in "$here"/gen/*_sara.c "$here"/gen/*_sara.h; do
  [ -e "$c" ] || continue
  { printf '#if defined(__STDC_VERSION__) && __STDC_VERSION__ < 202311L\n#include <stdbool.h>\n#include <stddef.h>\n#define nullptr NULL\n#define static_assert _Static_assert\n#define thread_local _Thread_local\n#define alignas _Alignas\n#define alignof _Alignof\n#endif\n'; cat "$c"; } > "$c.tmp"
  mv "$c.tmp" "$c"
done
