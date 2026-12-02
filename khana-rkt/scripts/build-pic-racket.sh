#!/usr/bin/env bash
# SPDX-License-Identifier: BlueOak-1.0.0
# Build Racket CS from its source with -fPIC and install it under PREFIX, so that its libracketcs.a
# can go into a shared library (libhosi, or hosigraph's own).  No prebuilt one is known for Linux:
# Racket's own builds and Ubuntu's package have a libracketcs.a that is not position-independent.
#
#   khana-rkt/scripts/build-pic-racket.sh PREFIX [VERSION]      (VERSION: 9.3)
#
# The source archive is checked against its SHA-256 (the one the release page gives) before it is
# unpacked; for a version not listed below, give SHA256=… in the environment.
#
# The boot files are compressed (LZ4: 48 MB to 12; Racket starts some 30 ms later).
#
# Wants a C compiler, make, and the headers of liblz4, zlib and ncurses.  Takes some minutes.
set -euo pipefail

prefix=${1:?usage: $0 PREFIX [VERSION]}
version=${2:-9.3}
mkdir -p "$prefix"
prefix=$(cd "$prefix" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

tgz=racket-minimal-$version-src-builtpkgs.tgz
case "$version" in
  9.3)  known=3a01324d559a15e3f1f58b0c57a92bb344dce534e72e564e0d8b75e3b9c65295 ;;
  8.10) known=7d1521b020faac87e7d9db15cb4700cee0dbf4b0d4a0300f4cd91048693c74a9 ;;
  *)    known= ;;
esac
want=${SHA256:-$known}
[ -n "$want" ] || { echo "build-pic-racket: no SHA-256 known for $version (give SHA256=…)" >&2; exit 1; }
curl -fsSL --retry 4 -o "$work/$tgz" "https://download.racket-lang.org/releases/$version/installers/$tgz"
echo "$want  $work/$tgz" | sha256sum -c --quiet - || { echo "build-pic-racket: $tgz is not the archive expected" >&2; exit 1; }
tar -xzf "$work/$tgz" -C "$work"
cd "$work/racket-$version/src"
CFLAGS="-fPIC -O2" ./configure --enable-cs --enable-compressboot --prefix="$prefix" >"$work/configure.log" 2>&1 ||
  { tail -40 "$work/configure.log"; exit 1; }
make -j"$(nproc)" >"$work/make.log" 2>&1 || { tail -60 "$work/make.log"; exit 1; }
make install >"$work/install.log" 2>&1 || { tail -40 "$work/install.log"; exit 1; }
[ -r "$prefix/lib/libracketcs.a" ] || { echo "build-pic-racket: no $prefix/lib/libracketcs.a" >&2; exit 1; }
echo "Racket $version CS, built with -fPIC, is in $prefix"
