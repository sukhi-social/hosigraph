#!/usr/bin/env bash
# SPDX-License-Identifier: BlueOak-1.0.0
# Build Racket CS from its source with -fPIC and install it under PREFIX, so that its libracketcs.a
# can go into a shared library (libhosi, or hosigraph's own).  No prebuilt one is known for Linux:
# Racket's own builds and Ubuntu's package have a libracketcs.a that is not position-independent.
#
#   khana-rkt/scripts/build-pic-racket.sh PREFIX [VERSION]      (VERSION: 8.10)
#
# Wants a C compiler, make, and the headers of liblz4, zlib and ncurses.  Takes some minutes.
set -euo pipefail

prefix=${1:?usage: $0 PREFIX [VERSION]}
version=${2:-8.10}
mkdir -p "$prefix"
prefix=$(cd "$prefix" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

tgz=racket-minimal-$version-src-builtpkgs.tgz
curl -fsSL --retry 4 -o "$work/$tgz" "https://download.racket-lang.org/releases/$version/installers/$tgz"
tar -xzf "$work/$tgz" -C "$work"
cd "$work/racket-$version/src"
CFLAGS="-fPIC -O2" ./configure --enable-cs --prefix="$prefix" >"$work/configure.log" 2>&1 ||
  { tail -40 "$work/configure.log"; exit 1; }
make -j"$(nproc)" >"$work/make.log" 2>&1 || { tail -60 "$work/make.log"; exit 1; }
make install >"$work/install.log" 2>&1 || { tail -40 "$work/install.log"; exit 1; }
[ -r "$prefix/lib/libracketcs.a" ] || { echo "build-pic-racket: no $prefix/lib/libracketcs.a" >&2; exit 1; }
echo "Racket $version CS, built with -fPIC, is in $prefix"
