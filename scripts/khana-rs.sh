#!/bin/sh
# usage: scripts/khana-rs.sh
# Builds the Rust khana (khana-rs) and tells cabal where it is, in cabal.project.local: run it once before
# `cabal build`, and again after khana-rs changes.  A build with -f -khana-rust does not need it.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
cargo build --release --locked --manifest-path "$root/khana-rs/Cargo.toml"
dir="$root/khana-rs/target/release"
grep -qsF "extra-lib-dirs: $dir" "$root/cabal.project.local" ||
  printf 'package hosigraph\n  extra-lib-dirs: %s\n' "$dir" >> "$root/cabal.project.local"
