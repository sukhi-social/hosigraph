#!/usr/bin/env bash
# install-racket-windows.sh VERSION ARCH DEST   (Git Bash on Windows)
#
# Install racket-lang.org's Racket CS for Windows on this machine, at DEST, and put it on the PATH of the
# GitHub Actions steps that follow (when GITHUB_PATH is set).  For CI where setup-racket does not know the
# build: Windows arm64 (racket-VERSION-arm64-win32-cs.exe, from 8.14).  ARCH: x86_64 or arm64.
set -euo pipefail
version=${1:?VERSION}
arch=${2:?ARCH}
dest=${3:?DEST}
url="https://download.racket-lang.org/installers/$version/racket-$version-$arch-win32-cs.exe"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
echo "racket: $url"
curl -fsSL --retry 4 -o "$work/racket.exe" "$url"
# an NSIS installer: /S is silent, and /D (the last argument, unquoted) is where it goes
installer=$(cygpath -w "$work/racket.exe")
target=$(cygpath -w "$dest")
powershell -NoProfile -Command "Start-Process -Wait -FilePath '$installer' -ArgumentList '/S','/D=$target'"
[ -x "$dest/Racket.exe" ] || { echo "install-racket-windows: no $dest/Racket.exe after the installer ran" >&2; exit 1; }
if [ -n "${GITHUB_PATH:-}" ]; then cygpath -w "$dest" >> "$GITHUB_PATH"; fi
hello='(printf "installed Racket ~a (~a)\n" (version) (system-type (quote arch)))'
if ! "$dest/Racket.exe" -e "$hello"; then
  echo "install-racket-windows: Racket does not start" >&2
  echo "-- the UCRT's API sets on this machine:" >&2
  ls /c/Windows/System32 /c/Windows/System32/downlevel 2>/dev/null | grep -i "api-ms-win-crt-runtime" >&2 || echo "(none)" >&2
  echo "-- with System32/downlevel on PATH:" >&2
  PATH="/c/Windows/System32/downlevel:$PATH" "$dest/Racket.exe" -e "$hello" >&2 || true
  echo "-- the machine of Racket.exe and of the DLL:" >&2
  for f in "$dest/Racket.exe" "$dest"/lib/libracketcs*.dll; do
    pe=$(od -An -tu4 -j60 -N4 "$f" | tr -d ' '); echo "$f: 0x$(od -An -tx2 -j$((pe + 4)) -N2 "$f" | tr -d ' ')" >&2
  done
  exit 1
fi
