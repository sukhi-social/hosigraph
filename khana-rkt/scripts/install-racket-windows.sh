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
if ! "$dest/Racket.exe" -e '(printf "installed Racket ~a (~a)\n" (version) (system-type (quote arch)))'; then
  echo "install-racket-windows: Racket does not start; what was installed:" >&2
  ls "$dest" "$dest/lib" >&2 || true
  exit 1
fi
