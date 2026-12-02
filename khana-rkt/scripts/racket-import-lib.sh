#!/usr/bin/env bash
# racket-import-lib.sh RACKET_HOME OUT_DIR
#
# Windows: make OUT_DIR/libracketcs.dll.a, an import library for racket-lang.org's Racket CS DLL
# (RACKET_HOME/lib/libracketcs_*.dll), so that a program can link it as -lracketcs (hosigraph's flag
# khana-racket does: --extra-lib-dirs=OUT_DIR).  GHC's linker (lld) does not link a DLL itself, and the
# DLL's name changes with each Racket version.  It uses the .def that Racket ships beside the DLL
# (gendef makes one when there is none), and dlltool or llvm-dlltool, as MinGW-w64 and MSYS2 have them.
# The DLL is not copied: it is found at run time on PATH.
set -euo pipefail
home=${1:?RACKET_HOME}
out=${2:?OUT_DIR}
dll=$(ls "$home"/lib/libracketcs*.dll 2>/dev/null | head -n 1)
[ -n "$dll" ] || { echo "racket-import-lib: no libracketcs*.dll in $home/lib" >&2; exit 1; }
mkdir -p "$out"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
name=$(basename "$dll")
def=${dll%.dll}.def
if [ ! -r "$def" ]; then
  (cd "$work" && gendef "$dll" >/dev/null)
  def=$work/${name%.dll}.def
  [ -r "$def" ] || { echo "racket-import-lib: no .def beside $dll, and gendef gave none" >&2; exit 1; }
fi
if command -v dlltool >/dev/null; then tool=dlltool; else tool=llvm-dlltool; fi
case $tool in
  dlltool) dlltool -d "$def" -D "$name" -l "$out/libracketcs.dll.a" ;;
  *)       llvm-dlltool -m i386:x86-64 -d "$def" -D "$name" -l "$out/libracketcs.dll.a" ;;
esac
echo "$out/libracketcs.dll.a (for $name)"
