#!/usr/bin/env bash
# racket-link-lib.sh RACKET_HOME OUT_DIR [DLL]
#
# Put in OUT_DIR a library named racketcs for racket-lang.org's Racket CS, so that a program links it
# as -lracketcs (hosigraph's flag khana-racket does, with --extra-lib-dirs=OUT_DIR):
#
#   macOS    OUT_DIR/libracketcs.dylib, a copy of the library of RACKET_HOME/lib/Racket.framework (the
#            framework has only Versions/<version>/, so -framework Racket does not find it, and the library
#            calls itself by a relative path, which dyld does not search): the copy calls itself
#            @rpath/libracketcs.dylib, so the program finds it through an rpath to OUT_DIR.
#   Windows  OUT_DIR/libracketcs.dll.a, an import library for RACKET_HOME/lib/libracketcs_*.dll (and the
#            same as OUT_DIR/racketcs.lib, the name an MSVC-style linker looks for): GHC's linker (lld) does not
#            link a DLL itself, and the DLL's name changes with each Racket version.  It is made for the DLL's
#            own machine (x64 or arm64, read from its header), from the .def that Racket ships beside the DLL
#            (gendef makes one when there is none), with dlltool or llvm-dlltool.  The DLL is found at run time
#            on PATH or beside the program.  DLL, when given, is the one to link (the Makefile's RACKET_DLL,
#            the one it copies beside the program); by default, the first RACKET_HOME/lib/libracketcs*.dll.
#
# It says where the boot files are, on its last line.
set -euo pipefail
export LC_ALL=C     # globs in byte order: the order racketPathsHome sorts in
home=${1:?RACKET_HOME}
out=${2:?OUT_DIR}
mkdir -p "$out"
# absolute, so that it holds in the subshell below that works elsewhere
home=$(cd "$home" && pwd)
case "$(uname -s)" in
  Darwin)
    # the first version, in name order, that has both its library and its boot files: racketPathsHome picks
    # the boot files the same way, so they are this library's own
    fw=
    for v in "$home"/lib/Racket.framework/Versions/*/; do
      if [ -e "${v}Racket" ] && { [ -e "${v}boot/petite.boot" ] || [ -e "${v}petite.boot" ]; }; then fw=$v; break; fi
    done
    [ -n "$fw" ] || { echo "racket-link-lib: no version in $home/lib/Racket.framework/Versions has both Racket and its boot files" >&2; exit 1; }
    # a copy that calls itself @rpath/libracketcs.dylib (the framework's own calls itself by a relative path,
    # which dyld does not search), signed again as macOS wants once it is changed
    rm -f "$out/libracketcs.dylib"
    cp "${fw}Racket" "$out/libracketcs.dylib"
    chmod u+w "$out/libracketcs.dylib"
    install_name_tool -id @rpath/libracketcs.dylib "$out/libracketcs.dylib"
    codesign -f -s - "$out/libracketcs.dylib"
    echo "$out/libracketcs.dylib (a copy of ${fw}Racket)"
    boot=$(dirname "$(ls "$fw"boot/petite.boot "$fw"petite.boot 2>/dev/null | head -n 1)")
    ;;
  MINGW*|MSYS*|CYGWIN*)
    dll=${3:-$(ls "$home"/lib/libracketcs*.dll 2>/dev/null | head -n 1)}
    [ -n "$dll" ] || { echo "racket-link-lib: no libracketcs*.dll in $home/lib" >&2; exit 1; }
    [ -r "$dll" ] || { echo "racket-link-lib: $dll cannot be read" >&2; exit 1; }
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    name=$(basename "$dll")
    def=${dll%.dll}.def
    if [ ! -r "$def" ]; then
      (cd "$work" && gendef "$dll" >/dev/null)
      def=$work/${name%.dll}.def
      [ -r "$def" ] || { echo "racket-link-lib: no .def beside $dll, and gendef gave none" >&2; exit 1; }
    fi
    # the DLL's machine, from its PE header (the offset of the header is at 0x3c; the machine follows "PE\0\0")
    pe=$(od -An -tu4 -j60 -N4 "$dll" | tr -d ' ')
    machine=$(od -An -tx2 -j$((pe + 4)) -N2 "$dll" | tr -d ' ')
    case $machine in
      8664) llvm_m=i386:x86-64; gnu=dlltool ;;
      aa64) llvm_m=arm64;       gnu= ;;          # MinGW's dlltool is for x86
      *) echo "racket-link-lib: $name is for machine 0x$machine, not x64 or arm64" >&2; exit 1 ;;
    esac
    llvm=$(command -v llvm-dlltool || ls "/c/Program Files/LLVM/bin/llvm-dlltool.exe" 2>/dev/null || true)
    if [ -n "$gnu" ] && command -v "$gnu" >/dev/null; then
      "$gnu" -d "$def" -D "$name" -l "$out/libracketcs.dll.a"
    elif [ -n "$llvm" ]; then
      "$llvm" -m "$llvm_m" -d "$def" -D "$name" -l "$out/libracketcs.dll.a"
    else
      echo "racket-link-lib: no dlltool for 0x$machine (llvm-dlltool, from LLVM, makes one for x64 and arm64)" >&2; exit 1
    fi
    cp "$out/libracketcs.dll.a" "$out/racketcs.lib"
    echo "$out/libracketcs.dll.a and racketcs.lib (for $name, machine 0x$machine)"
    boot=$home/lib
    ;;
  *) echo "racket-link-lib: for macOS and Windows; on Linux link libracketcs.a" >&2; exit 1 ;;
esac
echo "boot files: $boot"
