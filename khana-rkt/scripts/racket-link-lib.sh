#!/usr/bin/env bash
# racket-link-lib.sh RACKET_HOME OUT_DIR
#
# Put in OUT_DIR a library named racketcs for racket-lang.org's Racket CS, so that a program links it
# as -lracketcs (hosigraph's flag khana-racket does, with --extra-lib-dirs=OUT_DIR):
#
#   macOS    OUT_DIR/libracketcs.dylib, a copy of the library of RACKET_HOME/lib/Racket.framework (the
#            framework has only Versions/<version>/, so -framework Racket does not find it, and the library
#            calls itself by a relative path, which dyld does not search): the copy calls itself
#            @rpath/libracketcs.dylib, so the program finds it through an rpath to OUT_DIR.
#   Windows  OUT_DIR/libracketcs.dll.a, an import library for RACKET_HOME/lib/libracketcs_*.dll: GHC's
#            linker (lld) does not link a DLL itself, and the DLL's name changes with each Racket version.
#            It uses the .def that Racket ships beside the DLL (gendef makes one when there is none), and
#            dlltool or llvm-dlltool, as MinGW-w64 and MSYS2 have them.  The DLL is found at run time on
#            PATH or beside the program.
#
# It says where the boot files are, on its last line.
set -euo pipefail
home=${1:?RACKET_HOME}
out=${2:?OUT_DIR}
mkdir -p "$out"
# absolute, so that it holds in the subshell below that works elsewhere
home=$(cd "$home" && pwd)
case "$(uname -s)" in
  Darwin)
    # the first version in name order, as racketPathsHome picks the boot files (so the two agree when there are several)
    fw=$(LC_ALL=C ls -d "$home"/lib/Racket.framework/Versions/*/ 2>/dev/null | head -n 1)
    [ -n "$fw" ] && [ -e "${fw}Racket" ] || { echo "racket-link-lib: no Racket.framework/Versions/*/Racket in $home/lib" >&2; exit 1; }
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
    dll=$(ls "$home"/lib/libracketcs*.dll 2>/dev/null | head -n 1)
    [ -n "$dll" ] || { echo "racket-link-lib: no libracketcs*.dll in $home/lib" >&2; exit 1; }
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    name=$(basename "$dll")
    def=${dll%.dll}.def
    if [ ! -r "$def" ]; then
      (cd "$work" && gendef "$dll" >/dev/null)
      def=$work/${name%.dll}.def
      [ -r "$def" ] || { echo "racket-link-lib: no .def beside $dll, and gendef gave none" >&2; exit 1; }
    fi
    if command -v dlltool >/dev/null; then
      dlltool -d "$def" -D "$name" -l "$out/libracketcs.dll.a"
    else
      llvm-dlltool -m i386:x86-64 -d "$def" -D "$name" -l "$out/libracketcs.dll.a"
    fi
    echo "$out/libracketcs.dll.a (for $name)"
    boot=$home/lib
    ;;
  *) echo "racket-link-lib: for macOS and Windows; on Linux link libracketcs.a" >&2; exit 1 ;;
esac
echo "boot files: $boot"
