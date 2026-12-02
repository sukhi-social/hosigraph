# Embed khana in a C program (Racket CS's libracketcs).  On Linux the paths are
# those of the Ubuntu racket package, or, with RACKET_PREFIX, those of a Racket
# installed under that prefix (as ../scripts/build-pic-racket.sh does); or set them.
#
# macOS: a Racket from racket-lang.org (RACKET_HOME, its top directory); the
# program links the library of the Racket framework in its lib/ (the framework
# has only Versions/<version>/, so it is linked by that path, not -framework),
# and the boot files are in the framework too.
# Windows (MSYS2 or Git Bash; x64 or arm64, with gcc or clang): the same,
# linking lib/libracketcs*.dll through an import library that
# ../scripts/racket-link-lib.sh makes in racket-lib/ (for the DLL's own machine),
# with the boot files beside the DLL; the DLL is copied next to the program so
# that it is found when it runs.  The programs are named *.exe there.
UNAME := $(shell uname -s)
ifeq ($(UNAME),Darwin)
RACKET_HOME ?= /Applications/Racket
RACKET_INCLUDE ?= $(RACKET_HOME)/include
RACKET_FW_VERSION ?= $(firstword $(wildcard $(RACKET_HOME)/lib/Racket.framework/Versions/*))
RACKET_BOOT_DIR ?= $(patsubst %/,%,$(dir $(firstword $(wildcard $(RACKET_FW_VERSION)/boot/petite.boot $(RACKET_FW_VERSION)/petite.boot))))
RACKET_COLLECTS_DIR ?= $(RACKET_HOME)/collects
RACKET_CONFIG_DIR ?= $(RACKET_HOME)/etc
RACKET_LINK ?= $(RACKET_FW_VERSION)/Racket -Wl,-rpath,$(RACKET_HOME)/lib
# the library calls itself Racket.framework/Versions/<version>/Racket, a path dyld does not search: the program is
# told to look for it through its rpath (and signed again, as macOS wants once a program is changed)
RACKET_FW_NAME = $(patsubst $(RACKET_HOME)/lib/%,%,$(RACKET_FW_VERSION))/Racket
fix-install-name = install_name_tool -change $(RACKET_FW_NAME) @rpath/$(RACKET_FW_NAME) $@ && codesign -f -s - $@
else ifneq (,$(filter MINGW% MSYS% CYGWIN%,$(UNAME)))
RACKET_HOME ?= C:/PROGRA~1/Racket
RACKET_INCLUDE ?= $(RACKET_HOME)/include
RACKET_DLL ?= $(firstword $(wildcard $(RACKET_HOME)/lib/libracketcs*.dll))
RACKET_BOOT_DIR ?= $(RACKET_HOME)/lib
RACKET_COLLECTS_DIR ?= $(RACKET_HOME)/collects
RACKET_CONFIG_DIR ?= $(RACKET_HOME)/etc
RACKET_LINK ?= -Lracket-lib -lracketcs -lshell32
EXE = .exe
prepare = ../scripts/racket-link-lib.sh "$(RACKET_HOME)" racket-lib "$(RACKET_DLL)"
else ifdef RACKET_PREFIX
# a Racket built from its source and installed under a prefix (../scripts/build-pic-racket.sh)
RACKET_INCLUDE ?= $(RACKET_PREFIX)/include/racket
RACKET_LIB ?= $(RACKET_PREFIX)/lib/libracketcs.a
RACKET_BOOT_DIR ?= $(RACKET_PREFIX)/lib/racket
RACKET_COLLECTS_DIR ?= $(RACKET_PREFIX)/share/racket/collects
RACKET_CONFIG_DIR ?= $(RACKET_PREFIX)/etc/racket
RACKET_LINK ?= $(RACKET_LIB) -lm -ldl -lpthread -lz -llz4 -lncurses -Wl,--export-dynamic-symbol='rktio_*'
else
RACKET_INCLUDE ?= /usr/include/racket
RACKET_LIB ?= /usr/lib/libracketcs.a
RACKET_BOOT_DIR ?= /usr/lib/racket
RACKET_COLLECTS_DIR ?= /usr/share/racket/collects
RACKET_CONFIG_DIR ?= /etc/racket
RACKET_LINK ?= $(RACKET_LIB) -lm -ldl -lpthread -lz -llz4 -lncurses -Wl,--export-dynamic-symbol='rktio_*'
endif

prepare ?= true

# scratch files go here; the door (khana/embed.rkt) is this
ifdef RACKET_DLL
# Racket on Windows reads Windows paths (C:/...), not MSYS ones (/c/...)
TMP_DIR ?= $(shell cygpath -m "$(or $(TEMP),/tmp)")
EMBED_RKT ?= $(shell cygpath -m "$(abspath ../khana/embed.rkt)")
else
TMP_DIR ?= $(or $(TMPDIR),/tmp)
EMBED_RKT ?= $(abspath ../khana/embed.rkt)
endif

# Windows finds a DLL next to the program; macOS, the framework through the rpath
ifdef RACKET_DLL
copy-dll = cp $(RACKET_DLL) .
else ifdef RACKET_FW_VERSION
copy-dll = $(fix-install-name)
else
copy-dll =
endif

embed-demo: embed-demo.c
	$(prepare)
	$(CC) -O2 -o $@$(EXE) $< -I"$(RACKET_INCLUDE)" \
	  -DRACKET_BOOT_DIR='"$(RACKET_BOOT_DIR)"' -DRACKET_COLLECTS_DIR='"$(RACKET_COLLECTS_DIR)"' \
	  -DRACKET_CONFIG_DIR='"$(RACKET_CONFIG_DIR)"' \
	  $(RACKET_LINK)
	$(copy-dll)

run: embed-demo
	raco make ../khana/embed.rkt ../khana/embed-reader.rkt
	rm -f "$(TMP_DIR)/khana-embed-demo.redb"
	./embed-demo "$(EMBED_RKT)" "$(TMP_DIR)/khana-embed-demo.redb"
	rm -f "$(TMP_DIR)/khana-embed-demo.redb"

# khana_host (a thread of its own for Racket) called from 8 threads at once
# (the program is host-test-bin; host-test runs it, every time it is asked)
host-test-bin: host-test.c khana_host.c khana_host.h host-compat.h
	$(prepare)
	$(CC) -O2 -o $@$(EXE) host-test.c khana_host.c -I"$(RACKET_INCLUDE)" $(RACKET_LINK)
	$(copy-dll)

host-test: host-test-bin
	raco make ../khana/embed.rkt ../khana/embed-reader.rkt
	./host-test-bin "$(RACKET_BOOT_DIR)" "$(RACKET_COLLECTS_DIR)" "$(RACKET_CONFIG_DIR)" "$(EMBED_RKT)" "$(TMP_DIR)" 8

# what a call through khana_host costs, from 1, 4 and 8 threads (see host-bench.c)
N ?= 20000
READERS ?= 4
host-bench-bin: host-bench.c khana_host.c khana_host.h host-compat.h
	$(prepare)
	$(CC) -O2 -o $@$(EXE) host-bench.c khana_host.c -I"$(RACKET_INCLUDE)" $(RACKET_LINK)
	$(copy-dll)

host-bench: host-bench-bin
	raco make ../khana/embed.rkt ../khana/embed-reader.rkt
	./host-bench-bin "$(RACKET_BOOT_DIR)" "$(RACKET_COLLECTS_DIR)" "$(RACKET_CONFIG_DIR)" "$(EMBED_RKT)" "$(TMP_DIR)/khana-host-bench.redb" $(N) $(READERS)

.PHONY: run host-test host-bench clean
clean:
	rm -rf embed-demo host-test-bin host-bench-bin *.exe libracketcs*.dll racket-lib
