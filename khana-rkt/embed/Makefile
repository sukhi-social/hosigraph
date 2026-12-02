# Embed khana in a C program (Racket CS's libracketcs).  Paths are those of the
# Ubuntu racket package; set them for another install.
RACKET_INCLUDE ?= /usr/include/racket
RACKET_LIB ?= /usr/lib/libracketcs.a
RACKET_BOOT_DIR ?= /usr/lib/racket
RACKET_COLLECTS_DIR ?= /usr/share/racket/collects
RACKET_CONFIG_DIR ?= /etc/racket

embed-demo: embed-demo.c
	$(CC) -O2 -o $@ $< -I$(RACKET_INCLUDE) \
	  -DRACKET_BOOT_DIR='"$(RACKET_BOOT_DIR)"' -DRACKET_COLLECTS_DIR='"$(RACKET_COLLECTS_DIR)"' \
	  -DRACKET_CONFIG_DIR='"$(RACKET_CONFIG_DIR)"' \
	  $(RACKET_LIB) -lm -ldl -lpthread -lz -llz4 -lncurses -rdynamic

run: embed-demo
	raco make ../khana/embed.rkt
	rm -f /tmp/khana-embed-demo.redb
	./embed-demo "$(abspath ../khana/embed.rkt)" /tmp/khana-embed-demo.redb
	rm -f /tmp/khana-embed-demo.redb

# khana_host (a thread of its own for Racket) called from 8 threads at once
# (the program is host-test-bin; host-test runs it, every time it is asked)
host-test-bin: host-test.c khana_host.c khana_host.h
	$(CC) -O2 -o $@ host-test.c khana_host.c -I$(RACKET_INCLUDE) $(RACKET_LIB) -lm -ldl -lpthread -lz -llz4 -lncurses -rdynamic

host-test: host-test-bin
	raco make ../khana/embed.rkt
	./host-test-bin $(RACKET_BOOT_DIR) $(RACKET_COLLECTS_DIR) $(RACKET_CONFIG_DIR) "$(abspath ../khana/embed.rkt)" /tmp 8

# what a call through khana_host costs, from 1, 4 and 8 threads (see host-bench.c)
N ?= 20000
READERS ?= 4
host-bench-bin: host-bench.c khana_host.c khana_host.h
	$(CC) -O2 -o $@ host-bench.c khana_host.c -I$(RACKET_INCLUDE) $(RACKET_LIB) -lm -ldl -lpthread -lz -llz4 -lncurses -rdynamic

host-bench: host-bench-bin
	raco make ../khana/embed.rkt
	./host-bench-bin $(RACKET_BOOT_DIR) $(RACKET_COLLECTS_DIR) $(RACKET_CONFIG_DIR) "$(abspath ../khana/embed.rkt)" /tmp/khana-host-bench.redb $(N) $(READERS)

.PHONY: run host-test host-bench clean
clean:
	rm -f embed-demo host-test-bin host-bench-bin
