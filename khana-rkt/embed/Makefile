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

clean:
	rm -f embed-demo
