/* khana inside a C program: boot Racket CS, load khana/embed.rkt, write and ask.
 * Build and run: see embed/README.md (or `make -C embed run`). */
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "chezscheme.h"
#include "racketcs.h"

/* Racket's collector moves objects: anything a C variable holds across
   another allocation must be locked, and unlocked when done. */
static ptr keep(ptr x) { Slock_object(x); return x; }

static ptr bytes_of(const char *s) {
  iptr n = (iptr)strlen(s);
  ptr bv = Smake_bytevector(n, 0);
  memcpy(Sbytevector_data(bv), s, (size_t)n);
  return keep(bv);
}

/* (list a b) / (list a b c), built after every part exists and is locked */
static ptr list2(ptr a, ptr b) { return keep(Scons(a, keep(Scons(b, Snil)))); }
static ptr list3(ptr a, ptr b, ptr c) { return keep(Scons(a, list2(b, c))); }

/* racket_apply gives a list of the results; ours is one bytevector */
static void print_result(const char *label, ptr results) {
  ptr bv = Scar(results);  /* read at once, before anything else allocates */
  printf("%s %.*s\n", label, (int)Sbytevector_length(bv), (const char *)Sbytevector_data(bv));
}

static ptr call(ptr proc, ptr args) { return racket_apply(proc, args); }

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s PATH/TO/khana/embed.rkt\n", argv[0]); return 2; }
  racket_boot_arguments_t ba;
  memset(&ba, 0, sizeof(ba));
  ba.boot1_path = RACKET_BOOT_DIR "/petite.boot";
  ba.boot2_path = RACKET_BOOT_DIR "/scheme.boot";
  ba.boot3_path = RACKET_BOOT_DIR "/racket.boot";
  ba.exec_file = argv[0];
  ba.collects_dir = RACKET_COLLECTS_DIR;
  ba.config_dir = RACKET_CONFIG_DIR;
  racket_boot(&ba);

  ptr mod = list2(Sstring_to_symbol("file"), keep(Sstring(argv[1])));
  ptr open = keep(Scar(racket_dynamic_require(mod, Sstring_to_symbol("khana-open"))));
  ptr transact = keep(Scar(racket_dynamic_require(mod, Sstring_to_symbol("khana-transact"))));
  ptr query = keep(Scar(racket_dynamic_require(mod, Sstring_to_symbol("khana-query"))));

  ptr r = call(open, list2(bytes_of("activitypub"), bytes_of("uuidv7")));
  print_result("open:    ", r);
  /* the answer is [:ok 1]: the handle is the number in it.  A bytevector has
     no NUL at its end, so it is copied into one that has. */
  ptr bv = Scar(r);
  char answer[64];
  size_t len = (size_t)Sbytevector_length(bv);
  if (len >= sizeof answer) len = sizeof answer - 1;
  memcpy(answer, Sbytevector_data(bv), len);
  answer[len] = '\0';
  int handle = 0;
  if (sscanf(answer, "[:ok %d]", &handle) != 1) { fprintf(stderr, "open failed: %s\n", answer); return 1; }
  ptr h = Sinteger(handle);

  print_result("transact:", call(transact, list2(h, bytes_of(
    "[{:db/id \"a\" :ap/id \"https://khana.example/users/alice\" :ap/preferredUsername \"alice\"}"
    " {:ap/id \"https://khana.example/users/alice/n1\" :ap/type [\"Note\"] :ap/attributedTo \"a\""
    "  :ap/published 1800000000000 :ap/content \"hello from C\"}]"))));

  print_result("query:   ", call(query, list3(h, bytes_of(
    "[:find ?c ?at :in $ ?iri :where [?a :ap/id ?iri] [?n :ap/attributedTo ?a]"
    " [?n :ap/content ?c] [?n :ap/published ?at] :order-by [?at :desc] :limit 20]"),
    bytes_of("[\"https://khana.example/users/alice\"]"))));

  print_result("error:   ", call(query, list3(h, bytes_of("[:find ?x :where]"), bytes_of("[]"))));

  /* the time of one call, from C */
  ptr q1 = bytes_of("[:find ?c . :in $ ?iri :where [?a :ap/id ?iri] [?n :ap/attributedTo ?a] [?n :ap/content ?c]]");
  ptr a1 = bytes_of("[\"https://khana.example/users/alice\"]");
  ptr args = list3(h, q1, a1);
  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  for (int i = 0; i < 10000; i++) call(query, args);
  clock_gettime(CLOCK_MONOTONIC, &t1);
  printf("10000 queries from C: %.1f us each\n",
         ((t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec)) / 1e4 / 1e3);
  return 0;
}
