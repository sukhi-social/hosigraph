/* khana inside a C program: boot Racket CS, load khana/embed.rkt, write and ask.
 * Build and run: see embed/README.md (or `make -C embed run`). */
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <stdint.h>
#include <stdatomic.h>
#include <unistd.h>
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

/* the number in [:ok N] */
static int ok_number(ptr results) {
  ptr bv = Scar(results);
  char answer[64];
  size_t len = (size_t)Sbytevector_length(bv);
  if (len >= sizeof answer) len = sizeof answer - 1;
  memcpy(answer, Sbytevector_data(bv), len);
  answer[len] = '\0';
  int n = -1;
  if (sscanf(answer, "[:ok %d]", &n) != 1) { fprintf(stderr, "not [:ok N]: %s\n", answer); return -1; }
  return n;
}

/* Answers of khana-query-async: called on a reader's own OS thread, with
   bytes that live only during the call. */
static atomic_int answered = 0;
static char first_answer[256];
static void on_answer(int64_t tag, const uint8_t *bytes, size_t len) {
  if (tag == 0) {
    size_t n = len < sizeof first_answer - 1 ? len : sizeof first_answer - 1;
    memcpy(first_answer, bytes, n);
    first_answer[n] = '\0';
  }
  atomic_fetch_add(&answered, 1);
}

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

  /* On disk, with 4 reader places: the questions are handed over and this
     thread goes on; the answers come to on_answer on the readers' threads. */
  if (argc < 3) return 0;
  ptr open_file = keep(Scar(racket_dynamic_require(mod, Sstring_to_symbol("khana-open-file"))));
  ptr query_async = keep(Scar(racket_dynamic_require(mod, Sstring_to_symbol("khana-query-async"))));
  ptr close = keep(Scar(racket_dynamic_require(mod, Sstring_to_symbol("khana-close"))));
  ptr fr = call(open_file, keep(Scons(bytes_of(argv[2]), list3(bytes_of("activitypub"), bytes_of(""), Sfixnum(4)))));
  print_result("open-file:", fr);
  int fh = ok_number(fr);
  if (fh < 0) return 1;
  ptr fhp = Sinteger(fh);
  print_result("transact:", call(transact, list2(fhp, bytes_of(
    "[{:db/id \"a\" :ap/id \"https://khana.example/users/alice\" :ap/preferredUsername \"alice\"}"
    " {:ap/id \"https://khana.example/users/alice/n1\" :ap/type [\"Note\"] :ap/attributedTo \"a\""
    "  :ap/published 1800000000000 :ap/content \"hello from C, on disk\"}]"))));
  ptr reply = keep(Sinteger((iptr)(intptr_t)&on_answer));
  enum { N = 10000 };
  /* hand over n questions (tags from `from`) and wait for their answers */
#define ASK_AND_WAIT(from, n) do { \
    for (int i = (from); i < (from) + (n); i++) \
      call(query_async, keep(Scons(fhp, keep(Scons(q1, keep(Scons(a1, list2(reply, Sinteger(i))))))))); \
    /* While it waits, this thread is deactivated: an active thread that is not \
       running Racket would stop the readers at their next collection. */ \
    Sdeactivate_thread(); \
    while (atomic_load(&answered) < (from) + (n)) usleep(50); \
    Sactivate_thread(); \
  } while (0)
  ASK_AND_WAIT(0, 200);                 /* the readers start, and load khana */
  printf("async:     %s\n", first_answer);
  clock_gettime(CLOCK_MONOTONIC, &t0);
  ASK_AND_WAIT(200, N);
  clock_gettime(CLOCK_MONOTONIC, &t1);
  printf("%d queries through 4 readers: %.1f us each\n", N,
         ((t1.tv_sec - t0.tv_sec) * 1e9 + (t1.tv_nsec - t0.tv_nsec)) / N / 1e3);
  print_result("close:   ", call(close, keep(Scons(fhp, Snil))));
  return 0;
}
