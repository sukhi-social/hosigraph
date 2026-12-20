/* khana_host from 1, 4 and 8 threads at once: calls per second and how long each waits (median, 99th and
 * 99.9th percentile, longest), for three kinds of call over a khana of 2,000 entities:
 *   trivial          a call refused at once (what handing a call to Racket's thread and back costs)
 *   entities         an entity read, on Racket's thread (khana-op)
 *   query (readers)  a query of two clauses on a unique value, by a reader place (khana-op-async)
 * make -C embed host-bench   (N=calls per thread, READERS=readers) */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include "khana_host.h"
#include "host-compat.h"
static int h; static int N;
static double now(void) { return hc_now_us(); }
static void must(int r, uint8_t *out, size_t len, const char *want) {
  if (r != 0 || len < strlen(want) || memcmp(out, want, strlen(want)) != 0) { fprintf(stderr, "bad: %d %.*s\n", r, (int)len, out); exit(1); }
}
static int kind;
static int cmpd(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return x < y ? -1 : x > y; }
enum { MAX_THREADS = 8, MAX_N = 200000 };
static double lat[MAX_THREADS][MAX_N];
static void *worker(void *arg) {
  long id = (long)(intptr_t)arg; char req[512];
  for (int i = 0; i < N; i++) {
    uint8_t *out; size_t len; int r; double t0 = now();
    int k = 1 + (int)((id * 7919 + i * 31) % 2000);
    if (kind == 0) {
      khr_arg a[] = { KHR_INT(999999), KHR_BYTES("{}", 2) };
      r = khr_call("khana-op", a, 2, &out, &len); must(r, out, len, "[:error");
    } else if (kind == 1) {
      snprintf(req, sizeof req, "{:op :entities :es [%d]}", k);
      khr_arg a[] = { KHR_INT(h), KHR_BYTES(req, strlen(req)) };
      r = khr_call("khana-op", a, 2, &out, &len); must(r, out, len, "[:ok");
    } else {
      snprintf(req, sizeof req, "{:op :query-many :qs [[\"[:find ?n :in $ ?name :where [?e :p/name ?name] [?e :p/n ?n]]\" [\"p%d\"]]]}", k);
      khr_arg a[] = { KHR_INT(h), KHR_BYTES(req, strlen(req)) };
      r = khr_call_reply("khana-op-async", a, 2, &out, &len); must(r, out, len, "[:ok");
    }
    khr_free(out);
    lat[id][i] = now() - t0;
  }
  return NULL;
}
int main(int argc, char **argv) {
  hc_init(&argc, &argv);
  char err[512]; uint8_t *out; size_t len;
  if (argc != 8) { fprintf(stderr, "usage: host-bench BOOT COLLECTS CONFIG EMBED_RKT FILE N READERS\n"); return 2; }
  if (khr_start(argv[1], argv[2], argv[3], argv[4], err, sizeof err) != 0) { fprintf(stderr, "%s\n", err); return 1; }
  const char *path = argv[5]; N = atoi(argv[6]); int readers = atoi(argv[7]);
  if (N < 1 || N > MAX_N) { fprintf(stderr, "N: 1 to %d\n", MAX_N); return 2; }
  remove(path);
  const char *schema = "{:p/name {:db/unique :db.unique/identity} :p/n {}}";
  khr_arg o[] = { KHR_BYTES(path, strlen(path)), KHR_BYTES(schema, strlen(schema)), KHR_BYTES("long", 4), KHR_INT(readers) };
  if (khr_call("khana-open-file", o, 4, &out, &len) != 0) { fprintf(stderr, "open: the call failed\n"); return 1; }
  char *opened = malloc(len + 1);
  memcpy(opened, out, len); opened[len] = 0; khr_free(out);
  if (sscanf(opened, "[:ok %d]", &h) != 1) { fprintf(stderr, "open: %s\n", opened); return 1; }
  free(opened);
  for (int i = 0; i < 2000; i++) {
    char req[256]; snprintf(req, sizeof req, "{:op :transact :ops [[:db/add %d :p/name \"p%d\"] [:db/add %d :p/n %d]]}", i + 1, i + 1, i + 1, i);
    khr_arg t[] = { KHR_INT(h), KHR_BYTES(req, strlen(req)) };
    if (khr_call("khana-op", t, 2, &out, &len) != 0) { fprintf(stderr, "write: the call failed\n"); return 1; }
    must(0, out, len, "[:ok"); khr_free(out);
  }
  const char *names[] = { "trivial", "entities", "query (readers)" };
  for (kind = 0; kind < 3; kind++) {
    if (kind == 2 && readers == 0) break;
    int save = N; N = 200; worker((void *)0); N = save;   /* warm */
    int ts[] = { 1, 4, 8 };
    for (int j = 0; j < 3; j++) {
      int T = ts[j]; hc_thread th[MAX_THREADS];
      double t0 = now();
      for (long t = 0; t < T; t++)
        if (hc_thread_start(&th[t], worker, (void *)(intptr_t)t) != 0) { fprintf(stderr, "a thread did not start\n"); return 1; }
      for (int t = 0; t < T; t++) hc_thread_join(th[t]);
      double us = now() - t0;
      static double all[MAX_THREADS * MAX_N]; int m = 0;
      for (int t = 0; t < T; t++) for (int i = 0; i < N; i++) all[m++] = lat[t][i];
      qsort(all, m, sizeof(double), cmpd);
      printf("%-16s threads %d: %8.0f calls/s  %6.1f us/call  p50 %5.0f p99 %6.0f p99.9 %6.0f max %6.0f us\n", names[kind], T, T * N / us * 1e6, us / (T * N), all[m / 2], all[m * 99 / 100], all[m * 999 / 1000], all[m - 1]);
    }
  }
  khr_arg c[] = { KHR_INT(h) }; khr_call("khana-close", c, 1, &out, &len); khr_free(out);
  remove(path);
  return 0;
}
