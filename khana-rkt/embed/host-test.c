/* khana_host from several threads at once: each opens its own khana file,
 * writes, and asks.  make -C embed host-test */
#include <pthread.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include "khana_host.h"

static const char *dir;
static int failures = 0;

static char *call(const char *fn, const khr_arg *a, int n) {
  uint8_t *out; size_t len;
  int r = khr_call(fn, a, n, &out, &len);
  if (r != 0) { fprintf(stderr, "%s: code %d\n", fn, r); __sync_fetch_and_add(&failures, 1); return strdup(""); }
  char *s = malloc(len + 1); memcpy(s, out, len); s[len] = 0; khr_free(out);
  return s;
}

static void *worker(void *arg) {
  long id = (long)arg;
  char path[512], req[256];
  snprintf(path, sizeof path, "%s/host-test-%ld.redb", dir, id);
  remove(path);
  const char *schema = "{:n {:db/valueType :db.type/long}}";
  khr_arg o[] = { KHR_BYTES(path, strlen(path)), KHR_BYTES(schema, strlen(schema)), KHR_BYTES("long", 4), KHR_INT(0) };
  char *opened = call("khana-open-file", o, 4);
  int h = 0;
  if (sscanf(opened, "[:ok %d]", &h) != 1) { fprintf(stderr, "open: %s\n", opened); __sync_fetch_and_add(&failures, 1); return NULL; }
  for (int i = 0; i < 100; i++) {
    snprintf(req, sizeof req, "{:op :transact :ops [[:db/add %d :n %d]]}", 1000 + i, i);
    khr_arg t[] = { KHR_INT(h), KHR_BYTES(req, strlen(req)) };
    free(call("khana-op", t, 2));
  }
  const char *count = "{:op :count}";
  khr_arg c[] = { KHR_INT(h), KHR_BYTES(count, strlen(count)) };
  char *n = call("khana-op", c, 2);
  if (strcmp(n, "[:ok 100]") != 0) { fprintf(stderr, "thread %ld: %s\n", id, n); __sync_fetch_and_add(&failures, 1); }
  khr_arg cl[] = { KHR_INT(h) };
  free(call("khana-close", cl, 1));
  free(n); free(opened);
  remove(path);
  return NULL;
}

int main(int argc, char **argv) {
  if (argc < 7) { fprintf(stderr, "usage: host-test BOOT COLLECTS CONFIG EMBED.rkt TMPDIR THREADS\n"); return 2; }
  char err[256];
  if (khr_start(argv[1], argv[2], argv[3], argv[4], err, sizeof err) != 0) { fprintf(stderr, "%s\n", err); return 1; }
  /* a function that is not there, and a start that is already done */
  uint8_t *out; size_t len;
  if (khr_call("no-such-function", NULL, 0, &out, &len) != -2) { fprintf(stderr, "a missing function was found\n"); failures++; }
  if (khr_start(argv[1], argv[2], argv[3], argv[4], err, sizeof err) != 0) { fprintf(stderr, "a second start failed\n"); failures++; }
  if (khr_start(argv[1], argv[2], argv[3], "/elsewhere/embed.rkt", err, sizeof err) == 0 || !strstr(err, "already running")) {
    fprintf(stderr, "a start with another door was not refused: %s\n", err); failures++;
  }
  dir = argv[5];
  int n = atoi(argv[6]);
  pthread_t ts[64];
  for (long i = 0; i < n && i < 64; i++) pthread_create(&ts[i], NULL, worker, (void *)i);
  for (int i = 0; i < n && i < 64; i++) pthread_join(ts[i], NULL);
  printf("%d threads, %d failures\n", n, failures);
  return failures ? 1 : 0;
}
