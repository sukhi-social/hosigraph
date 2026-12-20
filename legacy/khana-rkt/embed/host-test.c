/* khana_host from several threads at once: each opens its own khana file (with two reader places),
 * writes, and asks, on the Racket thread and through its readers.  make -C embed host-test */
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include "khana_host.h"
#include "host-compat.h"

static const char *dir;
static int failures = 0;

static char *call(const char *fn, const khr_arg *a, int n) {
  uint8_t *out; size_t len;
  int r = khr_call(fn, a, n, &out, &len);
  if (r != 0) { fprintf(stderr, "%s: code %d\n", fn, r); __sync_fetch_and_add(&failures, 1); return strdup(""); }
  char *s = malloc(len + 1); memcpy(s, out, len); s[len] = 0; khr_free(out);
  return s;
}

static char *reply_call(const char *fn, const khr_arg *a, int n) {
  uint8_t *out; size_t len;
  int r = khr_call_reply(fn, a, n, &out, &len);
  if (r != 0) { fprintf(stderr, "%s: code %d\n", fn, r); __sync_fetch_and_add(&failures, 1); return strdup(""); }
  char *s = malloc(len + 1); memcpy(s, out, len); s[len] = 0; khr_free(out);
  return s;
}

static void *worker(void *arg) {
  long id = (long)(intptr_t)arg;
  char path[512], req[256];
  snprintf(path, sizeof path, "%s/host-test-%ld.redb", dir, id);
  remove(path);
  const char *schema = "{:n {:db/valueType :db.type/long}}";
  khr_arg o[] = { KHR_BYTES(path, strlen(path)), KHR_BYTES(schema, strlen(schema)), KHR_BYTES("long", 4), KHR_INT(2) };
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
  /* the same reads, by this khana's reader places, while the other threads write and read */
  for (int i = 0; i < 50; i++) {
    char *a = reply_call("khana-op-async", c, 2);
    if (strcmp(a, "[:ok 100]") != 0) { fprintf(stderr, "thread %ld, async %d: %s\n", id, i, a); __sync_fetch_and_add(&failures, 1); }
    free(a);
  }
  const char *one = "{:op :entity :e 1007}";
  khr_arg e[] = { KHR_INT(h), KHR_BYTES(one, strlen(one)) };
  char *ent = reply_call("khana-op-async", e, 2);
  if (strcmp(ent, "[:ok [[:n 7]]]") != 0) { fprintf(stderr, "thread %ld, entity: %s\n", id, ent); __sync_fetch_and_add(&failures, 1); }
  free(ent);
  /* a write is not a reader's: refused before it is handed over, and that refusal is the answer */
  const char *w = "{:op :transact :ops []}";
  khr_arg wa[] = { KHR_INT(h), KHR_BYTES(w, strlen(w)) };
  char *refused = reply_call("khana-op-async", wa, 2);
  if (strncmp(refused, "[:error ", 8) != 0) { fprintf(stderr, "thread %ld, write: %s\n", id, refused); __sync_fetch_and_add(&failures, 1); }
  free(refused);
  khr_arg cl[] = { KHR_INT(h) };
  free(call("khana-close", cl, 1));
  free(n); free(opened);
  remove(path);
  return NULL;
}

int main(int argc, char **argv) {
  hc_init(&argc, &argv);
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
  hc_thread ts[64];
  int started = 0;
  for (long i = 0; i < n && i < 64; i++, started++)
    if (hc_thread_start(&ts[i], worker, (void *)(intptr_t)i) != 0) { fprintf(stderr, "a thread did not start\n"); failures++; break; }
  for (int i = 0; i < started; i++) hc_thread_join(ts[i]);
  printf("%d threads, %d failures\n", n, failures);
  return failures ? 1 : 0;
}
