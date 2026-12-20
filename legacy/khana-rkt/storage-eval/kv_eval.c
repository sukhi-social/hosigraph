/* One workload, shaped like a khana's index, for LMDB 1.0 and libmdbx.
 * Built twice: -DUSE_LMDB or -DUSE_MDBX (see Makefile).
 *
 *   kv_eval bench DIR MODE [sum]   small commits, a bulk load, ranges; one line of results
 *   kv_eval build DIR [sum]        a durable bulk load, for the corruption test
 *   kv_eval scan  DIR [sum]        read every key in order; say what happened
 *
 * A key is [attribute u32][value u64][entity u64], big-endian (20 bytes, sorted
 * as an AVE index is); the data is empty.  MODE is the sync mode: for LMDB
 * sync | nometasync | nosync, for libmdbx sync | nometasync | safe_nosync.
 * "sum" turns on LMDB 1.0's page checksums (libmdbx has none to turn on).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#ifdef USE_LMDB
#include "lmdb.h"
#define ENGINE "lmdb-1.0"
typedef MDB_env ENV; typedef MDB_txn TXN; typedef MDB_cursor CUR; typedef MDB_val VAL; typedef MDB_dbi DBI;
#define VSET(v, p, n) ((v).mv_data = (void *)(p), (v).mv_size = (n))
#define VDATA(v) ((v).mv_data)
#define VSIZE(v) ((v).mv_size)
#define ERRSTR mdb_strerror
#else
#include "mdbx.h"
#define ENGINE "libmdbx"
typedef MDBX_env ENV; typedef MDBX_txn TXN; typedef MDBX_cursor CUR; typedef MDBX_val VAL; typedef MDBX_dbi DBI;
#define VSET(v, p, n) ((v).iov_base = (void *)(p), (v).iov_len = (n))
#define VDATA(v) ((v).iov_base)
#define VSIZE(v) ((v).iov_len)
#define ERRSTR mdbx_strerror
#endif

#define CHECK(rc, what) do { int _rc = (rc); if (_rc) { printf("%s: %s failed: %s (%d)\n", ENGINE, what, ERRSTR(_rc), _rc); exit(3); } } while (0)

static double now_us(void) {
  struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e6 + t.tv_nsec / 1e3;
}
static uint64_t rng = 88172645463325252ULL;
static uint64_t next_rand(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

static void put_be(unsigned char *p, uint64_t x, int n) { for (int i = n - 1; i >= 0; i--) { p[i] = x & 0xff; x >>= 8; } }
static uint64_t get_be(const unsigned char *p, int n) { uint64_t x = 0; for (int i = 0; i < n; i++) x = (x << 8) | p[i]; return x; }
static void make_key(unsigned char *k, uint32_t a, uint64_t v, uint64_t e) { put_be(k, a, 4); put_be(k + 4, v, 8); put_be(k + 12, e, 8); }

#ifdef USE_LMDB
/* FNV-1a, 64 bits: enough to notice a damaged page (not an attacker) */
static void fnv_sum(const MDB_val *src, MDB_val *dst, const MDB_val *key) {
  (void)key;
  uint64_t h = 1469598103934665603ULL;
  const unsigned char *p = src->mv_data;
  for (size_t i = 0; i < src->mv_size; i++) { h ^= p[i]; h *= 1099511628211ULL; }
  memcpy(dst->mv_data, &h, 8);
}
#endif

static ENV *env; static DBI dbi;

static void open_env(const char *dir, const char *mode, int sum) {
#ifdef USE_LMDB
  unsigned flags = 0;
  if (!strcmp(mode, "nometasync")) flags |= MDB_NOMETASYNC;
  else if (!strcmp(mode, "nosync")) flags |= MDB_NOSYNC;
  CHECK(mdb_env_create(&env), "env_create");
  CHECK(mdb_env_set_mapsize(env, (size_t)4 << 30), "set_mapsize");
  /* checksums are verified only on the remapped-page path: with a plain
     64-bit mmap LMDB 1.0 writes them but reads pages without checking */
  if (sum) { CHECK(mdb_env_set_checksum(env, fnv_sum, 8), "set_checksum"); if (sum > 1) flags |= MDB_REMAP_CHUNKS; }
  CHECK(mdb_env_open(env, dir, flags, 0644), "env_open");
  TXN *t; CHECK(mdb_txn_begin(env, NULL, 0, &t), "txn_begin");
  CHECK(mdb_dbi_open(t, NULL, 0, &dbi), "dbi_open");
  CHECK(mdb_txn_commit(t), "commit");
#else
  (void)sum;
  MDBX_env_flags_t flags = MDBX_SYNC_DURABLE;
  if (!strcmp(mode, "nometasync")) flags = MDBX_NOMETASYNC;
  else if (!strcmp(mode, "safe_nosync")) flags = MDBX_SAFE_NOSYNC;
  CHECK(mdbx_env_create(&env), "env_create");
  CHECK(mdbx_env_set_geometry(env, -1, -1, (intptr_t)4 << 30, -1, -1, -1), "set_geometry");
  CHECK(mdbx_env_open(env, dir, flags, 0644), "env_open");
  TXN *t; CHECK(mdbx_txn_begin(env, NULL, MDBX_TXN_READWRITE, &t), "txn_begin");
  CHECK(mdbx_dbi_open(t, NULL, MDBX_DB_DEFAULTS, &dbi), "dbi_open");
  CHECK(mdbx_txn_commit(t), "commit");
#endif
}

static void put1(TXN *t, uint32_t a, uint64_t v, uint64_t e) {
  unsigned char k[20]; make_key(k, a, v, e);
  VAL key, data; VSET(key, k, 20); VSET(data, "", 0);
#ifdef USE_LMDB
  CHECK(mdb_put(t, dbi, &key, &data, 0), "put");
#else
  CHECK(mdbx_put(t, dbi, &key, &data, MDBX_UPSERT), "put");
#endif
}
static TXN *wbegin(void) {
  TXN *t;
#ifdef USE_LMDB
  CHECK(mdb_txn_begin(env, NULL, 0, &t), "txn_begin");
#else
  CHECK(mdbx_txn_begin(env, NULL, MDBX_TXN_READWRITE, &t), "txn_begin");
#endif
  return t;
}
static TXN *rbegin(void) {
  TXN *t;
#ifdef USE_LMDB
  CHECK(mdb_txn_begin(env, NULL, MDB_RDONLY, &t), "txn_begin ro");
#else
  CHECK(mdbx_txn_begin(env, NULL, MDBX_TXN_RDONLY, &t), "txn_begin ro");
#endif
  return t;
}
static int commit(TXN *t) {
#ifdef USE_LMDB
  return mdb_txn_commit(t);
#else
  return mdbx_txn_commit(t);
#endif
}
static void rend(TXN *t) {
#ifdef USE_LMDB
  mdb_txn_abort(t);
#else
  mdbx_txn_abort(t);
#endif
}
static void close_env(void) {
#ifdef USE_LMDB
  mdb_env_close(env);
#else
  mdbx_env_close(env);
#endif
}

static int cmp_d(const void *a, const void *b) { double x = *(const double *)a, y = *(const double *)b; return x < y ? -1 : x > y; }

#define BULK 1000000
#define SMALL 2000

static void bulk(void) {
  for (int b = 0; b < BULK / 10000; b++) {
    TXN *t = wbegin();
    for (int i = 0; i < 10000; i++) put1(t, 1 + next_rand() % 8, next_rand() % 1000000000000ULL, (uint64_t)b * 10000 + i);
    CHECK(commit(t), "bulk commit");
  }
}

/* the newest 20 of an attribute at or below a value: a timeline page */
static int newest20(TXN *t, uint32_t a, uint64_t below) {
  CUR *c; unsigned char k[20]; make_key(k, a, below, UINT64_MAX);
  VAL key, data; VSET(key, k, 20);
  int n = 0, rc;
#ifdef USE_LMDB
  CHECK(mdb_cursor_open(t, dbi, &c), "cursor_open");
  rc = mdb_cursor_get(c, &key, &data, MDB_SET_RANGE);
  if (rc == MDB_NOTFOUND) rc = mdb_cursor_get(c, &key, &data, MDB_LAST);
  else rc = mdb_cursor_get(c, &key, &data, MDB_PREV);
  while (!rc && n < 20 && get_be(VDATA(key), 4) == a) { n++; rc = mdb_cursor_get(c, &key, &data, MDB_PREV); }
  mdb_cursor_close(c);
#else
  CHECK(mdbx_cursor_open(t, dbi, &c), "cursor_open");
  rc = mdbx_cursor_get(c, &key, &data, MDBX_SET_RANGE);
  if (rc == MDBX_NOTFOUND) rc = mdbx_cursor_get(c, &key, &data, MDBX_LAST);
  else rc = mdbx_cursor_get(c, &key, &data, MDBX_PREV);
  while (!rc && n < 20 && get_be(VDATA(key), 4) == a) { n++; rc = mdbx_cursor_get(c, &key, &data, MDBX_PREV); }
  mdbx_cursor_close(c);
#endif
  return n;
}

static void file_size(const char *dir, double *mb) {
  char p[1024];
#ifdef USE_LMDB
  snprintf(p, sizeof p, "%s/data.mdb", dir);
#else
  snprintf(p, sizeof p, "%s/mdbx.dat", dir);
#endif
  FILE *f = fopen(p, "rb"); if (!f) { *mb = -1; return; }
  fseek(f, 0, SEEK_END); *mb = ftell(f) / 1048576.0; fclose(f);
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: kv_eval bench|build|scan DIR [MODE] [sum]\n"); return 2; }
  const char *cmd = argv[1], *dir = argv[2];
  /* "sum": checksums; "sumremap": checksums, read through the remapped-page path */
  int sum = (argc > 3 && !strcmp(argv[argc - 1], "sum")) ? 1
          : (argc > 3 && !strcmp(argv[argc - 1], "sumremap")) ? 2 : 0;
  if (!strcmp(cmd, "bench")) {
    const char *mode = argc > 3 ? argv[3] : "sync";
    open_env(dir, mode, sum);
    bulk();
    static double lat[SMALL];
    for (int i = 0; i < SMALL; i++) {
      double t0 = now_us();
      TXN *t = wbegin(); put1(t, 1 + next_rand() % 8, next_rand() % 1000000000000ULL, BULK + i);
      CHECK(commit(t), "small commit");
      lat[i] = now_us() - t0;
    }
    qsort(lat, SMALL, sizeof(double), cmp_d);
    static double rl[1000];
    TXN *r = rbegin();
    for (int i = 0; i < 1000; i++) {
      double t0 = now_us();
      newest20(r, 1 + next_rand() % 8, next_rand() % 1000000000000ULL);
      rl[i] = now_us() - t0;
    }
    rend(r);
    qsort(rl, 1000, sizeof(double), cmp_d);
    close_env();
    double mb; file_size(dir, &mb);
    printf("%-9s %-12s %-9s | 1-key commit median %8.1f us  p99 %8.1f us | newest-20 range median %5.1f us | file %.0f MB\n",
           ENGINE, mode, sum == 2 ? "sum+remap" : sum ? "sum" : "", lat[SMALL / 2], lat[SMALL * 99 / 100], rl[500], mb);
  } else if (!strcmp(cmd, "build")) {
    open_env(dir, "sync", sum); bulk(); close_env();
    printf("built %d keys\n", BULK);
  } else if (!strcmp(cmd, "compact")) {
    /* kv_eval compact SRC DST [sum]: a copy with only the pages in use */
    if (argc < 4) { fprintf(stderr, "compact SRC DST\n"); return 2; }
    open_env(dir, "sync", sum);
#ifdef USE_LMDB
    CHECK(mdb_env_copy2(env, argv[3], MDB_CP_COMPACT), "copy compact");
#else
    CHECK(mdbx_env_copy(env, argv[3], MDBX_CP_COMPACT), "copy compact");
#endif
    close_env();
    printf("compacted\n");
  } else if (!strcmp(cmd, "scan")) {
    open_env(dir, "sync", sum);
    TXN *t = rbegin(); CUR *c; VAL key, data; long n = 0; int rc;
    unsigned char prev[20] = {0}; long disorder = 0; uint64_t digest = 1469598103934665603ULL;
#ifdef USE_LMDB
    CHECK(mdb_cursor_open(t, dbi, &c), "cursor_open");
    for (rc = mdb_cursor_get(c, &key, &data, MDB_FIRST); !rc; rc = mdb_cursor_get(c, &key, &data, MDB_NEXT)) {
#else
    CHECK(mdbx_cursor_open(t, dbi, &c), "cursor_open");
    for (rc = mdbx_cursor_get(c, &key, &data, MDBX_FIRST); !rc; rc = mdbx_cursor_get(c, &key, &data, MDBX_NEXT)) {
#endif
      if (VSIZE(key) != 20 || (n && memcmp(prev, VDATA(key), 20) >= 0)) disorder++;
      if (VSIZE(key) == 20) memcpy(prev, VDATA(key), 20);
      for (size_t i = 0; i < VSIZE(key); i++) { digest ^= ((unsigned char *)VDATA(key))[i]; digest *= 1099511628211ULL; }
      n++;
    }
    const char *how = rc ==
#ifdef USE_LMDB
      MDB_NOTFOUND
#else
      MDBX_NOTFOUND
#endif
      ? "read to the end" : ERRSTR(rc);
    printf("%s %s: %ld keys, %ld out of order or misshapen; stopped: %s; digest %016llx\n",
           ENGINE, sum ? "(sum)" : "", n, disorder, how, (unsigned long long)digest);
  }
  return 0;
}
