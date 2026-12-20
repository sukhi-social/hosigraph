/* khana_host: see khana_host.h. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
/* Racket's headers from the include directories given (-I, --extra-include-dirs), or else Ubuntu's package's, under
 * /usr/include/racket.  The first are tried first so that a Racket given on purpose wins over Ubuntu's, whose
 * racket_boot_arguments_t (8.10) is not that of another version: compiled against the wrong one, Racket does not boot. */
#if defined(__has_include)
#if __has_include("racketcs.h")
#include "chezscheme.h"
#include "racketcs.h"
#else
#include <racket/chezscheme.h>
#include <racket/racketcs.h>
#endif
#else
#include "chezscheme.h"
#include "racketcs.h"
#endif
#include "khana_host.h"

/* Threads, locks and the clock: POSIX on Linux and macOS, Win32 on Windows
 * (built with GCC or Clang there, as GHC's toolchain is: the __atomic builtins
 * are theirs). */
#ifdef _WIN32
#include <windows.h>
#include <process.h>
#include <io.h>
typedef SRWLOCK kh_mutex;
typedef CONDITION_VARIABLE kh_cond;
#define KH_MUTEX_INIT SRWLOCK_INIT
#define KH_COND_INIT CONDITION_VARIABLE_INIT
static void mutex_init(kh_mutex *m) { InitializeSRWLock(m); }
static void mutex_destroy(kh_mutex *m) { (void)m; }
static void mutex_lock(kh_mutex *m) { AcquireSRWLockExclusive(m); }
static void mutex_unlock(kh_mutex *m) { ReleaseSRWLockExclusive(m); }
static void cond_init(kh_cond *c) { InitializeConditionVariable(c); }
static void cond_destroy(kh_cond *c) { (void)c; }
static void cond_wait(kh_cond *c, kh_mutex *m) { SleepConditionVariableSRW(c, m, INFINITE, 0); }
static void cond_signal(kh_cond *c) { WakeConditionVariable(c); }
static void cond_broadcast(kh_cond *c) { WakeAllConditionVariable(c); }
/* set once by clock_init, in khr_start before the Racket thread starts (so before any caller can spin) */
static LARGE_INTEGER freq;
static void clock_init(void) { QueryPerformanceFrequency(&freq); }
static long long now_ns(void) {
  LARGE_INTEGER t;
  QueryPerformanceCounter(&t);
  return (long long)((double)t.QuadPart * 1e9 / (double)freq.QuadPart);
}
static void *racket_thread(void *);
static unsigned __stdcall racket_thread_win(void *arg) { racket_thread(arg); return 0; }
/* a detached thread with this much stack */
static int start_thread(size_t stack) {
  uintptr_t h = _beginthreadex(NULL, (unsigned)stack, racket_thread_win, NULL, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
  if (!h) return -1;
  CloseHandle((HANDLE)h);
  return 0;
}
/* the paths are UTF-8 (as Racket reads them): asked of Windows in UTF-16 */
static int file_readable(const char *p) {
  wchar_t w[4096];
  if (MultiByteToWideChar(CP_UTF8, MB_ERR_INVALID_CHARS, p, -1, w, (int)(sizeof w / sizeof w[0])) == 0) return 0;
  return _waccess(w, 4) == 0;
}
#else
#include <pthread.h>
#include <time.h>
#include <unistd.h>
typedef pthread_mutex_t kh_mutex;
typedef pthread_cond_t kh_cond;
#define KH_MUTEX_INIT PTHREAD_MUTEX_INITIALIZER
#define KH_COND_INIT PTHREAD_COND_INITIALIZER
static void mutex_init(kh_mutex *m) { pthread_mutex_init(m, NULL); }
static void mutex_destroy(kh_mutex *m) { pthread_mutex_destroy(m); }
static void mutex_lock(kh_mutex *m) { pthread_mutex_lock(m); }
static void mutex_unlock(kh_mutex *m) { pthread_mutex_unlock(m); }
static void cond_init(kh_cond *c) { pthread_cond_init(c, NULL); }
static void cond_destroy(kh_cond *c) { pthread_cond_destroy(c); }
static void cond_wait(kh_cond *c, kh_mutex *m) { pthread_cond_wait(c, m); }
static void cond_signal(kh_cond *c) { pthread_cond_signal(c); }
static void cond_broadcast(kh_cond *c) { pthread_cond_broadcast(c); }
static void clock_init(void) {}
static long long now_ns(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (long long)t.tv_sec * 1000000000LL + t.tv_nsec;
}
static void *racket_thread(void *);
static int start_thread(size_t stack) {
  pthread_t t;
  pthread_attr_t attr;
  pthread_attr_init(&attr);
  pthread_attr_setstacksize(&attr, stack);
  pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
  int r = pthread_create(&t, &attr, racket_thread, NULL);
  pthread_attr_destroy(&attr);
  return r == 0 ? 0 : -1;
}
static int file_readable(const char *p) { return access(p, R_OK) == 0; }
#endif

#define MAX_ARGS 8
#define MAX_FNS 32

/* A call, on its caller's stack, queued for the Racket thread. */
typedef struct call {
  const char *fn;
  const khr_arg *args;
  int nargs;
  int code;
  uint8_t *out;
  size_t out_len;
  struct call *next;
  int done;                        /* set (under lock) when the Racket thread is through with it */
  kh_cond c;                /* its caller waits on it */
} call_t;

static kh_mutex lock = KH_MUTEX_INIT;
static kh_cond changed = KH_COND_INIT;   /* the state (starting, ready, failed) */
static kh_cond has_call = KH_COND_INIT;  /* for the Racket thread: a call is queued */
static int state = 0;              /* 0 not started, 1 starting, 2 ready, 3 failed */
static char start_error[256];
static call_t *first = NULL, *last = NULL;   /* the queue, oldest first */
static int racket_waiting = 0;     /* the Racket thread is asleep on has_call */

/* Waking a thread that sleeps on a condition variable takes tens of
 * microseconds on some machines (some 20 in a small VM), more than a light
 * call itself, so a waiter first spins a little: the Racket thread, for the
 * next call (calls tend to come one after another), and one caller at a time
 * for its answer.  Not more than one caller: callers spinning on every core
 * would take them from the Racket thread and the readers. */
#define SPIN_NS 50000L
#define MAX_SPINNERS 1
static int spinners = 0;           /* callers spinning now */

static inline void cpu_relax(void) {
#if defined(__x86_64__) || defined(__i386__)
  __builtin_ia32_pause();
#elif defined(__aarch64__)
  __asm__ __volatile__("yield");
#endif
}

/* the queue has a call in it, read without the lock */
static int queued(const void *unused) { (void)unused; return __atomic_load_n(&first, __ATOMIC_ACQUIRE) != NULL; }
static int flag_set(const void *flag) { return __atomic_load_n((const int *)flag, __ATOMIC_ACQUIRE) != 0; }

/* until ready(arg), for SPIN_NS at most; the waiter then sleeps (under the lock) as before */
static void spin_until(int (*ready)(const void *), const void *arg) {
  long long end = now_ns() + SPIN_NS;
  for (int i = 0; !ready(arg); i++) {
    cpu_relax();
    if ((i & 63) == 63 && now_ns() > end) return;
  }
}

static void caller_spin(const int *flag) {
  if (__atomic_add_fetch(&spinners, 1, __ATOMIC_ACQ_REL) <= MAX_SPINNERS) spin_until(flag_set, flag);
  __atomic_sub_fetch(&spinners, 1, __ATOMIC_ACQ_REL);
}

static struct {
  const char *boot_dir, *collects_dir, *config_dir, *embed_rkt;
} where;

/* the door's functions, found by name once */
static struct { char *name; ptr proc; } fns[MAX_FNS];
static int nfns = 0;
static ptr door_module;
static ptr door;                   /* khana-door */

static ptr find_fn(const char *name) {
  for (int i = 0; i < nfns; i++)
    if (strcmp(fns[i].name, name) == 0) return fns[i].proc;
  if (nfns == MAX_FNS) return Sfalse;
  /* khana-door gives #f for a name that is not there, where dynamic-require would raise */
  ptr proc = Scar(racket_apply(door, Scons(Sstring_to_symbol(name), Snil)));
  if (!Sprocedurep(proc)) return Sfalse;
  Slock_object(proc);
  fns[nfns].name = strdup(name);
  fns[nfns].proc = proc;
  nfns++;
  return proc;
}

static void run(call_t *c) {
  ptr proc = find_fn(c->fn);
  if (proc == Sfalse || c->nargs < 0 || c->nargs > MAX_ARGS) { c->code = -2; return; }
  ptr parts[MAX_ARGS];
  for (int i = 0; i < c->nargs; i++) {
    const khr_arg *a = &c->args[i];
    if (a->kind == KHR_ARG_INT) {
      parts[i] = Sinteger64(a->i);
    } else {
      parts[i] = Smake_bytevector((iptr)a->len, 0);
      if (a->len) memcpy(Sbytevector_data(parts[i]), a->p, a->len);
    }
    Slock_object(parts[i]);
  }
  ptr list = Snil;
  for (int i = c->nargs - 1; i >= 0; i--) list = Scons(parts[i], list);
  ptr results = racket_apply(proc, list);
  for (int i = 0; i < c->nargs; i++) Sunlock_object(parts[i]);
  ptr bv = Scar(results);
  if (!Sbytevectorp(bv)) { c->code = -2; return; }
  size_t n = (size_t)Sbytevector_length(bv);
  c->out = malloc(n ? n : 1);
  if (n) memcpy(c->out, Sbytevector_data(bv), n);
  c->out_len = n;
  c->code = 0;
}

/* (An experiment, KHANA_SERVE_IN_RACKET=1.)  The loop below, turned round: Racket runs it (khana-serve in
 * khana/embed.rkt), and comes to C only to wait for the next call (serve_wait, a blocking callout: the thread is
 * deactivated while it waits) and to hand an answer back (serve_done).  So between calls the thread is in Racket, in
 * a call it made, not out of Racket altogether, and the place's scheduler is what Racket expects it to be: Racket 9's
 * parallel threads need that (seen: readers as parallel threads stop for good while the thread is out of Racket). */
static call_t *serve_wait(void) {
  spin_until(queued, NULL);
  mutex_lock(&lock);
  while (first == NULL) {
    racket_waiting = 1;
    cond_wait(&has_call, &lock);
    racket_waiting = 0;
  }
  call_t *c = first;
  __atomic_store_n(&first, c->next, __ATOMIC_RELEASE);
  if (!c->next) last = NULL;
  mutex_unlock(&lock);
  return c;
}
static const char *serve_fn(call_t *c) { return c->fn; }
static int serve_nargs(call_t *c) { return c->nargs; }
static int serve_arg_is_int(call_t *c, int i) { return c->args[i].kind == KHR_ARG_INT; }
static int64_t serve_arg_int(call_t *c, int i) { return c->args[i].i; }
static const void *serve_arg_ptr(call_t *c, int i) { return c->args[i].p; }
static size_t serve_arg_len(call_t *c, int i) { return c->args[i].len; }
/* code 0 and the answer's bytes, or code -2 (no such function, or not an answer) */
static void serve_done(call_t *c, const uint8_t *bytes, size_t n, int code) {
  c->code = code;
  if (code == 0) {
    c->out = malloc(n ? n : 1);
    if (n) memcpy(c->out, bytes, n);
    c->out_len = n;
  }
  mutex_lock(&lock);
  __atomic_store_n(&c->done, 1, __ATOMIC_RELEASE);
  cond_signal(&c->c);
  mutex_unlock(&lock);
}

static void *racket_thread(void *unused) {
  (void)unused;
  char boot1[4096], boot2[4096], boot3[4096];
  snprintf(boot1, sizeof boot1, "%s/petite.boot", where.boot_dir);
  snprintf(boot2, sizeof boot2, "%s/scheme.boot", where.boot_dir);
  snprintf(boot3, sizeof boot3, "%s/racket.boot", where.boot_dir);
  racket_boot_arguments_t ba;
  memset(&ba, 0, sizeof ba);
  ba.boot1_path = boot1;
  ba.boot2_path = boot2;
  ba.boot3_path = boot3;
  ba.exec_file = "khana-host";
  ba.collects_dir = where.collects_dir;
  ba.config_dir = where.config_dir;
  racket_boot(&ba);
  door_module = Scons(Sstring_to_symbol("file"), Scons(Sstring_utf8(where.embed_rkt, -1), Snil));
  Slock_object(door_module);
  door = Scar(racket_dynamic_require(door_module, Sstring_to_symbol("khana-door")));
  Slock_object(door);

  mutex_lock(&lock);
  state = 2;
  cond_broadcast(&changed);
  mutex_unlock(&lock);

  const char *serve_env = getenv("KHANA_SERVE_IN_RACKET");
  if (serve_env && *serve_env && strcmp(serve_env, "0") != 0) {
    ptr serve = Scar(racket_apply(door, Scons(Sstring_to_symbol("khana-serve"), Snil)));
    if (Sprocedurep(serve)) {
      ptr addrs = Snil;
      void *fs[] = { (void *)serve_wait, (void *)serve_fn, (void *)serve_nargs, (void *)serve_arg_is_int,
                     (void *)serve_arg_int, (void *)serve_arg_ptr, (void *)serve_arg_len, (void *)serve_done };
      for (int i = (int)(sizeof fs / sizeof fs[0]) - 1; i >= 0; i--) addrs = Scons(Sinteger64((intptr_t)fs[i]), addrs);
      racket_apply(serve, addrs);     /* does not return */
    }
  }

  for (;;) {
    /* waiting is done deactivated, so the reader places can collect meanwhile */
    Sdeactivate_thread();
    spin_until(queued, NULL);
    mutex_lock(&lock);
    while (first == NULL) {
      racket_waiting = 1;
      cond_wait(&has_call, &lock);
      racket_waiting = 0;
    }
    mutex_unlock(&lock);
    Sactivate_thread();
    /* the queued calls, one after another, while there are any */
    for (;;) {
      mutex_lock(&lock);
      call_t *c = first;
      if (c) { __atomic_store_n(&first, c->next, __ATOMIC_RELEASE); if (!c->next) last = NULL; }
      mutex_unlock(&lock);
      if (!c) break;
      run(c);
      mutex_lock(&lock);
      __atomic_store_n(&c->done, 1, __ATOMIC_RELEASE);
      cond_signal(&c->c);
      mutex_unlock(&lock);
    }
  }
  return NULL;
}

static int readable(const char *dir, const char *file) {
  char p[4096];
  snprintf(p, sizeof p, "%s%s%s", dir, file ? "/" : "", file ? file : "");
  return file_readable(p);
}

/* the paths Racket was started with are these */
static int same_place(const char *boot_dir, const char *collects_dir, const char *config_dir, const char *embed_rkt) {
  return strcmp(where.boot_dir, boot_dir) == 0 && strcmp(where.collects_dir, collects_dir) == 0
      && strcmp(where.config_dir, config_dir) == 0 && strcmp(where.embed_rkt, embed_rkt) == 0;
}

int khr_start(const char *boot_dir, const char *collects_dir, const char *config_dir,
              const char *embed_rkt, char *err, size_t err_len) {
  mutex_lock(&lock);
  if (state == 0) {
    /* what booting would die of, said here instead */
    const char *missing = NULL;
    if (!readable(boot_dir, "petite.boot") || !readable(boot_dir, "scheme.boot") || !readable(boot_dir, "racket.boot"))
      missing = "the boot files (petite.boot, scheme.boot, racket.boot) are not in the boot directory";
    else if (!readable(collects_dir, NULL)) missing = "the collects directory cannot be read";
    else if (!readable(embed_rkt, NULL)) missing = "khana/embed.rkt cannot be read";
    if (missing) {
      if (err && err_len) snprintf(err, err_len, "khana host: %s", missing);
      mutex_unlock(&lock);
      return -1;
    }
    where.boot_dir = strdup(boot_dir);
    where.collects_dir = strdup(collects_dir);
    where.config_dir = strdup(config_dir);
    where.embed_rkt = strdup(embed_rkt);
    state = 1;
    clock_init();
    if (start_thread(64 * 1024 * 1024) != 0) {
      state = 3;
      snprintf(start_error, sizeof start_error, "khana host: could not start the Racket thread");
    }
  }
  while (state == 1) cond_wait(&changed, &lock);
  int r = state == 2 ? 0 : -1;
  if (r) {
    if (err && err_len) snprintf(err, err_len, "%s", start_error);
  } else if (!same_place(boot_dir, collects_dir, config_dir, embed_rkt)) {
    /* one Racket for the process, and it stays: a start that asks for another one is refused, not given this one */
    r = -1;
    if (err && err_len)
      snprintf(err, err_len, "khana host: Racket is already running in this process with other paths (boot %s, door %s); "
               "there is one Racket for the process, and it is not started again", where.boot_dir, where.embed_rkt);
  }
  mutex_unlock(&lock);
  return r;
}

int khr_call(const char *fn, const khr_arg *args, int nargs, uint8_t **out, size_t *out_len) {
  /* checked here, not only in run: with KHANA_SERVE_IN_RACKET=1 the Racket loop reads the arguments first */
  if (nargs < 0 || nargs > MAX_ARGS || (nargs > 0 && args == NULL)) return -2;
  call_t c = { .fn = fn, .args = args, .nargs = nargs, .code = -2 };
  mutex_lock(&lock);
  if (state != 2) { mutex_unlock(&lock); return -1; }
  cond_init(&c.c);
  if (last) last->next = &c; else __atomic_store_n(&first, &c, __ATOMIC_RELEASE);
  last = &c;
  if (racket_waiting) cond_signal(&has_call);
  mutex_unlock(&lock);
  caller_spin(&c.done);
  mutex_lock(&lock);
  while (!c.done) cond_wait(&c.c, &lock);
  mutex_unlock(&lock);
  cond_destroy(&c.c);
  if (c.code == 0) { *out = c.out; *out_len = c.out_len; }
  return c.code;
}

/* A caller of khr_call_reply waiting for its answer: the tag a reader place is given is its address. */
typedef struct {
  kh_mutex m;
  kh_cond c;
  int done;
  uint8_t *out;
  size_t len;
} waiter_t;

/* called by a reader place, on its own thread (never into Racket): the bytes live only during the call */
static void reply(int64_t tag, const uint8_t *bytes, size_t len) {
  waiter_t *w = (waiter_t *)(intptr_t)tag;
  /* no bytes: the reader could not give an answer (see embed-reader.rkt); the caller gets -3 */
  uint8_t *copy = bytes ? malloc(len ? len : 1) : NULL;
  if (copy && len) memcpy(copy, bytes, len);
  mutex_lock(&w->m);
  w->out = copy;
  w->len = copy ? len : 0;
  __atomic_store_n(&w->done, 1, __ATOMIC_RELEASE);
  cond_signal(&w->c);
  mutex_unlock(&w->m);
}

int khr_call_reply(const char *fn, const khr_arg *args, int nargs, uint8_t **out, size_t *out_len) {
  if (nargs < 0 || nargs + 2 > MAX_ARGS) return -2;
  waiter_t w;
  mutex_init(&w.m);
  cond_init(&w.c);
  w.done = 0; w.out = NULL; w.len = 0;
  khr_arg all[MAX_ARGS];
  for (int i = 0; i < nargs; i++) all[i] = args[i];
  all[nargs] = KHR_INT((intptr_t)&reply);
  all[nargs + 1] = KHR_INT((intptr_t)&w);
  uint8_t *ack = NULL;
  size_t ack_len = 0;
  int r = khr_call(fn, all, nargs + 2, &ack, &ack_len);
  if (r == 0) {
    if (ack_len >= 5 && memcmp(ack, "[:ok ", 5) == 0) {
      /* handed to a reader: it answers once (a reader answers what it was given before it stops) */
      free(ack);
      caller_spin(&w.done);
      mutex_lock(&w.m);
      while (!w.done) cond_wait(&w.c, &w.m);
      mutex_unlock(&w.m);
      if (!w.out) r = -3;
      else { *out = w.out; *out_len = w.len; }
    } else {
      *out = ack;                  /* refused before it was handed over: that is the answer */
      *out_len = ack_len;
    }
  }
  cond_destroy(&w.c);
  mutex_destroy(&w.m);
  return r;
}

void khr_free(uint8_t *p) { free(p); }
