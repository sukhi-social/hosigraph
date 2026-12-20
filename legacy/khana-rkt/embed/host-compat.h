/* For the programs that try khana_host (host-test.c, host-bench.c): threads, a clock in microseconds, and the
 * command line in UTF-8 (as khr_start takes its paths), on POSIX and on Windows (GCC, or Clang for MSVC's
 * runtime, as on arm64, where there are no POSIX threads). */
#ifndef HOST_COMPAT_H
#define HOST_COMPAT_H
#include <stdint.h>
#include <stdlib.h>

#ifdef _WIN32
#include <windows.h>
#include <process.h>
#include <shellapi.h>

typedef HANDLE hc_thread;
typedef struct { void *(*f)(void *); void *arg; } hc_start_t;
static unsigned __stdcall hc_trampoline(void *p) {
  hc_start_t s = *(hc_start_t *)p;
  free(p);
  s.f(s.arg);
  return 0;
}
static int hc_thread_start(hc_thread *t, void *(*f)(void *), void *arg) {
  hc_start_t *s = malloc(sizeof *s);
  if (!s) return -1;
  s->f = f; s->arg = arg;
  *t = (HANDLE)_beginthreadex(NULL, 0, hc_trampoline, s, 0, NULL);
  if (!*t) { free(s); return -1; }
  return 0;
}
static void hc_thread_join(hc_thread t) { WaitForSingleObject(t, INFINITE); CloseHandle(t); }
static LARGE_INTEGER hc_freq;   /* set by hc_init, before any thread starts */
static double hc_now_us(void) {
  LARGE_INTEGER t;
  QueryPerformanceCounter(&t);
  return (double)t.QuadPart * 1e6 / (double)hc_freq.QuadPart;
}
/* First thing in main: the clock, and the arguments in UTF-8 (Windows gives main its arguments in the ANSI code
 * page, so they are taken again from the wide command line) */
static void hc_init(int *argc, char ***argv) {
  QueryPerformanceFrequency(&hc_freq);
  int n = 0;
  wchar_t **w = CommandLineToArgvW(GetCommandLineW(), &n);
  if (!w) return;
  char **out = calloc((size_t)n + 1, sizeof *out);
  if (!out) { LocalFree(w); return; }
  for (int i = 0; i < n; i++) {
    int len = WideCharToMultiByte(CP_UTF8, 0, w[i], -1, NULL, 0, NULL, NULL);
    out[i] = malloc(len > 0 ? (size_t)len : 1);
    if (!out[i] || len <= 0 || !WideCharToMultiByte(CP_UTF8, 0, w[i], -1, out[i], len, NULL, NULL)) { LocalFree(w); return; }
  }
  LocalFree(w);
  *argc = n;
  *argv = out;
}
#else
#include <pthread.h>
#include <time.h>

typedef pthread_t hc_thread;
static int hc_thread_start(hc_thread *t, void *(*f)(void *), void *arg) { return pthread_create(t, NULL, f, arg) == 0 ? 0 : -1; }
static void hc_thread_join(hc_thread t) { pthread_join(t, NULL); }
static double hc_now_us(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e6 + t.tv_nsec / 1e3; }
static void hc_init(int *argc, char ***argv) { (void)argc; (void)argv; }   /* the arguments are bytes, as given */
#endif

#endif
