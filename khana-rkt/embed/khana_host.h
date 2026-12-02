/* khana_host: Racket CS, booted on a thread of its own, with khana/embed.rkt
 * loaded, called from any thread.
 *
 * Racket is called only from the OS thread that booted it, and that thread,
 * while it is active and not running Racket, stops every other place at its
 * next collection.  So this keeps one thread for Racket: it boots it, and then
 * waits for calls deactivated (Sdeactivate_thread), and runs each one
 * activated.  A caller on any thread hands it a call and waits for the answer.
 * Calls run one at a time, in the order they come: they are queued, and the
 * Racket thread runs the queued ones one after another.  Between calls it, and
 * one waiting caller, spin some 50 microseconds before they sleep (waking a
 * sleeping thread costs more than a light call).
 *
 *   khr_start(boot_dir, collects_dir, config_dir, "/…/khana/embed.rkt", err, sizeof err)
 *   khr_arg args[] = { KHR_INT(h), KHR_BYTES(req, len) };
 *   khr_call("khana-op", args, 2, &out, &n);   ->  out: n bytes of [:ok …] / [:error …]
 *   khr_free(out);
 *
 * A read that a reader place answers (khana-op-async, khana-query-async: their
 * last two arguments, the reply and its tag, are added here) takes the Racket
 * thread only to be handed over; the caller then waits for the answer on its
 * own thread, while other calls go on:
 *
 *   khr_arg args[] = { KHR_INT(h), KHR_BYTES(read, len) };
 *   khr_call_reply("khana-op-async", args, 2, &out, &n);   ->  out: [:ok …] / [:error …]
 *
 * Every door function of khana/embed.rkt answers one bytevector; khr_call
 * gives a copy of it (malloc'd: khr_free it).  Racket is never stopped: the
 * process keeps it until it ends. */
#ifndef KHANA_HOST_H
#define KHANA_HOST_H
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

enum { KHR_ARG_INT = 0, KHR_ARG_BYTES = 1 };

typedef struct {
  int kind;            /* KHR_ARG_INT or KHR_ARG_BYTES */
  int64_t i;           /* the integer */
  const uint8_t *p;    /* the bytes (len of them; copied before khr_call returns) */
  size_t len;
} khr_arg;

#define KHR_INT(x) ((khr_arg){ KHR_ARG_INT, (int64_t)(x), 0, 0 })
#define KHR_BYTES(b, n) ((khr_arg){ KHR_ARG_BYTES, 0, (const uint8_t *)(b), (size_t)(n) })

/* Boot Racket on a new thread and load the door.  0: ready (also when it was
 * started before with the same paths); otherwise the reason is in err.  There
 * is one Racket for the process and it is never stopped: a start with other
 * paths is refused (-1), as is a start after one that failed.  boot_dir holds
 * petite.boot, scheme.boot and racket.boot.  The paths are UTF-8 (as Racket
 * reads them, on Windows too). */
int khr_start(const char *boot_dir, const char *collects_dir, const char *config_dir,
              const char *embed_rkt, char *err, size_t err_len);

/* Call a function of khana/embed.rkt by name (at most 8 arguments) and wait
 * for its answer.  0: *out holds *out_len bytes (khr_free them); -1: not
 * started; -2: no such function, or bad arguments. */
int khr_call(const char *fn, const khr_arg *args, int nargs, uint8_t **out, size_t *out_len);

/* Call a door function that answers through a reader place: fn(args..., reply, tag), where reply is a C
 * function of this host and tag says which caller waits.  Racket is called only to hand the request
 * over; the answer is waited for on the calling thread.  Return codes as for khr_call (at most 6
 * arguments), and -3: the answer was lost (no memory to copy it).  An [:error …] from fn itself (no
 * readers, a write) is the answer. */
int khr_call_reply(const char *fn, const khr_arg *args, int nargs, uint8_t **out, size_t *out_len);

void khr_free(uint8_t *p);

#ifdef __cplusplus
}
#endif
#endif
