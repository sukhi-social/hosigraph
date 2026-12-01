#lang racket/base
;; A reader place of khana/embed.rkt: its own OS thread, in the pool every
;; khana on disk shares, reading the khana files that the opener (the place
;; the host calls) writes, each through a view of its store (db-view).  Every
;; reader takes the next request from one shared channel, so the reads run
;; side by side, and beside the writes.
;;
;; Start: the shared request channel, on the place's own channel; the reader
;; answers 'ready on it.
;; A request: (vector where job reply tag), where = (vector handle
;; store-address path head) of the khana (head: a shared fxvector, slot 0 its
;; newest max-tx, slot 1 set to 1 when it is closed); job (vector 'q query
;; args) for a query or (vector 'op request) for a read of khana-op
;; (khana/hosi.rkt); answered with the bytes of [:ok …] / [:error …]:
;;   reply a number    a C function void (int64_t tag, const uint8_t *bytes, size_t len),
;;                     called on this place's thread; the bytes live only during the call
;;   reply a channel   (cons tag bytes) is put on it
;; Closing a khana: (vector 'flush handle acks) on the shared channel, one for
;; each reader, behind every request sent before it.  A reader that takes one
;; has answered all it took before; it puts the handle on acks and waits on
;; its own channel (so that each reader takes exactly one flush) for
;; (vector 'drop handle acks): let the view of that khana go, and put the
;; handle on acks.
(require racket/place racket/fixnum ffi/unsafe "main.rkt" "embed-wire.rkt" "hosi.rkt")

(provide main)

(define c-reply-type (_fun #:blocking? #t _int64 _pointer _size -> _void))

(define (deliver reply tag bytes)
  (cond
    [(exact-integer? reply)
     ;; a copy outside the collector, so that the call may let other places
     ;; collect (#:blocking?) while the host has it
     (define n (bytes-length bytes))
     (define p (malloc (max 1 n) 'raw))
     (memcpy p bytes n)
     (dynamic-wind void
                   (lambda () ((cast reply _intptr c-reply-type) tag p n))
                   (lambda () (free p)))]
    [else (place-channel-put reply (cons tag bytes))]))

(define (main ch)
  (define requests (place-channel-get ch))
  (place-channel-put ch 'ready)                 ; loaded: the opener waits for it
  (define (drop views m)
    (define h (vector-ref m 1))
    (define v (hash-ref views h #f))
    (when v (with-handlers ([exn:fail? void]) (close-db v)))
    (place-channel-put (vector-ref m 2) h)
    (hash-remove views h))
  (let loop ([views (hasheqv)])          ; handle -> its view
    (define m (sync ch requests))
    (cond
      [(eq? (vector-ref m 0) 'drop) (loop (drop views m))]
      [(eq? (vector-ref m 0) 'flush)
       (place-channel-put (vector-ref m 2) (vector-ref m 1))
       (loop (drop views (place-channel-get ch)))]
      [else
       (define where (vector-ref m 0))
       (define h (vector-ref where 0))
       (define head (vector-ref where 3))
       ;; the view first (a failed read below keeps the view it was read from)
       (define v2
         (cond
           ;; closed (or closing): its store may be gone, and no view of it is taken
           [(fx= (fxvector-ref head 1) 1) (exn:fail (format "khana ~a is closed" h) (current-continuation-marks))]
           [else
            (with-handlers ([exn:fail? values])
              (define v (hash-ref views h #f))
              (if v (db-view-newest v (fxvector-ref head 0))
                  (db-view (vector-ref where 1) (vector-ref where 2))))]))
       (define views2 (if (exn? v2) views (hash-set views h v2)))
       (define bytes
         (if (exn? v2)
             (failure (exn-message v2))
             (with-handlers ([exn:fail? (lambda (e) (failure (exn-message e)))])
               (define job (vector-ref m 1))
               (case (vector-ref job 0)
                 [(q) (ask v2 (vector-ref job 1) (vector-ref job 2))]
                 [(op) (answer (hosi-out (hosi-read v2 (hosi-in (string->edn (vector-ref job 1))))))]))))
       ;; a host whose callback fails must not stop the reader
       (with-handlers ([exn:fail? void])
         (deliver (vector-ref m 2) (vector-ref m 3) bytes))
       (loop views2)])))
