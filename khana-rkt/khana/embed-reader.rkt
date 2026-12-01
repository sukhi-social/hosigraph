#lang racket/base
;; A reader place of khana/embed.rkt: its own OS thread, reading the khana
;; file that the opener (the place the host calls) writes, through a view of
;; its store (db-view).  Every reader takes the next request from one shared
;; channel, so the queries run side by side, and beside the writes.
;;
;; Start: (vector store-address path head requests) on the place's channel;
;; head is a shared fxvector whose slot 0 is the opener's newest max-tx.
;; A request: (vector query args reply tag), answered with the bytes of
;; [:ok …] / [:error …]:
;;   reply a number    a C function void (int64_t tag, const uint8_t *bytes, size_t len),
;;                     called on this place's thread; the bytes live only during the call
;;   reply a channel   (cons tag bytes) is put on it
;; 'stop: close the view and end (requests before it are answered first).
(require racket/place racket/fixnum ffi/unsafe "main.rkt" "embed-wire.rkt")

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
  (define start (place-channel-get ch))
  (define addr (vector-ref start 0))
  (define path (vector-ref start 1))
  (define head (vector-ref start 2))
  (define requests (vector-ref start 3))
  (let loop ([v #f])
    (define m (place-channel-get requests))
    (cond
      [(eq? m 'stop) (when v (close-db v))]
      [else
       (define-values (v2 bytes)
         (with-handlers ([exn:fail? (lambda (e) (values v (failure (exn-message e))))])
           (define v2 (if v (db-view-newest v (fxvector-ref head 0)) (db-view addr path)))
           (values v2 (ask v2 (vector-ref m 0) (vector-ref m 1)))))
       ;; a host whose callback fails must not stop the reader
       (with-handlers ([exn:fail? void])
         (deliver (vector-ref m 2) (vector-ref m 3) bytes))
       (loop v2)])))
