#lang racket/base
;; A reader place of khana/embed.rkt: its own OS thread, in the pool every
;; khana on disk shares, reading the khana files that the opener (the place
;; the host calls) writes, each through a view of its store (db-view).  Every
;; reader takes the next request from one shared channel, so the reads run
;; side by side, and beside the writes.
;;
;; Start: the reader puts 'ready on the place's own channel, once loaded,
;; and is then given the shared request channel on it.
;; A request: (vector where job reply tag), where = (vector handle
;; store-address path head) of the khana (head: a shared fxvector, slot 0 its
;; newest max-tx, slot 1 set to 1 when it is closed); job (vector 'q query
;; args) for a query or (vector 'op request) for a read of khana-op
;; (khana/hosi.rkt); answered with the bytes of [:ok …] / [:error …]:
;;   reply a number    a C function void (int64_t tag, const uint8_t *bytes, size_t len),
;;                     called on this place's thread; the bytes live only during the call
;;   reply a channel   (cons tag bytes) is put on it
;; A view holds a read transaction of its store, which keeps the pages it
;; sees from being reused (the file grows instead).  So a view the khana has
;; moved past (a write committed after it) is closed after each request and,
;; while the reader waits, every 10 ms; after a second with no request, every
;; view is closed.  A view is kept while it is the newest one because opening
;; one costs about as much as a short query.
;; Closing a khana: (vector 'flush handle acks) on the shared channel, one for
;; each reader, behind every request sent before it.  A reader that takes one
;; has answered all it took before; it puts the handle on acks and waits on
;; its own channel (so that each reader takes exactly one flush) for
;; (vector 'drop handle acks): let the view of that khana go, and put the
;; handle on acks.
(require racket/place racket/fixnum ffi/unsafe "main.rkt" "embed-wire.rkt" "hosi.rkt")

(provide main)

(define tick 0.01)                    ; s
(define idle-ticks 100)               ; a second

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

;; The caller waits for exactly one answer: when the answer cannot be given
;; (no memory for its copy), a short failure is, and failing that the C
;; function is called with no bytes at all (NULL), which khana_host.c takes
;; as an answer lost.
(define (deliver/always reply tag bytes)
  (with-handlers ([exn:fail?
                   (lambda (e)
                     (with-handlers ([exn:fail?
                                      (lambda (_)
                                        (when (exact-integer? reply)
                                          (with-handlers ([exn:fail? void])
                                            ((cast reply _intptr c-reply-type) tag #f 0))))])
                       (deliver reply tag (failure (format "the reader could not give its answer: ~a" (exn-message e))))))])
    (deliver reply tag bytes)))

(define (main ch)
  (place-channel-put ch 'ready)                 ; loaded: the opener waits for it
  (define requests (place-channel-get ch))
  ;; views: handle -> (cons view head)
  (define (drop views m)
    (define h (vector-ref m 1))
    (define vh (hash-ref views h #f))
    (when vh (with-handlers ([exn:fail? void]) (close-db (car vh))))
    (place-channel-put (vector-ref m 2) h)
    (hash-remove views h))
  ;; the views their khana has moved past, closed
  (define (drop-stale views)
    (for/fold ([views views]) ([(h vh) (in-hash views)])
      (define head (cdr vh))
      (cond
        [(or (fx= (fxvector-ref head 1) 1) (not (fx= (fxvector-ref head 0) (db-max-tx (car vh)))))
         (with-handlers ([exn:fail? void]) (close-db (car vh)))
         (hash-remove views h)]
        [else views])))
  (define (drop-all views)
    (for ([vh (in-hash-values views)]) (with-handlers ([exn:fail? void]) (close-db (car vh))))
    (hasheqv))
  (let loop ([views (hasheqv)] [idle 0])          ; idle: ticks with no request
    (define m (if (zero? (hash-count views)) (sync ch requests) (sync/timeout tick ch requests)))
    (cond
      [(not m) (if (>= (add1 idle) idle-ticks)
                   (loop (drop-all views) 0)
                   (loop (drop-stale views) (add1 idle)))]
      [(eq? (vector-ref m 0) 'drop) (loop (drop views m) idle)]
      [(eq? (vector-ref m 0) 'flush)
       (place-channel-put (vector-ref m 2) (vector-ref m 1))
       (loop (drop views (place-channel-get ch)) idle)]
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
              (define vh (hash-ref views h #f))
              (if vh (db-view-newest (car vh) (fxvector-ref head 0))
                  (db-view (vector-ref where 1) (vector-ref where 2))))]))
       (define views2 (if (exn? v2) views (hash-set views h (cons v2 head))))
       (define bytes
         (if (exn? v2)
             (failure (exn-message v2))
             (with-handlers ([exn:fail? (lambda (e) (failure (exn-message e)))])
               (define job (vector-ref m 1))
               (case (vector-ref job 0)
                 [(q) (ask v2 (vector-ref job 1) (vector-ref job 2))]
                 [(op) (answer (hosi-out (hosi-read v2 (hosi-in (string->edn (vector-ref job 1))))))]))))
       (deliver/always (vector-ref m 2) (vector-ref m 3) bytes)
       (loop (drop-stale views2) 0)])))
