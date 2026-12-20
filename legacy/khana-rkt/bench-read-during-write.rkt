#lang racket/base
;; Do reads wait for a write?  (docs/design/khana-rkt-main.md, "In the writer's process")
;;
;; A khana on disk; this thread writes big transactions one after another, and N readers ask a short question
;; (one person's age, by handle) as fast as they can, each through a view of its own (db-view), the whole time.
;; The readers are (a) green threads of this place, which take turns with the writer, or (b) Racket 9's parallel
;; threads (thread #:pool), which run on OS threads of their own.  The latencies of the reads are reported while
;; nothing is written, and while the writes go on; every answer is checked.
;;   racket bench-read-during-write.rkt [people] [readers] [seconds]      (Racket 9.0 or later)
(require racket/file racket/list racket/string racket/sequence racket/math "khana/main.rkt" "khana/store.rkt" "khana/embed-wire.rkt")

(define args (current-command-line-arguments))
(define (arg i dflt) (if (> (vector-length args) i) (string->number (vector-ref args i)) dflt))
(define people (arg 0 20000))
(define n-readers (arg 1 4))
(define seconds (arg 2 3))

(define schema (hash (string->keyword "person/handle") (hash (string->keyword "db/unique") (string->keyword "db.unique/identity"))))
(define (kwd s) (string->keyword s))
(define handle-a (kwd "person/handle"))
(define age-a (kwd "person/age"))
(define city-a (kwd "person/city"))

(define path (let ([p (make-temporary-file "bench-rdw-~a.redb")]) (delete-file p) (path->string p)))
(define (person i) (hash handle-a (format "p~a" i) age-a (modulo (* i 7) 100) city-a (format "c~a" (modulo i 20))))
(define d0
  (for/fold ([d (open-db path schema)]) ([chunk (in-slice 1000 (range people))])
    (tx-report-db-after (transact d (map person chunk)))))
(define current (box d0))

(define q "[:find ?a . :in $ ?h :where [?p :person/handle ?h] [?p :person/age ?a]]")
(define (expected i) (modulo (* i 7) 100))

(define (pct xs p) (if (null? xs) +nan.0 (list-ref xs (min (sub1 (length xs)) (exact-floor (* p (length xs)))))))
(define (report label lat)
  (define xs (sort lat <))
  (printf "  ~a ~a reads   p50 ~a  p99 ~a  max ~a µs\n" label (~w (length xs) 8)
          (~w (round (pct xs 0.5)) 6) (~w (round (pct xs 0.99)) 7) (~w (round (if (null? xs) 0 (last xs))) 8)))
(define (~w x w) (let ([s (number->string (if (exact? x) x (inexact->exact x)))]) (string-append (make-string (max 0 (- w (string-length s))) #\space) s)))

;; one round: readers for `seconds`, with or without the writer; the latencies of all reads, in µs
(define (round-of kind writing?)
  (define addr (db-store-address (unbox current)))
  (define stop? (box #f))
  (define pool (and (eq? kind 'parallel) (make-parallel-thread-pool n-readers)))
  (define (reader k)
    (lambda ()
      (define v (db-view addr path))
      (let loop ([v v] [i k] [acc '()])
        (cond
          [(unbox stop?) (close-db v) acc]
          [else
           (define v2 (db-view-newest v))
           (define j (modulo (* i 7919) people))
           (define t0 (current-inexact-monotonic-milliseconds))
           (define got (ask v2 q (format "[\"p~a\"]" j)))
           (define dt (* 1000 (- (current-inexact-monotonic-milliseconds) t0)))
           (unless (equal? got (string->bytes/utf-8 (format "[:ok ~a]" (expected j))))
             (error 'bench "p~a: ~s" j got))
           (loop v2 (add1 i) (cons dt acc))]))))
  (define results (make-vector n-readers '()))
  (define ts (for/list ([k n-readers])
               (define body (reader k))
               (define (run) (vector-set! results k (body)))
               (if pool (thread run #:pool pool) (thread run))))
  (define writes 0)
  (define t-end (+ (current-inexact-milliseconds) (* 1000 seconds)))
  (cond
    [writing?
     ;; one write: 2000 new people in one transaction
     (let loop ([next people])
       (when (< (current-inexact-milliseconds) t-end)
         (set-box! current (tx-report-db-after
                            (transact (unbox current)
                                      (for/list ([i (in-range next (+ next 2000))])
                                        (hash handle-a (format "w~a" i) age-a 1 city-a "w")))))
         (set! writes (add1 writes))
         (loop (+ next 2000))))]
    [else (sleep seconds)])
  (set-box! stop? #t)
  (for-each thread-wait ts)
  (when pool (parallel-thread-pool-close pool))
  (values (apply append (vector->list results)) writes))

(require ffi/unsafe/vm)
;; SETTLE=1: what is alive now (code, modules, the loaded khana) goes to Chez Scheme's static generation, as
;; khana/embed.rkt's settle-heap! does when its pool of readers grows
(when (getenv "SETTLE")
  (vm-eval '(let ([racket-handler (collect-request-handler)])
              (collect-request-handler
               (lambda ()
                 (collect-request-handler racket-handler)
                 (collect (collect-maximum-generation) 'static 'static)))
              (collect-rendezvous))))
;; TRIP=bytes: how much is allocated between collections (Chez Scheme's collect-trip-bytes)
(let ([t (getenv "TRIP")]) (when t (vm-eval `(collect-trip-bytes ,(string->number t)))))
(printf "~a people, ~a readers, ~a s each (Racket ~a)\n" people n-readers seconds (version))
(for ([kind '(green parallel)])
  (collect-garbage)
  (define g0 (current-gc-milliseconds))
  (define-values (idle _) (round-of kind #f))
  (define g1 (current-gc-milliseconds))
  (define-values (busy w) (round-of kind #t))
  (define g2 (current-gc-milliseconds))
  (printf "~a threads:\n" kind)
  (report "no writes:  " idle)
  (printf "                GC ~a ms\n" (- g1 g0))
  (report (format "~a writes: " (~w w 3)) busy)
  (printf "                GC ~a ms\n" (- g2 g1)))
(close-db (unbox current))
(delete-file path)
