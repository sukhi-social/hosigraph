#lang racket/base
;; Entity ids: UUIDv7 (RFC 9562), or plain integers.
;;
;; A UUIDv7 starts with the Unix time in milliseconds (48 bits), so ids sort by
;; the time they were made, and two nodes can make ids without asking each
;; other.  Within one millisecond the 12 bits after the version are a counter,
;; so the ids one generator makes always go up.
(require racket/random "edn.rkt")

(provide make-uuidv7-generator current-uuidv7 uuidv7 uuidv7? uuid-ms uuidv7-floor uuidv7-ceiling
         eid? eid<?)

;; n random bits.  The ids are unique by their time and counter; the random
;; bits keep two nodes apart, so a fast generator seeded once from the OS is
;; enough (a system call for each id cost more than the rest of a write).
(define prng
  (let ([g (make-pseudo-random-generator)])
    (parameterize ([current-pseudo-random-generator g])
      (random-seed (for/fold ([x 0]) ([b (crypto-random-bytes 4)]) (bitwise-and (+ (* x 256) b) #x7fffffff))))
    (vector->pseudo-random-generator
     (let ([v (pseudo-random-generator->vector g)])
       ;; spread the OS's entropy over the whole state, not just the seed
       (for/vector ([x v] [i (in-naturals)])
         (define r (for/fold ([y 0]) ([b (crypto-random-bytes 4)]) (+ (* y 256) b)))
         (add1 (modulo (+ x r) (if (< i 3) 4294967086 4294944442))))))))
(define (rand-bits n)
  (let loop ([n n] [acc 0])
    (if (<= n 0)
        acc
        (let ([k (min n 24)])
          (loop (- n k) (bitwise-ior (arithmetic-shift acc k) (random (arithmetic-shift 1 k) prng)))))))

(define (assemble ms counter rand-b)
  (uuid (bitwise-ior (arithmetic-shift ms 80)
                     (arithmetic-shift #x7 76)
                     (arithmetic-shift counter 64)
                     (arithmetic-shift #b10 62)
                     (bitwise-and rand-b (sub1 (expt 2 62))))))

;; #:clock gives milliseconds; #:random gives n random bits.  Both can be set
;; for tests, so the ids come out the same each time.
(define (make-uuidv7-generator #:clock [clock (lambda () (inexact->exact (floor (current-inexact-milliseconds))))]
                               #:random [random rand-bits])
  (define last-ms -1)
  (define counter 0)
  (define lock (make-semaphore 1))
  (lambda ()
    (call-with-semaphore
     lock
     (lambda ()
       (define now (clock))
       (cond
         [(> now last-ms)
          (set! last-ms now)
          ;; start low in the counter, so many ids fit in one millisecond
          (set! counter (random 11))]
         [else
          (set! counter (add1 counter))
          (when (> counter #xfff)          ; the counter ran out: borrow the next millisecond
            (set! last-ms (add1 last-ms))
            (set! counter 0))])
       (assemble last-ms (bitwise-and counter #xfff) (random 62))))))

(define current-uuidv7 (make-parameter (make-uuidv7-generator)))
(define (uuidv7) ((current-uuidv7)))

(define (uuidv7? u) (and (uuid? u) (= 7 (bitwise-and (arithmetic-shift (uuid-n u) -76) #xf))))
;; The milliseconds a UUIDv7 was made at.
(define (uuid-ms u) (arithmetic-shift (uuid-n u) -80))
;; The smallest and the largest UUIDv7 of a millisecond: bounds for "made at or after".
(define (uuidv7-floor ms) (uuid (arithmetic-shift ms 80)))
(define (uuidv7-ceiling ms) (uuid (sub1 (arithmetic-shift (add1 ms) 80))))

(define (eid? x) (or (and (exact-integer? x) (>= x 0)) (uuid? x)))
(define (eid<? a b)
  (if (and (exact-integer? a) (exact-integer? b)) (< a b) (< (value-compare a b) 0)))
