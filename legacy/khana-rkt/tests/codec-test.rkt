#lang racket/base
;; The key encoding of khana/codec.rkt: values come back as they went in, and
;; the order of the bytes is the order of value-compare.
(require rackunit racket/set racket/list racket/math "../khana/codec.rkt" "../khana/edn.rkt")

(define (bytes-compare a b)
  (cond [(bytes<? a b) -1] [(bytes>? a b) 1] [else 0]))

(define samples
  (list nil #f #t
        0 1 -1 2 255 256 -255 -256 -257 65535 (expt 2 63) (- (expt 2 63)) (expt 10 40) (- (expt 10 40))
        0.5 -0.5 1.5 -1.5 0.1 -0.1 1e-300 -1e-300 1e300 -1e300 1.7976931348623157e308 -1.7976931348623157e308 4.9e-324 (expt 2 1100) (- (expt 2 1100)) 3.25 -3.25 1/2 -7/4 1/3 -1/3 2/3
        +inf.0 -inf.0 +nan.0 0.0 -0.0 1.0 -1.0 1802432309000 1802432309001
        #\a #\b #\nul #\U10FFFF
        "" "a" "ab" "a\u0000" "a\u0000b" "b" "日本語" "\u0000" "\u0000\u0000" "z"
        (kw "a") (kw "a/b") (kw "ap/id") (kw "m/room+ts") 'sym 'other
        (uuid 0) (uuid 1) (uuid (sub1 (expt 2 128))) (uuid "0190f5c4-7a3b-7c3d-8e4f-0123456789ab")
        (inst "2026-12-01T00:00:00Z") (inst "2026-12-01T00:00:01Z")
        (edn-vector) (edn-vector 1) (edn-vector 1 2) (edn-vector 1 "a") (edn-vector "a" 1) (edn-vector (edn-vector))
        (edn-vector (uuid 5) 1802432309000)
        '() '(1) '(1 2) '("x")
        (hash) (hash 1 2) (hash (kw "a") 1 (kw "b") "x")
        (set) (set 1) (set 1 2 "x")))

(test-case "every value comes back as it was"
  (for ([v samples])
    (define b (value->bytes v))
    (define back (bytes->value b))
    (cond
      [(and (flonum? v) (nan? v)) (check-true (and (flonum? back) (nan? back)))]
      [else (check-equal? back v (format "~s" v))])
    ;; and can be followed by more key
    (define-values (v2 i) (read-value (bytes-append b #"\377tail") 0))
    (check-equal? i (bytes-length b))))

(test-case "the order of the bytes is the order of value-compare"
  (for* ([a samples] [b samples])
    (define c (value-compare a b))
    (define bc (bytes-compare (value->bytes a) (value->bytes b)))
    (unless (zero? c)
      (check-equal? bc c (format "~s vs ~s" a b)))
    (when (zero? bc) (check-equal? c 0))))

(test-case "random numbers and strings keep their order"
  (define (rnd-num)
    (case (random 4)
      [(0) (- (random 2000000) 1000000)]
      [(1) (* (- (random) 0.5) (expt 10 (- (random 40) 20)))]
      [(2) (/ (- (random 2000) 1000) (add1 (random 64)))]
      [else (- (* (random 4294967087) (random 4294967087)) (expt 2 62))]))
  (define (rnd-str) (list->string (for/list ([_ (random 6)]) (integer->char (list-ref '(0 1 97 98 255 12354) (random 6))))))
  (for ([_ 3000])
    (define a (if (zero? (random 2)) (rnd-num) (rnd-str)))
    (define b (if (zero? (random 2)) (rnd-num) (rnd-str)))
    (define c (value-compare a b))
    (unless (zero? c)
      (check-equal? (bytes-compare (value->bytes a) (value->bytes b)) c (format "~s vs ~s" a b)))
    (check-equal? (bytes->value (value->bytes a)) a)))

(test-case "prefix-end is the first key after the prefix"
  (check-equal? (prefix-end #"ab") #"ac")
  (check-equal? (prefix-end #"a\377") #"b")
  (check-false (prefix-end #"\377\377"))
  (check-equal? (eid->bytes 258 'long) #"\0\0\0\0\0\0\1\2"))

(test-case "a range bound covers every value equal to it"
  (define p (value-range-prefix 1))
  (for ([v (list 1 1.0)])
    (define b (value->bytes v))
    (check-equal? (subbytes b 0 (bytes-length p)) p))
  (check-true (bytes<? (value->bytes 0.99) p))
  (check-true (bytes>? (value->bytes 1.01) (prefix-end p)))
  (check-equal? (value-range-prefix "a") (value->bytes "a")))
