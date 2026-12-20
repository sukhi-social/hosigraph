#lang racket/base
;; Values as bytes whose order is the order of `value-compare`, for keys in redb.
;;
;; Comparing two encodings byte by byte gives the same answer as value-compare
;; on the values (up to ties value-compare calls equal: 1 and 1.0 are kept
;; apart, next to each other).  Every encoding is prefix-free: no encoding is
;; the start of another, so a value can be followed by more key (an entity id)
;; and still be read back, and "every key that starts with this value" is a range.
;;
;;   tag (the rank of value-compare), then:
;;   nil 0          nothing
;;   boolean 1      00 / 01
;;   number 2       the number (below), then its kind
;;   char 3         the code point, 3 bytes
;;   string 4       UTF-8 with 00 written 00 FF, ended by 00 01
;;   keyword 5      its text, as a string
;;   symbol 6       its text, as a string
;;   uuid 7         16 bytes, big-endian
;;   inst 8         its text, as a string
;;   vector 9, list 10, map 11 (its [k v] in order), set 12 (in order):
;;                  each element after 01, ended by 00
;;   other 13       its EDN text, as a string
;;
;; A number is read as the exact number it is (a float is a fraction with a
;; power of two below): its whole part as a signed integer (a length byte, or
;; for more than 124 bytes a marker and a u16 length, then big-endian bytes), its fraction 7 bits a byte (each byte 80 | bits), ended
;; by 00.  -inf is 00, +inf FE, NaN FF.  Then a kind byte: 0 exact, 1 float,
;; 2 the float -0.0, 3 a fraction too long for 160 bytes (its text follows).
;;
;; Entity ids are fixed width and carry no tag: 16 bytes for UUIDs, 8 for longs.
(require racket/set racket/math "edn.rkt")

(provide write-value read-value value->bytes bytes->value
         write-eid read-eid eid-width eid->bytes
         value-range-prefix prefix-end)

;; ---------------------------------------------------------------- writing

(define (write-u n width out)
  (write-bytes (integer->bytes-be n width) out))

(define (integer->bytes-be n width)
  (define b (make-bytes width 0))
  (let loop ([i (sub1 width)] [n n])
    (when (>= i 0)
      (bytes-set! b i (bitwise-and n 255))
      (loop (sub1 i) (arithmetic-shift n -8))))
  b)

(define (byte-length n) (if (zero? n) 0 (quotient (+ (integer-length n) 7) 8)))

(define (write-text s out)
  (define b (if (string? s) (string->bytes/utf-8 s) s))
  (define n (bytes-length b))
  (let loop ([start 0] [i 0])
    (cond
      [(= i n) (write-bytes b out start n)]
      [(zero? (bytes-ref b i))
       (write-bytes b out start i)
       (write-bytes #"\0\377" out)
       (loop (add1 i) (add1 i))]
      [else (loop start (add1 i))]))
  (write-bytes #"\0\1" out))

(define (write-integer n out)
  ;; headers: 80 zero; 81..FC a positive of 1..124 bytes; FD a longer positive
  ;; (a u16 length follows); 7E..03 a negative of 1..124 bytes; 02 a longer one
  (define m (abs n))
  (define len (byte-length m))
  (when (> len 60000) (raise-argument-error 'write-value "a smaller number" n))
  (cond
    [(zero? n) (write-byte #x80 out)]
    [(positive? n)
     (cond [(<= len 124) (write-byte (+ #x80 len) out)]
           [else (write-byte #xfd out) (write-u len 2 out)])
     (write-u n len out)]
    [else
     (cond [(<= len 124) (write-byte (- #x7f len) out)]
           [else (write-byte #x02 out) (write-u (- 65535 len) 2 out)])
     (write-u (- (expt 256 len) 1 m) len out)]))

(define MAX-FRACTION 160)

;; the fraction f (0 <= f < 1), 7 bits a byte; #t when it ended exactly
(define (write-fraction f out)
  (let loop ([f f] [k 0])
    (cond
      [(zero? f) (write-byte 0 out) #t]
      [(= k MAX-FRACTION) (write-byte 0 out) #f]
      [else
       (define g (* f 128))
       (define c (floor g))
       (write-byte (bitwise-ior #x80 c) out)
       (loop (- g c) (add1 k))])))

(define (write-number v out)
  (cond
    [(and (flonum? v) (nan? v)) (write-byte #xff out)]
    [(and (flonum? v) (infinite? v)) (write-byte (if (> v 0) #xfe #x00) out)]
    [else
     (define x (inexact->exact v))
     (define n (floor x))
     (write-integer n out)
     (define exact? (write-fraction (- x n) out))
     (cond
       [(not exact?)
        (write-byte 3 out)
        (write-text (number->string v) out)]
       [(and (flonum? v) (eqv? v -0.0)) (write-byte 2 out)]
       [(flonum? v) (write-byte 1 out)]
       [else (write-byte 0 out)])]))

(define (write-seq xs out)
  (for ([x xs]) (write-byte 1 out) (write-value x out))
  (write-byte 0 out))

(define (write-value v out)
  (cond
    [(nil? v) (write-byte 0 out)]
    [(boolean? v) (write-byte 1 out) (write-byte (if v 1 0) out)]
    [(real? v) (write-byte 2 out) (write-number v out)]
    [(char? v) (write-byte 3 out) (write-u (char->integer v) 3 out)]
    [(string? v) (write-byte 4 out) (write-text v out)]
    [(keyword? v) (write-byte 5 out) (write-text (keyword->string v) out)]
    [(symbol? v) (write-byte 6 out) (write-text (symbol->string v) out)]
    [(uuid? v) (write-byte 7 out) (write-u (uuid-n v) 16 out)]
    [(inst? v) (write-byte 8 out) (write-text (inst-str v) out)]
    [(vector? v) (write-byte 9 out) (write-seq (vector->list v) out)]
    [(list? v) (write-byte 10 out) (write-seq v out)]
    [(hash? v) (write-byte 11 out)
               (write-seq (sort-values (for/list ([(k x) v]) (list k x))) out)]
    [(set? v) (write-byte 12 out) (write-seq (sort-values (set->list v)) out)]
    [else (write-byte 13 out) (write-text (edn->string v) out)]))

(define (value->bytes v)
  (define out (open-output-bytes))
  (write-value v out)
  (get-output-bytes out))

;; ---------------------------------------------------------------- reading
;; (read-value b i) -> (values value next-index)

(define (read-u b i width)
  (let loop ([j i] [n 0])
    (if (= j (+ i width)) n (loop (add1 j) (+ (* n 256) (bytes-ref b j))))))

(define (read-text b i)
  ;; -> (values bytes next)
  (define out #f)
  (let loop ([start i] [j i])
    (define c (bytes-ref b j))
    (cond
      [(and (zero? c) (= (bytes-ref b (add1 j)) 1))
       (values (if out
                   (begin (write-bytes b out start j) (get-output-bytes out))
                   (subbytes b start j))
               (+ j 2))]
      [(zero? c)
       (unless out (set! out (open-output-bytes)))
       (write-bytes b out start (add1 j))
       (loop (+ j 2) (+ j 2))]
      [else (loop start (add1 j))])))

(define (read-string* b i)
  (define-values (t j) (read-text b i))
  (values (string->immutable-string (bytes->string/utf-8 t)) j))

(define (read-number b i)
  (define h (bytes-ref b i))
  (cond
    [(= h #xff) (values +nan.0 (add1 i))]
    [(= h #xfe) (values +inf.0 (add1 i))]
    [(= h #x00) (values -inf.0 (add1 i))]
    [else
     (define-values (n j)
       (cond
         [(= h #x80) (values 0 (add1 i))]
         [(= h #xfd) (define len (read-u b (add1 i) 2)) (values (read-u b (+ i 3) len) (+ i 3 len))]
         [(> h #x80) (define len (- h #x80)) (values (read-u b (add1 i) len) (+ i 1 len))]
         [(= h #x02) (define len (- 65535 (read-u b (add1 i) 2)))
                     (values (- (- (expt 256 len) 1 (read-u b (+ i 3) len))) (+ i 3 len))]
         [else (define len (- #x7f h))
               (values (- (- (expt 256 len) 1 (read-u b (add1 i) len))) (+ i 1 len))]))
     (define-values (f k)
       (let loop ([j j] [f 0] [scale 1/128])
         (define c (bytes-ref b j))
         (if (zero? c)
             (values f (add1 j))
             (loop (add1 j) (+ f (* scale (bitwise-and c #x7f))) (/ scale 128)))))
     (define x (+ n f))
     (case (bytes-ref b k)
       [(0) (values x (add1 k))]
       [(1) (values (exact->inexact x) (add1 k))]
       [(2) (values -0.0 (add1 k))]
       [else (define-values (t k2) (read-text b (add1 k)))
             (values (string->number (bytes->string/utf-8 t)) k2)])]))

(define (read-seq b i)
  (let loop ([i i] [acc '()])
    (if (zero? (bytes-ref b i))
        (values (reverse acc) (add1 i))
        (let-values ([(v j) (read-value b (add1 i))])
          (loop j (cons v acc))))))

(define (read-value b i)
  (define t (bytes-ref b i))
  (define i1 (add1 i))
  (case t
    [(0) (values nil i1)]
    [(1) (values (= 1 (bytes-ref b i1)) (add1 i1))]
    [(2) (read-number b i1)]
    [(3) (values (integer->char (read-u b i1 3)) (+ i1 3))]
    [(4) (read-string* b i1)]
    [(5) (let-values ([(s j) (read-string* b i1)]) (values (string->keyword s) j))]
    [(6) (let-values ([(s j) (read-string* b i1)]) (values (string->symbol s) j))]
    [(7) (values (uuid (read-u b i1 16)) (+ i1 16))]
    [(8) (let-values ([(s j) (read-string* b i1)]) (values (inst s) j))]
    [(9) (let-values ([(xs j) (read-seq b i1)]) (values (vector->immutable-vector (list->vector xs)) j))]
    [(10) (read-seq b i1)]
    [(11) (let-values ([(xs j) (read-seq b i1)])
            (values (for/fold ([h (hash)]) ([kv xs]) (hash-set h (car kv) (cadr kv))) j))]
    [(12) (let-values ([(xs j) (read-seq b i1)]) (values (list->set xs) j))]
    [(13) (let-values ([(s j) (read-string* b i1)]) (values (string->edn s) j))]
    [else (error 'read-value "not a value at byte ~a" i)]))

(define (bytes->value b) (let-values ([(v _) (read-value b 0)]) v))

;; ---------------------------------------------------------------- entity ids

(define (eid-width kind) (if (eq? kind 'uuidv7) 16 8))
(define (write-eid e kind out)
  (if (eq? kind 'uuidv7) (write-u (uuid-n e) 16 out) (write-u e 8 out)))
(define (read-eid b i kind)
  (if (eq? kind 'uuidv7) (uuid (read-u b i 16)) (read-u b i 8)))
(define (eid->bytes e kind)
  (if (eq? kind 'uuidv7) (integer->bytes-be (uuid-n e) 16) (integer->bytes-be e 8)))

;; ---------------------------------------------------------------- ranges

;; The first key after every key that starts with p (#f: there is none).
(define (prefix-end p)
  (let loop ([n (bytes-length p)])
    (cond
      [(zero? n) #f]
      [(= (bytes-ref p (sub1 n)) 255) (loop (sub1 n))]
      [else (define q (subbytes p 0 n))
            (bytes-set! q (sub1 n) (add1 (bytes-ref q (sub1 n))))
            q])))

;; The part of v's encoding that every value value-compare calls equal to v
;; starts with: a number without its kind (1 and 1.0), anything else whole.
;; Range bounds are made from it.
(define (value-range-prefix v)
  (define b (value->bytes v))
  (cond
    [(and (real? v) (not (and (flonum? v) (or (nan? v) (infinite? v)))))
     ;; tag, whole part, fraction up to its 00; the kind and anything after are dropped
     (define-values (_ k) (skip-number-body b 1))
     (subbytes b 0 k)]
    [else b]))

(define (skip-number-body b i)
  (define h (bytes-ref b i))
  (define j (cond [(= h #x80) (add1 i)]
                  [(= h #xfd) (+ i 3 (read-u b (add1 i) 2))]
                  [(> h #x80) (+ i 1 (- h #x80))]
                  [(= h #x02) (+ i 3 (- 65535 (read-u b (add1 i) 2)))]
                  [else (+ i 1 (- #x7f h))]))
  (let loop ([j j])
    (if (zero? (bytes-ref b j)) (values #f (add1 j)) (loop (add1 j)))))
