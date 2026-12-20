#lang racket/base
;; EDN: the values a query, a schema and a transaction are written in.
;;
;;   EDN            Racket
;;   nil            nil (a value of its own, see `nil?`)
;;   true / false   #t / #f
;;   42, 1.5, 7N    numbers
;;   "s"            immutable strings
;;   \a             chars
;;   :ns/name       keywords (#:ns/name)
;;   ?x, foo/bar    symbols
;;   (a b)          lists
;;   [a b]          immutable vectors
;;   {k v}          immutable equal?-hashes
;;   #{a b}         immutable sets (racket/set)
;;   #uuid "…"      (uuid "…"): a UUID, kept as its 128-bit number
;;   #inst "…"      (inst "…")
;;   #"re"          pregexp
;;   #tag x         (tagged 'tag x)
(require racket/set racket/string racket/list racket/math)

(provide nil nil? truthy?
         uuid uuid? uuid-n uuid-str
         (struct-out inst) (struct-out tagged)
         kw kw-name kw-ns
         read-edn read-edn-all string->edn string->edn-all
         edn->string write-edn
         value-compare value<? sort-values
         edn-vector edn-vector?)

;; ---------------------------------------------------------------- values

(struct nil-value ()
  #:property prop:custom-write (lambda (v port mode) (write-string "nil" port)))
(define nil (nil-value))
(define (nil? v) (eq? v nil))
;; Clojure's truth: only nil and false are false.
(define (truthy? v) (not (or (eq? v #f) (eq? v nil))))

;; A UUID is its 128-bit number: equal? and hashing are those of an integer, and
;; the order of the numbers is the order of the text (for UUIDv7, of time).
(struct uuid (n h)                      ; h: a fixnum hash of n, made once
  #:name uuid-type
  #:constructor-name make-uuid*
  #:property prop:custom-write
  (lambda (u port mode) (write-string "#uuid " port) (write (uuid-str u) port))
  ;; equal? and hashing run for every index lookup of an entity: they look at
  ;; the stored hash and the number, and never make a bignum
  #:property prop:equal+hash
  (list (lambda (a b rec) (and (eqv? (uuid-h a) (uuid-h b)) (= (uuid-n a) (uuid-n b))))
        (lambda (u rec) (uuid-h u))
        (lambda (u rec) (uuid-h u))))

(define (make-uuid n)
  ;; fold the 128 bits into a fixnum: the low bits are random (UUIDv7) or spread
  (make-uuid* n (bitwise-xor (bitwise-and n #xfffffffffffffff)
                             (bitwise-and (arithmetic-shift n -60) #xfffffffffffffff)
                             (arithmetic-shift n -120))))

;; (uuid "0190…") or (uuid 128-bit-integer)
(define (uuid x)
  (cond
    [(and (exact-nonnegative-integer? x) (< x (expt 2 128))) (make-uuid x)]
    [(and (string? x) (regexp-match? #px"^[0-9a-fA-F]{8}-?[0-9a-fA-F]{4}-?[0-9a-fA-F]{4}-?[0-9a-fA-F]{4}-?[0-9a-fA-F]{12}$" x))
     (make-uuid (string->number (regexp-replace* #rx"-" x "") 16))]
    [else (raise-argument-error 'uuid "a UUID text or a 128-bit integer" x)]))

(define (uuid-str u)
  (define h (number->string (uuid-n u) 16))
  (define s (string-append (make-string (- 32 (string-length h)) #\0) h))
  (string-append (substring s 0 8) "-" (substring s 8 12) "-" (substring s 12 16) "-"
                 (substring s 16 20) "-" (substring s 20 32)))
(struct inst (str) #:transparent)
(struct tagged (tag value) #:transparent)

(define (kw s) (string->keyword s))
(define (kw-name k)
  (define s (keyword->string k))
  (define i (let loop ([i (sub1 (string-length s))])
              (cond [(< i 0) #f] [(char=? (string-ref s i) #\/) i] [else (loop (sub1 i))])))
  (if (and i (> i 0)) (substring s (add1 i)) s))
(define (kw-ns k)
  (define s (keyword->string k))
  (define m (regexp-match #rx"^(.+)/[^/]+$" s))
  (and m (cadr m)))

(define (edn-vector . xs) (vector->immutable-vector (list->vector xs)))
(define (edn-vector? v) (vector? v))

;; ---------------------------------------------------------------- reader

(define (edn-error port fmt . args)
  (raise (exn:fail:read (string-append "EDN: " (apply format fmt args))
                        (current-continuation-marks) '())))

(define (delimiter? c)
  (or (eof-object? c) (char-whitespace? c)
      (memv c '(#\, #\( #\) #\[ #\] #\{ #\} #\" #\;))))

(define (skip-ws port)
  (let loop ()
    (define c (peek-char port))
    (cond [(eof-object? c) (void)]
          [(or (char-whitespace? c) (char=? c #\,)) (read-char port) (loop)]
          [(char=? c #\;) (read-line port) (loop)]
          [(and (char=? c #\#) (equal? (peek-string 2 0 port) "#_"))
           (read-string 2 port) (read-form port) (loop)]
          [else (void)])))

(define (read-token port)
  (let loop ([acc '()])
    (define c (peek-char port))
    (if (delimiter? c)
        (list->string (reverse acc))
        (begin (read-char port) (loop (cons c acc))))))

(define (read-seq port close)
  (let loop ([acc '()])
    (skip-ws port)
    (define c (peek-char port))
    (cond [(eof-object? c) (edn-error port "missing ~a" close)]
          [(char=? c close) (read-char port) (reverse acc)]
          [else (loop (cons (read-form port) acc))])))

(define (read-string-lit port)
  (define out (open-output-string))
  (let loop ()
    (define c (read-char port))
    (cond [(eof-object? c) (edn-error port "unterminated string")]
          [(char=? c #\") (get-output-string out)]
          [(char=? c #\\)
           (define e (read-char port))
           (case e
             [(#\n) (write-char #\newline out)]
             [(#\t) (write-char #\tab out)]
             [(#\r) (write-char #\return out)]
             [(#\b) (write-char #\backspace out)]
             [(#\f) (write-char #\page out)]
             [(#\") (write-char #\" out)]
             [(#\\) (write-char #\\ out)]
             [(#\u) (write-char (integer->char (string->number (read-string 4 port) 16)) out)]
             [else (edn-error port "bad escape \\~a" e)])
           (loop)]
          [else (write-char c out) (loop)])))

(define (read-char-lit port)
  (define first (read-char port))
  (define rest (read-token port))
  (define s (string-append (string first) rest))
  (cond [(= (string-length s) 1) (string-ref s 0)]
        [(string=? s "newline") #\newline]
        [(string=? s "space") #\space]
        [(string=? s "tab") #\tab]
        [(string=? s "return") #\return]
        [(string=? s "backspace") #\backspace]
        [(string=? s "formfeed") #\page]
        [(regexp-match? #rx"^u[0-9a-fA-F]{4}$" s)
         (integer->char (string->number (substring s 1) 16))]
        [else (edn-error port "bad char \\~a" s)]))

(define (parse-number tok)
  (cond
    [(regexp-match #rx"^([-+]?[0-9]+)N?$" tok)
     => (lambda (m) (string->number (string-trim (cadr m) "+" #:right? #f)))]
    [(regexp-match #rx"^([-+]?[0-9]+)/([0-9]+)$" tok)
     => (lambda (m) (/ (string->number (string-trim (cadr m) "+" #:right? #f))
                       (string->number (caddr m))))]
    [(regexp-match #rx"^([-+]?[0-9]+(\\.[0-9]*)?([eE][-+]?[0-9]+)?)M$" tok)
     => (lambda (m) (string->number (string-trim (cadr m) "+" #:right? #f) 10 'number-or-false 'decimal-as-exact))]
    [(regexp-match #rx"^[-+]?[0-9]+(\\.[0-9]*)?([eE][-+]?[0-9]+)?$" tok)
     (exact->inexact (string->number (string-trim tok "+" #:right? #f)))]
    [(member tok '("##Inf")) +inf.0]
    [(member tok '("##-Inf")) -inf.0]
    [(member tok '("##NaN")) +nan.0]
    [else #f]))

(define (classify tok port)
  (cond
    [(string=? tok "nil") nil]
    [(string=? tok "true") #t]
    [(string=? tok "false") #f]
    [(and (> (string-length tok) 0)
          (or (char-numeric? (string-ref tok 0))
              (and (> (string-length tok) 1)
                   (memv (string-ref tok 0) '(#\- #\+))
                   (char-numeric? (string-ref tok 1)))))
     (or (parse-number tok) (edn-error port "bad number ~a" tok))]
    [(and (> (string-length tok) 1) (char=? (string-ref tok 0) #\:))
     (string->keyword (substring tok 1))]
    [(string=? tok "") (edn-error port "unexpected ~a" (peek-char port))]
    [else (string->symbol tok)]))

(define (read-form port)
  (skip-ws port)
  (define c (peek-char port))
  (cond
    [(eof-object? c) c]
    [(char=? c #\() (read-char port) (read-seq port #\))]
    [(char=? c #\[) (read-char port) (vector->immutable-vector (list->vector (read-seq port #\])))]
    [(char=? c #\{) (read-char port)
     (define xs (read-seq port #\}))
     (unless (even? (length xs)) (edn-error port "map with an odd number of forms"))
     (let loop ([xs xs] [h (hash)])
       (if (null? xs) h (loop (cddr xs) (hash-set h (car xs) (cadr xs)))))]
    [(char=? c #\") (read-char port) (string->immutable-string (read-string-lit port))]
    [(char=? c #\\) (read-char port) (read-char-lit port)]
    [(memv c '(#\) #\] #\})) (edn-error port "unexpected ~a" c)]
    [(char=? c #\#)
     (read-char port)
     (define d (peek-char port))
     (cond
       [(eqv? d #\{) (read-char port) (list->set (read-seq port #\}))]
       [(eqv? d #\") (read-char port) (pregexp (read-string-lit port))]
       [(eqv? d #\#) (read-char port) (classify (string-append "##" (read-token port)) port)]
       [(eqv? d #\:)
        (read-char port)
        (define ns (read-token port))
        (define m (read-form port))
        (unless (hash? m) (edn-error port "#:~a should be followed by a map" ns))
        (for/hash ([(k v) m])
          (values (cond [(and (keyword? k) (regexp-match #rx"^_/(.*)$" (keyword->string k)))
                         => (lambda (x) (string->keyword (cadr x)))]
                        [(and (keyword? k) (not (kw-ns k)))
                         (string->keyword (string-append ns "/" (keyword->string k)))]
                        [else k])
                  v))]
       [else
        (define tag (read-token port))
        (define v (read-form port))
        (case tag
          [("uuid") (with-handlers ([exn:fail:contract? (lambda (_) (edn-error port "bad #uuid ~s" v))])
                      (uuid v))]
          [("inst") (inst v)]
          [else (tagged (string->symbol tag) v)])])]
    [else (classify (read-token port) port)]))

(define (read-edn [port (current-input-port)]) (read-form port))
(define (read-edn-all [port (current-input-port)])
  (let loop ([acc '()])
    (define v (read-form port))
    (if (eof-object? v) (reverse acc) (loop (cons v acc)))))
;; The forms a write request is made of (vectors, maps, strings, keywords, symbols, whole numbers,
;; nil, true, false, #uuid and other tags of a string), read straight off the string: several times
;; faster than through a port. Anything else, and anything wrong, gives `unread`, and the text is
;; then read by the reader above, which says what is wrong with it.
(define unread (string->uninterned-symbol "unread"))

(define (fast-read s)
  (define len (string-length s))
  (define pos 0)
  (let/ec escape
    (define (give-up) (escape unread))
    (define (skip!)
      (when (< pos len)
        (define c (string-ref s pos))
        (when (or (eqv? c #\space) (eqv? c #\,) (char-whitespace? c))
          (set! pos (add1 pos))
          (skip!))))
    (define (token!)
      (define start pos)
      (let loop ()
        (when (and (< pos len) (not (delimiter? (string-ref s pos))))
          (set! pos (add1 pos))
          (loop)))
      (substring s start pos))
    (define (string!)                   ; after the opening quote
      (define start pos)
      (let plain ()
        (when (= pos len) (give-up))
        (case (string-ref s pos)
          [(#\")
           (set! pos (add1 pos))
           (string->immutable-string (substring s start (sub1 pos)))]
          [(#\\) (escaped! start)]
          [else (set! pos (add1 pos)) (plain)])))
    (define (escaped! start)
      (define out (open-output-string))
      (write-string s out start pos)
      (let loop ()
        (when (= pos len) (give-up))
        (define c (string-ref s pos))
        (set! pos (add1 pos))
        (case c
          [(#\") (string->immutable-string (get-output-string out))]
          [(#\\)
           (when (= pos len) (give-up))
           (define e (string-ref s pos))
           (set! pos (add1 pos))
           (write-char (case e
                         [(#\n) #\newline] [(#\t) #\tab] [(#\r) #\return]
                         [(#\") #\"] [(#\\) #\\]
                         [else (give-up)])
                       out)
           (loop)]
          [else (write-char c out) (loop)])))
    (define (items! close)
      (let loop ([acc '()])
        (skip!)
        (cond [(= pos len) (give-up)]
              [(eqv? (string-ref s pos) close) (set! pos (add1 pos)) (reverse acc)]
              [else (loop (cons (form!) acc))])))
    (define (atom! tok)
      (define n (string-length tok))
      (when (= n 0) (give-up))
      (define c (string-ref tok 0))
      (define (digit-at? i) (and (< i n) (char<=? #\0 (string-ref tok i) #\9)))
      (cond
        [(and (eqv? c #\:) (> n 1)) (string->keyword (substring tok 1))]
        [(or (char-numeric? c) (and (memv c '(#\- #\+)) (> n 1) (char-numeric? (string-ref tok 1))))
         ;; a whole number as it is mostly written; the other spellings are the reader's
         (if (and (or (digit-at? 0) (eqv? c #\-))
                  (for/and ([i (in-range 1 n)]) (digit-at? i)))
             (string->number tok 10)
             (give-up))]
        [(string=? tok "nil") nil]
        [(string=? tok "true") #t]
        [(string=? tok "false") #f]
        [else (string->symbol tok)]))
    (define (form!)
      (skip!)
      (when (= pos len) (give-up))
      (case (string-ref s pos)
        [(#\[) (set! pos (add1 pos)) (vector->immutable-vector (list->vector (items! #\])))]
        [(#\") (set! pos (add1 pos)) (string!)]
        [(#\{)
         (set! pos (add1 pos))
         (let loop ([xs (items! #\})] [h (hash)])
           (cond [(null? xs) h]
                 [(null? (cdr xs)) (give-up)]
                 [else (loop (cddr xs) (hash-set h (car xs) (cadr xs)))]))]
        [(#\#)
         (set! pos (add1 pos))
         (when (or (= pos len) (not (char-alphabetic? (string-ref s pos)))) (give-up))
         (define tag (token!))
         (skip!)
         (unless (and (< pos len) (eqv? (string-ref s pos) #\")) (give-up))
         (set! pos (add1 pos))
         (define v (string!))
         (case tag
           [("uuid") (with-handlers ([exn:fail:contract? (lambda (_) (give-up))]) (uuid v))]
           [("inst") (inst v)]
           [else (tagged (string->symbol tag) v)])]
        [(#\( #\) #\] #\} #\; #\\) (give-up)]
        [else (atom! (token!))]))
    (form!)))

(define (string->edn s)
  (define fast (fast-read s))
  (define v (if (eq? fast unread) (read-form (open-input-string s)) fast))
  (when (eof-object? v) (raise (exn:fail:read "EDN: nothing to read" (current-continuation-marks) '())))
  v)
(define (string->edn-all s) (read-edn-all (open-input-string s)))

;; ---------------------------------------------------------------- writer

(define (write-edn v [out (current-output-port)])
  (define (seq open close xs)
    (write-string open out)
    (for ([x xs] [i (in-naturals)])
      (unless (zero? i) (write-string " " out))
      (write-edn x out))
    (write-string close out))
  (cond
    [(nil? v) (write-string "nil" out)]
    [(eq? v #t) (write-string "true" out)]
    [(eq? v #f) (write-string "false" out)]
    [(string? v) (write v out)]
    [(keyword? v) (write-string ":" out) (write-string (keyword->string v) out)]
    [(symbol? v) (write-string (symbol->string v) out)]
    [(and (number? v) (exact-integer? v)) (write v out)]
    [(and (number? v) (exact? v)) (write v out)]
    [(number? v)
     (cond [(nan? v) (write-string "##NaN" out)]
           [(infinite? v) (write-string (if (> v 0) "##Inf" "##-Inf") out)]
           [else (write-string (number->string v) out)])]
    [(char? v)
     (write-string (case v [(#\newline) "\\newline"] [(#\space) "\\space"] [(#\tab) "\\tab"]
                     [else (string #\\ v)]) out)]
    [(vector? v) (seq "[" "]" (vector->list v))]
    [(list? v) (seq "(" ")" v)]
    [(hash? v)
     (write-string "{" out)
     (for ([k (sort-values (hash-keys v))] [i (in-naturals)])
       (unless (zero? i) (write-string ", " out))
       (write-edn k out) (write-string " " out) (write-edn (hash-ref v k) out))
     (write-string "}" out)]
    [(set? v) (seq "#{" "}" (sort-values (set->list v)))]
    [(uuid? v) (write-string "#uuid " out) (write (uuid-str v) out)]
    [(inst? v) (write-string "#inst " out) (write (inst-str v) out)]
    [(tagged? v) (write-string "#" out) (write-string (symbol->string (tagged-tag v)) out)
                 (write-string " " out) (write-edn (tagged-value v) out)]
    [(pregexp? v) (write-string "#" out) (write (object-name v) out)]
    [(procedure? v) (write-string (format "#function[~a]" (object-name v)) out)]
    [else (write-string (format "#object[~a]" v) out)]))

(define (edn->string v)
  (define out (open-output-string))
  (write-edn v out)
  (get-output-string out))

;; ---------------------------------------------------------------- order
;; A total order over all values, so sorting never throws.  Within one kind it
;; is the natural order; across kinds it goes by the rank below.

(define (rank v)
  (cond [(nil? v) 0] [(boolean? v) 1] [(real? v) 2] [(char? v) 3] [(string? v) 4]
        [(keyword? v) 5] [(symbol? v) 6] [(uuid? v) 7] [(inst? v) 8] [(vector? v) 9]
        [(list? v) 10] [(hash? v) 11] [(set? v) 12] [else 13]))

(define (cmp-num a b) (cond [(< a b) -1] [(> a b) 1] [else 0]))
(define (cmp-str a b) (cond [(string<? a b) -1] [(string>? a b) 1] [else 0]))

(define (cmp-seq xs ys)
  (cond [(and (null? xs) (null? ys)) 0]
        [(null? xs) -1]
        [(null? ys) 1]
        [else (define c (value-compare (car xs) (car ys)))
              (if (zero? c) (cmp-seq (cdr xs) (cdr ys)) c)]))

(define (value-compare a b)
  (define ra (rank a))
  (define rb (rank b))
  (cond
    [(not (= ra rb)) (cmp-num ra rb)]
    [else
     (case ra
       [(0) 0]
       [(1) (cmp-num (if a 1 0) (if b 1 0))]
       [(2) (cond [(and (nan? a) (nan? b)) 0] [(nan? a) 1] [(nan? b) -1] [else (cmp-num a b)])]
       [(3) (cmp-num (char->integer a) (char->integer b))]
       [(4) (cmp-str a b)]
       [(5) (cmp-str (keyword->string a) (keyword->string b))]
       [(6) (cmp-str (symbol->string a) (symbol->string b))]
       [(7) (cmp-num (uuid-n a) (uuid-n b))]
       [(8) (cmp-str (inst-str a) (inst-str b))]
       [(9) (let ([c (cmp-num (vector-length a) (vector-length b))])
              ;; tuples go element by element; the shorter first on a tie
              (define e (cmp-seq (vector->list a) (vector->list b)))
              (if (zero? e) c e))]
       [(10) (cmp-seq a b)]
       [(11) (cmp-seq (sort-values (hash->list* a)) (sort-values (hash->list* b)))]
       [(12) (cmp-seq (sort-values (set->list a)) (sort-values (set->list b)))]
       [else (cmp-str (format "~a" a) (format "~a" b))])]))

(define (hash->list* h) (for/list ([(k v) h]) (list k v)))
(define (value<? a b) (< (value-compare a b) 0))
(define (sort-values xs) (sort xs value<?))
