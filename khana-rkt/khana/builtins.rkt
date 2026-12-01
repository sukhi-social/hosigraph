#lang racket/base
;; The functions a query can call: [(f ...)] and [(f ...) binding].
;; They take and give EDN values, with Clojure's meaning where it differs
;; from Racket's (nil and false are the only false values, str of nil is "").
(require racket/list racket/string racket/set racket/math "edn.rkt" "store.rkt" "id.rkt")

(provide builtins clj-str)

(define (bool x) (if x #t #f))

(define (cmp-chain ok?)
  (lambda xs
    (let loop ([xs xs])
      (or (null? xs) (null? (cdr xs))
          (and (ok? (car xs) (cadr xs)) (loop (cdr xs)))))))

(define (num-or-value-cmp a b)
  (if (and (real? a) (real? b))
      (cond [(< a b) -1] [(> a b) 1] [else 0])
      (value-compare a b)))

(define (clj-str . xs)
  (apply string-append
         (for/list ([x xs])
           (cond [(nil? x) ""]
                 [(string? x) x]
                 [(char? x) (string x)]
                 [else (edn->string x)]))))

(define (seq x)
  (cond [(list? x) x] [(vector? x) (vector->list x)] [(set? x) (set->list x)]
        [(hash? x) (for/list ([(k v) x]) (edn-vector k v))]
        [(string? x) (string->list x)]
        [(nil? x) '()]
        [else (error 'khana "Don't know how to make a sequence of ~a" (edn->string x))]))

(define (getv m k [default nil])
  (cond [(hash? m) (hash-ref m k default)]
        [(and (vector? m) (exact-nonnegative-integer? k) (< k (vector-length m))) (vector-ref m k)]
        [(set? m) (if (set-member? m k) k default)]
        [else default]))

(define (one-value d e a who)
  (when (attr-many? d a)
    (error 'khana "~a: ~a is of cardinality many" who (edn->string a)))
  (define e* (resolve-eid d e))
  (define vs (if e* (db-values d e* a) '()))
  (if (null? vs) #f (box (car vs))))

(define (like-rx pattern escape)
  (define out (open-output-string))
  (write-string "^" out)
  (let loop ([cs (string->list pattern)])
    (unless (null? cs)
      (define c (car cs))
      (cond
        [(and escape (char=? c escape) (pair? (cdr cs)))
         (write-string (regexp-quote (string (cadr cs))) out) (loop (cddr cs))]
        [(char=? c #\%) (write-string ".*" out) (loop (cdr cs))]
        [(char=? c #\_) (write-string "." out) (loop (cdr cs))]
        [else (write-string (regexp-quote (string c)) out) (loop (cdr cs))])))
  (write-string "$" out)
  (pregexp (get-output-string out)))

(define (like s pattern [opts #hash()])
  (define esc (let ([e (hash-ref opts (kw "escape") #f)]) (and (char? e) e)))
  (bool (and (string? s) (regexp-match? (like-rx pattern esc) s))))

(define (as-rx r) (if (string? r) (pregexp r) r))
(define (re-result m) (cond [(not m) nil] [(null? (cdr m)) (car m)]
                            [else (apply edn-vector (map (lambda (x) (or x nil)) m))]))

;; ---------------------------------------------------------------- ActivityPub, Matrix
;; An IRI's host, lower-cased: (iri-host "https://Example.social/users/a") = "example.social"
(define (iri-host s)
  (define m (and (string? s) (regexp-match #px"^[A-Za-z][A-Za-z0-9+.-]*://(?:[^/?#@]*@)?(\\[[^\\]]*\\]|[^/?#:]+)" s)))
  (if m (string-downcase (cadr m)) nil))

;; A Matrix identifier is a sigil, a local part, a colon and a server name:
;; @alice:example.org (user), !room:example.org, #alias:example.org.  Event ids
;; of newer rooms ($ and a hash) have no server.
(define (mxid-parts s)
  (and (string? s) (regexp-match #px"^([@!#$+])([^:]*):(.+)$" s)))
(define (mxid-server s) (let ([m (mxid-parts s)]) (if m (string-downcase (cadddr m)) nil)))
(define (mxid-localpart s) (let ([m (mxid-parts s)]) (if m (caddr m) nil)))

(define builtins
  (hasheq
   '= (lambda xs (or (null? xs) (andmap (lambda (y) (equal? (car xs) y)) (cdr xs))))
   '== (cmp-chain =)
   'not= (lambda xs (not (or (null? xs) (andmap (lambda (y) (equal? (car xs) y)) (cdr xs)))))
   '!= (lambda xs (not (or (null? xs) (andmap (lambda (y) (equal? (car xs) y)) (cdr xs)))))
   '< (cmp-chain (lambda (a b) (< (num-or-value-cmp a b) 0)))
   '> (cmp-chain (lambda (a b) (> (num-or-value-cmp a b) 0)))
   '<= (cmp-chain (lambda (a b) (<= (num-or-value-cmp a b) 0)))
   '>= (cmp-chain (lambda (a b) (>= (num-or-value-cmp a b) 0)))
   '+ + '- - '* * '/ /
   'quot quotient 'rem remainder 'mod modulo
   'inc add1 'dec sub1
   'max (lambda xs (car (sort xs (lambda (a b) (> (num-or-value-cmp a b) 0)))))
   'min (lambda xs (car (sort xs (lambda (a b) (< (num-or-value-cmp a b) 0)))))
   'abs abs
   'zero? zero? 'pos? positive? 'neg? negative? 'even? even? 'odd? odd?
   'compare num-or-value-cmp
   'identity (lambda (x) x)
   'ground (lambda (x) x)
   'str clj-str
   'subs (lambda (s start [end #f]) (substring s start (or end (string-length s))))
   'keyword (lambda xs (kw (string-join (map clj-str (filter (lambda (x) (not (nil? x))) xs)) "/")))
   'name (lambda (x) (cond [(keyword? x) (kw-name x)] [(symbol? x) (symbol->string x)] [else x]))
   'namespace (lambda (x) (or (and (keyword? x) (kw-ns x)) nil))
   'vector edn-vector
   'list list
   'tuple edn-vector
   'untuple (lambda (t) t)
   'hash-map (lambda xs (let loop ([xs xs] [h (hash)])
                          (if (null? xs) h (loop (cddr xs) (hash-set h (car xs) (cadr xs))))))
   'hash-set (lambda xs (list->set xs))
   'count (lambda (x) (if (string? x) (string-length x) (length (seq x))))
   'empty? (lambda (x) (null? (seq x)))
   'not-empty (lambda (x) (if (null? (seq x)) nil x))
   'contains? (lambda (c k) (cond [(hash? c) (hash-has-key? c k)]
                                  [(set? c) (set-member? c k)]
                                  [(vector? c) (and (exact-nonnegative-integer? k) (< k (vector-length c)))]
                                  [else #f]))
   'get getv
   'nil? nil? 'some? (lambda (x) (not (nil? x)))
   'true? (lambda (x) (eq? x #t)) 'false? (lambda (x) (eq? x #f))
   'not (lambda (x) (not (truthy? x)))
   'and (lambda xs (let loop ([xs xs] [last #t])
                     (cond [(null? xs) last] [(truthy? (car xs)) (loop (cdr xs) (car xs))] [else (car xs)])))
   'or (lambda xs (let loop ([xs xs])
                    (cond [(null? xs) nil] [(truthy? (car xs)) (car xs)] [else (loop (cdr xs))])))
   'string? string? 'number? number? 'int? exact-integer? 'keyword? keyword?
   'vector? vector? 'map? hash? 'set? set? 'boolean? boolean?
   're-pattern pregexp
   're-find (lambda (r s) (re-result (regexp-match (as-rx r) s)))
   're-matches (lambda (r s) (define m (regexp-match (as-rx r) s))
                 (if (and m (string=? (car m) s)) (re-result m) nil))
   're-seq (lambda (r s) (define ms (regexp-match* (as-rx r) s #:match-select values))
             (if (null? ms) nil (map re-result ms)))
   'iri-host iri-host
   'mxid-server mxid-server
   'mxid-localpart mxid-localpart
   ;; UUIDv7: the millisecond an id was made at, and the ids that bound a millisecond
   'uuid-ms (lambda (u) (if (uuidv7? u) (uuid-ms u) nil))
   'uuidv7-floor uuidv7-floor
   'uuidv7-ceiling uuidv7-ceiling
   'starts-with? (lambda (s p) (and (string? s) (string-prefix? s p)))
   'ends-with? (lambda (s p) (and (string? s) (string-suffix? s p)))
   'includes? (lambda (s p) (and (string? s) (string-contains? s p)))
   'lower-case string-downcase
   'clojure.string/blank? (lambda (s) (or (nil? s) (string=? (string-trim s) "")))
   'clojure.string/starts-with? string-prefix?
   'clojure.string/ends-with? string-suffix?
   'clojure.string/includes? string-contains?
   'clojure.string/lower-case string-downcase
   'clojure.string/upper-case string-upcase
   'clojure.string/trim string-trim
   'clojure.string/join (case-lambda [(xs) (apply clj-str (seq xs))]
                                     [(sep xs) (string-join (map clj-str (seq xs)) sep)])
   'like like
   'not-like (lambda args (not (apply like args)))
   'in (lambda (x coll) (bool (member x (seq coll))))
   'not-in (lambda (x coll) (not (member x (seq coll))))
   ;; these read the database; the first argument is the source ($)
   'get-else (lambda (d e a default)
               (when (nil? default) (error 'khana "get-else: nil default value is not supported"))
               (define b (one-value d e a 'get-else))
               (if b (unbox b) default))
   'get-some (lambda (d e . attrs)
               (or (for/or ([a attrs])
                     (define v (one-value d e a 'get-some))
                     (and v (edn-vector a (unbox v))))
                   nil))
   'missing? (lambda (d e a)
               (define e* (resolve-eid d e))
               (or (not e*) (null? (db-values d e* a))))))
