#lang racket/base
;; pull: an entity as a map, shaped by a pattern.
;;
;;   [:a :b]                 attributes
;;   [*]                     every attribute
;;   [:db/id]                the id
;;   [{:ref [:x]}]           follow a ref
;;   [{:friend ...}]         follow it again and again (or {:friend 2}: twice)
;;   [:ns/_ref]              who points here
;;   [[:a :limit 5 :default 0 :as "x"]]  or  [(:a :limit 5)]
(require racket/list racket/match "edn.rkt" "store.rkt")

(provide pull pull-many)

(define DEFAULT-LIMIT 1000)
(define K-LIMIT (kw "limit"))
(define K-DEFAULT (kw "default"))
(define K-AS (kw "as"))

(struct spec (attr key reverse? limit default sub) #:transparent)
;; sub: #f, a parsed pattern (list of specs / '*), or (list 'recur depth-or-#f)

(define (pull-error fmt . args)
  (raise (exn:fail (string-append "Pull: " (apply format fmt args)) (current-continuation-marks))))

(define (star? x) (or (eq? x '*) (equal? x "*")))

(define (parse-attr-spec x)
  ;; -> spec without sub
  (define (opts attr kvs)
    (let loop ([kvs kvs] [s (base attr)])
      (cond
        [(null? kvs) s]
        [(null? (cdr kvs)) (pull-error "Odd options in ~a" (edn->string x))]
        [else
         (define k (car kvs)) (define v (cadr kvs))
         (loop (cddr kvs)
               (cond [(or (eq? k K-LIMIT) (eq? k 'limit)) (struct-copy spec s [limit (if (nil? v) #f v)])]
                     [(or (eq? k K-DEFAULT) (eq? k 'default)) (struct-copy spec s [default v])]
                     [(or (eq? k K-AS) (eq? k 'as)) (struct-copy spec s [key v])]
                     [else (pull-error "Unknown option ~a" (edn->string k))]))])))
  (define (base attr)
    (unless (keyword? attr) (pull-error "Bad attribute ~a" (edn->string attr)))
    (if (attr-reverse? attr)
        (spec (reverse->forward attr) attr #t DEFAULT-LIMIT (void) #f)
        (spec attr attr #f DEFAULT-LIMIT (void) #f)))
  (cond
    [(keyword? x) (base x)]
    [(and (or (vector? x) (list? x)) (pair? (sequence->list x)))
     (define xs (sequence->list x))
     (match xs
       [(list 'limit a n) (opts a (list K-LIMIT n))]
       [(list 'default a v) (opts a (list K-DEFAULT v))]
       [(cons a kvs) (opts a kvs)])]
    [else (pull-error "Bad attribute spec ~a" (edn->string x))]))

(define (sequence->list x) (if (vector? x) (vector->list x) x))

(define (parse-pattern p)
  (define xs (cond [(vector? p) (vector->list p)] [(list? p) p]
                   [else (pull-error "Pattern should be a vector, got ~a" (edn->string p))]))
  (append*
   (for/list ([x xs])
     (cond
       [(star? x) (list '*)]
       [(hash? x)
        (for/list ([(k v) x])
          (define s (parse-attr-spec k))
          (struct-copy spec s
                       [sub (cond [(eq? v '...) (list 'recur #f)]
                                  [(exact-nonnegative-integer? v) (list 'recur v)]
                                  [else (parse-pattern v)])]))]
       [else (list (parse-attr-spec x))]))))

(define (pull d pattern e)
  (define e* (resolve-eid d e))
  (and e* (pull-entity d (parse-pattern pattern) e* (list e*) (hash))))

(define (pull-many d pattern es)
  (define p (parse-pattern pattern))
  (for/list ([e es])
    (define e* (resolve-eid d e))
    (or (and e* (pull-entity d p e* (list e*) (hash))) nil)))

;; depths: how many times each recursive spec has been followed on this path
(define (pull-entity d specs e path depths)
  (define ent (db-entity d e))
  (cond
    [(not ent) #f]
    [else
     (define star (memq '* specs))
     (define named (filter spec? specs))
     (define named-attrs (for/list ([s named] #:unless (spec-reverse? s)) (spec-attr s)))
     (define out
       (for/fold ([m (hash)]) ([s named])
         (pull-spec d s specs e path depths m)))
     (define out*
       (if star
           (for/fold ([m out]) ([a (hash-keys ent)] #:unless (memq a named-attrs))
             (pull-spec d (spec a a #f DEFAULT-LIMIT (void)
                                (and (attr-component? d a) (list '*)))
                        specs e path depths m))
           out))
     (cond
       [(or star (memq KW-DB-ID named-attrs)) (hash-set out* KW-DB-ID e)]
       [(zero? (hash-count out*)) #f]
       [else out*])]))

(define (limited xs n) (if (and n (> (length xs) n)) (take xs n) xs))

(define (pull-spec d s specs e path depths m)
  (define a (spec-attr s))
  (cond
    [(eq? a KW-DB-ID) (hash-set m (spec-key s) e)]
    [else
     (define-values (vals many? ref?)
       (if (spec-reverse? s)
           (values (sort-values (for/list ([dm (db-match d ANY a e)]) (datom-e dm)))
                   (not (attr-component? d a))
                   #t)
           (values (sort-values (db-values d e a)) (attr-many? d a) (attr-ref? d a))))
     (cond
       [(null? vals)
        (if (void? (spec-default s)) m (hash-set m (spec-key s) (spec-default s)))]
       [else
        (define (follow v)
          (define sub (spec-sub s))
          (cond
            [(not ref?) v]
            [(not sub) (hash KW-DB-ID v)]
            [(and (pair? sub) (eq? (car sub) 'recur))
             (define max-depth (cadr sub))
             (define seen (hash-ref depths (spec-key s) 0))
             (cond
               [(memv v path) (hash KW-DB-ID v)]
               [(and max-depth (>= seen max-depth)) #f]
               [else (or (pull-entity d specs v (cons v path) (hash-set depths (spec-key s) (add1 seen)))
                         (hash KW-DB-ID v))])]
            [else (or (pull-entity d sub v (cons v path) depths) (hash KW-DB-ID v))]))
        (define pulled (filter values (map follow (if many? (limited vals (spec-limit s)) (list (car vals))))))
        (cond
          [(null? pulled) m]
          [many? (hash-set m (spec-key s) (list->immutable-vector pulled))]
          [else (hash-set m (spec-key s) (car pulled))])])]))

(define (list->immutable-vector xs) (vector->immutable-vector (list->vector xs)))
