#lang racket/base
;; The operations hosigraph asks of its khana (Hosigraph.Internal.Khana), on
;; a khana-rkt db: what the Datalevin backend does with Clojure in a dtlv repl
;; or a JVM, done here.  One request is an EDN map with :op; the answer is a
;; Racket value (the door renders it as EDN).
;;
;;   {:op :entity :e 7}                      -> [[a v] …]           the entity, in index order
;;   {:op :entities :es [7 9]}               -> [[[a v] …] …]       one per id asked, in that order
;;   {:op :entity-and-count :e 1}            -> [[[a v] …] n]       and how many datoms there are
;;   {:op :count}                            -> n
;;   {:op :schema-attrs}                     -> [a …]               every attribute the file's schema keeps
;;   {:op :datoms}                           -> [[e a v] …]         every datom, in index order
;;   {:op :page :lo 7|nil :n 100}            -> [[[e a v] …] next|nil]
;;   {:op :highest :a :k :cur [v e]|nil :n 20}            -> [[e a v] …]
;;   {:op :highest-in :a :k :keys [x …] :cur [v e]|nil :n 20} -> [[e a [key order]] …]
;;   {:op :lookup :a :k :vs [v …]}           -> [[v e|nil] …]
;;   {:op :query :q "[:find …]" :in [x …]}   -> the rows, as q gives them
;;   {:op :query-many :qs [["[:find …]" [x …]] …]}     -> [rows …]   one snapshot
;;   {:op :transact :ops [[:db/add e a v] …]}             -> nil      (a write)
;;   {:op :retract-ranges :ranges [[lo hi] …] :extra [:db/add …]} -> n  (a write)
;;   {:op :copy-to :path "…"}                -> nil   every datom, into a new file (compacted)
;;   {:op :sync}                             -> nil   make what was written durable now
;;
;; Keywords that EDN cannot spell (an IRI, say) come in as #hosi/kw "text"
;; and go out as (hosi/kw "text"), which every EDN reader reads (no answer
;; holds a list otherwise).  Rules come in as #hosi/rules "[…]".  Entity ids
;; are longs.
(require racket/list racket/string racket/set "main.rkt" "store.rkt")

(provide hosi-read hosi-write hosi-write-op? hosi-in hosi-out)

;; ---------------------------------------------------------------- the wire

(define (plain-kw? s) (regexp-match? #px"^[A-Za-z*+!_?<>=.-][A-Za-z0-9*+!_?<>=.-]*(/[A-Za-z*+!_?<>=.-][A-Za-z0-9*+!_?<>=.:#-]*)?$" s))

;; what came in: #hosi/kw "…" -> the keyword
(define (hosi-in x)
  (cond
    [(and (tagged? x) (eq? (tagged-tag x) 'hosi/kw) (string? (tagged-value x))) (string->keyword (tagged-value x))]
    [(and (tagged? x) (eq? (tagged-tag x) 'hosi/rules) (string? (tagged-value x))) (string->edn (tagged-value x))]
    [(vector? x) (for/vector #:length (vector-length x) ([y (in-vector x)]) (hosi-in y))]
    [(list? x) (map hosi-in x)]
    [(hash? x) (for/hash ([(k v) (in-hash x)]) (values (hosi-in k) (hosi-in v)))]
    [else x]))

;; what goes out: a keyword EDN cannot spell -> #hosi/kw "…"
(define (hosi-out x)
  (cond
    [(keyword? x) (let ([s (keyword->string x)]) (if (plain-kw? s) x (list 'hosi/kw s)))]
    [(vector? x) (for/vector #:length (vector-length x) ([y (in-vector x)]) (hosi-out y))]
    [(list? x) (map hosi-out x)]
    [(hash? x) (for/hash ([(k v) (in-hash x)]) (values (hosi-out k) (hosi-out v)))]
    [else x]))

(define (K s) (string->keyword s))
(define (arg m k [dflt (lambda () (error 'hosi "the request has no ~a" k))])
  (define v (hash-ref m (K k) dflt))
  (if (nil? v) #f v))

;; ---------------------------------------------------------------- reads

(define (entity-rows d e)
  (define ent (and (exact-integer? e) (db-entity d e)))
  (if ent
      (for*/vector ([a (in-list (sort-values (hash-keys ent)))]
                    [v (in-list (sort-values (hash-keys (hash-ref ent a))))])
        (vector a v))
      (vector)))

(define (for-each-from d lo proc) (db-for-each-from d lo proc))

(define (datom-rows d)
  (define acc '())
  (for-each-from d #f (lambda (e a v) (set! acc (cons (vector e a v) acc)) #t))
  (list->vector (reverse acc)))

;; whole entities, at most n datoms (more when one entity has more), and
;; where the next page starts, as the Datalevin backend gives them: n + 1
;; datoms are read; the entity of the last of them goes to the next page
(define (page d lo n)
  (define acc '())
  (define k 0)
  (for-each-from d lo (lambda (e a v) (set! acc (cons (vector e a v) acc)) (set! k (add1 k)) (<= k n)))
  (define got (reverse acc))
  (cond
    [(<= (length got) n) (vector (list->vector got) nil)]
    [else
     (define x (list-ref got n))
     (define whole (for/list ([y (in-list got)] #:break (equal? (vector-ref y 0) (vector-ref x 0))) y))
     (if (null? whole)
         (page d lo (* 2 n))
         (vector (list->vector whole) (vector-ref x 0)))]))

;; the datoms of a from the high end: the largest value first, then the
;; largest entity; after (v e) when cur is given
(define (highest d a cur n)
  (define acc '())
  (define k 0)
  (define-values (cv ce) (if cur (values (vector-ref cur 0) (vector-ref cur 1)) (values #f #f)))
  (when (> n 0)
    (db-range-for-each d a #f (and cur (cons cv #t)) #t
                       (lambda (e v)
                         (cond
                           [(and cur (equal? v cv) (>= e ce)) #t]       ; at the cursor's value, not yet past it
                           [else (set! acc (cons (vector e a v) acc))
                                 (set! k (add1 k))
                                 (< k n)]))))
  (list->vector (reverse acc)))

;; a two-part tuple [key order]: from the high end of order, only for these keys
(define (highest-in d a keys cur n)
  (define-values (cv ce) (if cur (values (vector-ref cur 0) (vector-ref cur 1)) (values #f #f)))
  ;; each key's run, from its top, merged: the head of each key, one at a time
  (define (head k hi skip-e)
    (define found #f)
    (db-range-for-each d a (cons (vector k nil) #t) (cons (vector k hi) #t) #t
                       (lambda (e v)
                         (define o (vector-ref v 1))
                         (cond
                           [(nil? o) #f]                                ; a half-made tuple: the end of the run
                           [(and skip-e (equal? o hi) (>= e skip-e)) #t]
                           [else (set! found (vector o e k)) #f])))
    found)
  (define (later? x y)                      ; x before y: larger order, then larger entity
    (or (> (vector-ref x 0) (vector-ref y 0))
        (and (= (vector-ref x 0) (vector-ref y 0)) (> (vector-ref x 1) (vector-ref y 1)))))
  (define hi0 (if cur cv 9223372036854775807))
  (let loop ([heads (sort (filter values (for/list ([k (in-list (remove-duplicates keys))]) (head k hi0 (and cur ce)))) later?)]
             [out '()]
             [k 0])
    (cond
      [(or (= k n) (null? heads)) (list->vector (reverse out))]
      [else
       (define top (car heads))
       (define nx (head (vector-ref top 2) (vector-ref top 0) (vector-ref top 1)))
       (loop (if nx (sort (cons nx (cdr heads)) later?) (cdr heads))
             (cons (vector (vector-ref top 1) a (vector (vector-ref top 2) (vector-ref top 0))) out)
             (add1 k))])))

(define (lookup d a vs)
  (for/vector ([v (in-list vs)])
    (define es (db-match d ANY a v))
    (vector v (if (null? es) nil (datom-e (car es))))))




(define (ask d qtext inputs) (apply q qtext d inputs))

(define (hosi-read d m)
  (define op (arg m "op"))
  (case op
    [(#:entity) (entity-rows d (arg m "e"))]
    [(#:entities) (for/vector ([e (in-vector (arg m "es"))]) (entity-rows d e))]
    [(#:entity-and-count) (vector (entity-rows d (arg m "e")) (db-datom-count d))]
    [(#:count) (db-datom-count d)]
    [(#:schema-attrs) (for/vector ([a (in-hash-keys (db-schema d))]) a)]
    [(#:datoms) (datom-rows d)]
    [(#:page) (page d (arg m "lo" #f) (max 1 (arg m "n")))]
    [(#:highest) (highest d (arg m "a") (arg m "cur" #f) (max 1 (arg m "n")))]
    [(#:highest-in) (highest-in d (arg m "a") (vector->list (arg m "keys")) (arg m "cur" #f) (max 1 (arg m "n")))]
    [(#:lookup) (lookup d (arg m "a") (vector->list (arg m "vs")))]
    [(#:query) (ask d (arg m "q") (vector->list (arg m "in")))]
    [(#:query-many) (for/vector ([x (in-vector (arg m "qs"))])
                      (ask d (vector-ref x 0) (vector->list (vector-ref x 1))))]
    [else (error 'hosi "not a read: ~a" (edn->string op))]))

(define (db-datom-count d) (db-total-datoms d))

;; ---------------------------------------------------------------- writes

;; A unique value another entity holds is refused in the words of Datalevin,
;; which hosigraph reads (the attribute and the holder):
;;   Cannot add #datalevin/Datom [<e> :<attr> <value>] because of unique constraint: <holder>
(define (transact/said-as-datalevin d ops)
  (with-handlers ([exn:fail:khana-unique?
                   (lambda (x)
                     (raise (exn:fail (format "Cannot add #datalevin/Datom [~a ~a ~a] because of unique constraint: ~a"
                                              (edn->string (exn:fail:khana-unique-e x)) (edn->string (exn:fail:khana-unique-a x))
                                              (edn->string (exn:fail:khana-unique-v x)) (edn->string (exn:fail:khana-unique-holder x)))
                                      (current-continuation-marks))))])
    (transact d ops)))

(define (hosi-write-op? m) (memq (arg m "op" #f) '(#:transact #:retract-ranges #:copy-to #:sync)))

;; (hosi-write d m) -> (values new-db answer)
(define (hosi-write d m)
  (case (arg m "op")
    [(#:sync) (db-sync! d) (values d nil)]
    [(#:transact)
     (define ops (vector->list (arg m "ops")))
     (if (null? ops)
         (values d nil)
         (values (tx-report-db-after (transact/said-as-datalevin d ops)) nil))]
    [(#:retract-ranges)
     (define ranges (vector->list (arg m "ranges")))
     (define extra (arg m "extra"))
     (define derived (for/list ([(a p) (in-hash (db-schema d))]
                                #:when (hash-ref p (K "db/tupleAttrs") #f))
                       a))
     (define ops
       (for*/list ([r (in-list ranges)]
                   [x (in-list (let ([acc '()])
                                 (for-each-from d (vector-ref r 0)
                                                (lambda (e a v)
                                                  (cond [(> e (vector-ref r 1)) #f]
                                                        [else (set! acc (cons (vector e a v) acc)) #t])))
                                 (reverse acc)))]
                   #:unless (memq (vector-ref x 1) derived))
         (vector (K "db/retract") (vector-ref x 0) (vector-ref x 1) (vector-ref x 2))))
     (define all (append ops (if extra (list extra) '())))
     (values (if (null? all) d (tx-report-db-after (transact/said-as-datalevin d all))) (length ops))]
    [(#:copy-to)
     (define path (arg m "path"))
     (define d2 (open-db path (db-schema d) #:ids (db-id-kind d)))
     ;; the file is closed however the copy ends (all the db values of one file share it)
     (dynamic-wind
      void
      (lambda ()
        (for/fold ([d2 d2]) ([chunk (in-list (chunks (vector->list (datom-rows d)) 5000))])
          (define d3
            (tx-report-db-after
             (transact d2 (for/list ([x (in-list chunk)]
                                   #:unless (hash-ref (hash-ref (db-schema d) (vector-ref x 1) (hash)) (K "db/tupleAttrs") #f))
                          (vector (K "db/add") (vector-ref x 0) (vector-ref x 1) (vector-ref x 2)))
                       #:durable? #t)))
          (db-release! d2 d3)
          d3))
      (lambda () (close-db d2)))
     (values d nil)]
    [else (error 'hosi "not a write: ~a" (edn->string (arg m "op" #f)))]))

(define (chunks xs n)
  (if (null? xs) '() (let-values ([(a b) (split-at xs (min n (length xs)))]) (cons a (chunks b n)))))
