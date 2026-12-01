#lang racket/base
;; The store: datoms kept in three immutable indexes, a schema, and transact.
;;
;;   eav : e -> a -> v -> tx      (what an entity has)
;;   ave : a -> v -> e -> tx      (who has this value; also the reverse of refs)
;;   cnt : a -> number of datoms  (what the planner guesses with)
;;
;; A db is a value: transact returns a new one and the old one stays as it was.
(require racket/list racket/set racket/string racket/match "edn.rkt" "sorted.rkt" "id.rkt")

(provide (struct-out db) (struct-out datom) (struct-out tx-report)
         empty-db db-with transact db-datoms datom->vector db-id-kind eid?
         ANY ANY? db-match db-for-each-match db-estimate db-range-for-each db-range-count db-entity-count db-attr-count db-attr-distinct
         db-values db-entity db-attrs-of resolve-eid
         attr-many? attr-ref? attr-unique attr-component? attr-fulltext? attr-auto-domain? attr-tuple-attrs
         attr-reverse? reverse->forward
         fulltext-search tokenize
         KW-DB-ID)

(define KW-DB-ID (kw "db/id"))

(struct datom (e a v tx added?) #:transparent)
(define (datom->vector d) (edn-vector (datom-e d) (datom-a d) (datom-v d) (datom-tx d)))

;; views: a box of hasheq attr -> sorted view (sorted.rkt), made when first asked for
;; ids: 'uuidv7 (new entities get a UUIDv7) or 'long (new entities get the next integer)
;; ecnt: a -> how many entities have a value of a (for "values per entity")
(struct db (schema eav ave cnt max-eid max-tx cache views ids ecnt))
(struct tx-report (db-before db-after tx-data tempids))

;; "No value here": unbound in a match, so #f and nil stay ordinary values.
(struct any-marker () #:property prop:custom-write (lambda (v p m) (write-string "_" p)))
(define ANY (any-marker))
(define (ANY? x) (eq? x ANY))

;; ---------------------------------------------------------------- schema

(define (props sch a) (hash-ref sch a #hash()))
(define (prop db a k) (hash-ref (props (db-schema db) a) (kw k) #f))
(define (attr-many? db a) (eq? (prop db a "db/cardinality") (kw "db.cardinality/many")))
(define (attr-ref? db a) (eq? (prop db a "db/valueType") (kw "db.type/ref")))
(define (attr-unique db a)
  (define u (prop db a "db/unique"))
  (cond [(eq? u (kw "db.unique/identity")) 'identity]
        [(eq? u (kw "db.unique/value")) 'value]
        [else #f]))
(define (attr-component? db a) (eq? (prop db a "db/isComponent") #t))
(define (attr-fulltext? db a) (eq? (prop db a "db/fulltext") #t))
(define (attr-auto-domain? db a) (eq? (prop db a "db.fulltext/autoDomain") #t))
(define (attr-tuple-attrs db a)
  (define t (prop db a "db/tupleAttrs"))
  (and t (vector->list t)))

;; :ns/_name is the reverse of :ns/name
(define (attr-reverse? a)
  (and (keyword? a) (string-prefix? (kw-name a) "_")))
(define (reverse->forward a)
  (define ns (kw-ns a))
  (define n (substring (kw-name a) 1))
  (kw (if ns (string-append ns "/" n) n)))

(define (empty-db [schema #hash()] #:ids [ids 'uuidv7])
  (unless (memq ids '(uuidv7 long)) (raise-argument-error 'empty-db "'uuidv7 or 'long" ids))
  (db (for/hash ([(k v) schema]) (values k v)) #hash() #hash() #hash() 0 1 (box #f) (box (hasheq)) ids #hash()))
(define (db-id-kind d) (db-ids d))

;; ---------------------------------------------------------------- reading

(define (db-values d e a)
  (hash-keys (hash-ref (hash-ref (db-eav d) e #hash()) a #hash())))
(define (db-entity d e) (hash-ref (db-eav d) e #f))
(define (db-attrs-of d e) (hash-keys (hash-ref (db-eav d) e #hash())))
(define (db-entity-count d) (hash-count (db-eav d)))
(define (db-attr-count d a) (hash-ref (db-cnt d) a 0))
(define (db-attr-distinct d a) (hash-count (hash-ref (db-ave d) a #hash())))

(define (db-datoms d)
  (for*/list ([(e av) (db-eav d)] [(a vs) av] [(v tx) vs]) (datom e a v tx #t)))

;; Every datom [e a v tx] that agrees with the given parts; ANY matches all.
(define (db-match d e a v)
  (define eav (db-eav d))
  (define ave (db-ave d))
  (define (from-e e)
    (define av (hash-ref eav e #f))
    (cond [(not av) '()]
          [(not (ANY? a))
           (define vs (hash-ref av a #f))
           (cond [(not vs) '()]
                 [(ANY? v) (for/list ([(v tx) vs]) (datom e a v tx #t))]
                 [else (define tx (hash-ref vs v #f)) (if tx (list (datom e a v tx #t)) '())])]
          [else (for*/list ([(a vs) av] [(v2 tx) vs] #:when (or (ANY? v) (equal? v v2)))
                  (datom e a v2 tx #t))]))
  (cond
    [(not (ANY? e)) (if (eid? e) (from-e e) '())]
    [(not (ANY? a))
     (define vs (hash-ref ave a #f))
     (cond [(not vs) '()]
           [(ANY? v) (for*/list ([(v es) vs] [(e tx) es]) (datom e a v tx #t))]
           [else (for/list ([(e tx) (hash-ref vs v #hash())]) (datom e a v tx #t))])]
    [(not (ANY? v))
     (for*/list ([(a vs) ave] [(e tx) (hash-ref vs v #hash())]) (datom e a v tx #t))]
    [else (db-datoms d)]))

;; Like db-match, but calls (proc e a v) for each datom instead of making a list.
(define (db-for-each-match d e a v proc)
  (define eav (db-eav d))
  (define ave (db-ave d))
  (cond
    [(not (ANY? e))
     (define av (and (eid? e) (hash-ref eav e #f)))
     (when av
       (cond
         [(not (ANY? a))
          (define vs (hash-ref av a #f))
          (when vs
            (if (ANY? v)
                (for ([v (in-hash-keys vs)]) (proc e a v))
                (when (hash-ref vs v #f) (proc e a v))))]
         [else (for* ([(a vs) (in-hash av)] [v2 (in-hash-keys vs)] #:when (or (ANY? v) (equal? v v2)))
                 (proc e a v2))]))]
    [(not (ANY? a))
     (define vs (hash-ref ave a #f))
     (when vs
       (if (ANY? v)
           (for* ([(v es) (in-hash vs)] [e (in-hash-keys es)]) (proc e a v))
           (for ([e (in-hash-keys (hash-ref vs v #hash()))]) (proc e a v))))]
    [(not (ANY? v))
     (for* ([(a vs) (in-hash ave)] [e (in-hash-keys (hash-ref vs v #hash()))]) (proc e a v))]
    [else (for* ([(e av) (in-hash eav)] [(a vs) (in-hash av)] [v (in-hash-keys vs)]) (proc e a v))]))

;; How many datoms a pattern would give.  Each part is ANY (free), 'bound (known
;; at run time, value unknown now), or a value.
(define (db-estimate d e a v)
  (define total (max 1 (for/sum ([(a n) (db-cnt d)]) n)))
  (define ents (max 1 (db-entity-count d)))
  (define (known? x) (not (or (ANY? x) (eq? x 'bound))))
  (cond
    [(known? a)
     (define n (db-attr-count d a))
     (define per-e (if (zero? n) 0 (/ n (max 1 (hash-count (hash-ref (db-ave d) a #hash()))))))
     (cond
       [(and (known? e) (known? v)) (if (null? (db-match d e a v)) 0 1)]
       [(known? e) (length (db-values d e a))]
       [(known? v) (hash-count (hash-ref (hash-ref (db-ave d) a #hash()) v #hash()))]
       [(and (eq? e 'bound) (eq? v 'bound)) (min 1 n)]
       [(eq? e 'bound) (if (zero? n) 0 (max 1 (/ n (max 1 (hash-ref (db-ecnt d) a 1)))))]
       [(eq? v 'bound) (if (zero? n) 0 (max 1 per-e))]
       [else n])]
    [(known? e) (for/sum ([(a vs) (hash-ref (db-eav d) e #hash())]) (hash-count vs))]
    [(eq? e 'bound) (/ total ents)]
    [(known? v) (for/sum ([(a vs) (db-ave d)]) (hash-count (hash-ref vs v #hash())))]
    [else total]))

;; An entity id from an id, a lookup ref [attr value], or a :db/ident keyword.
(define (resolve-eid d x)
  (cond
    [(eid? x) x]
    [(and (vector? x) (= (vector-length x) 2) (keyword? (vector-ref x 0)))
     (define a (vector-ref x 0))
     (unless (attr-unique d a)
       (error 'khana "Lookup ref attribute should be marked as :db/unique: ~a" (edn->string x)))
     (define es (hash-keys (hash-ref (hash-ref (db-ave d) a #hash()) (vector-ref x 1) #hash())))
     (if (null? es) #f (car es))]
    [(keyword? x)
     (define es (hash-keys (hash-ref (hash-ref (db-ave d) (kw "db/ident") #hash()) x #hash())))
     (if (null? es) #f (car es))]
    [else #f]))

;; ---------------------------------------------------------------- writing

(define (h3-set h k1 k2 k3 v)
  (define m1 (hash-ref h k1 #hash()))
  (define m2 (hash-ref m1 k2 #hash()))
  (hash-set h k1 (hash-set m1 k2 (hash-set m2 k3 v))))
(define (h3-remove h k1 k2 k3)
  (define m1 (hash-ref h k1 #hash()))
  (define m2 (hash-remove (hash-ref m1 k2 #hash()) k3))
  (define m1* (if (zero? (hash-count m2)) (hash-remove m1 k2) (hash-set m1 k2 m2)))
  (if (zero? (hash-count m1*)) (hash-remove h k1) (hash-set h k1 m1*)))

(define (has? d e a v) (hash-has-key? (hash-ref (hash-ref (db-eav d) e #hash()) a #hash()) v))

(define (raw-add d e a v tx)
  (if (has? d e a v)
      (values d #f)
      (values (struct-copy db d
                           [eav (h3-set (db-eav d) e a v tx)]
                           [ave (h3-set (db-ave d) a v e tx)]
                           [cnt (hash-update (db-cnt d) a add1 0)]
                           [ecnt (if (zero? (hash-count (hash-ref (hash-ref (db-eav d) e #hash()) a #hash())))
                                     (hash-update (db-ecnt d) a add1 0)
                                     (db-ecnt d))]
                           [max-eid (if (exact-integer? e) (max (db-max-eid d) e) (db-max-eid d))]
                           [cache (box #f)]
                           [views (box (update-view d a (lambda (w) (view-add w v e))))])
              (datom e a v tx #t))))

(define (raw-retract d e a v tx)
  (if (not (has? d e a v))
      (values d #f)
      (values (struct-copy db d
                           [eav (h3-remove (db-eav d) e a v)]
                           [ave (h3-remove (db-ave d) a v e)]
                           [cnt (let ([n (sub1 (hash-ref (db-cnt d) a 0))])
                                  (if (zero? n) (hash-remove (db-cnt d) a) (hash-set (db-cnt d) a n)))]
                           [ecnt (if (= 1 (hash-count (hash-ref (hash-ref (db-eav d) e #hash()) a #hash())))
                                     (let ([n (sub1 (hash-ref (db-ecnt d) a 0))])
                                       (if (zero? n) (hash-remove (db-ecnt d) a) (hash-set (db-ecnt d) a n)))
                                     (db-ecnt d))]
                           [cache (box #f)]
                           [views (box (update-view d a (lambda (w) (view-remove w v e))))])
              (datom e a v tx #f))))

;; ---------------------------------------------------------------- sorted views

(define (update-view d a f)
  (define vs (unbox (db-views d)))
  (define w (hash-ref vs a #f))
  (if w (hash-set vs a (f w)) vs))

;; The sorted AVE of one attribute.
(define (attr-view d a)
  (define b (db-views d))
  (define w (hash-ref (unbox b) a #f))
  (cond
    [(and w (not (view-needs-compact? w))) w]
    [else
     (define w2 (if w
                    (view-compact w)
                    (view-from-pairs (for*/list ([(v es) (hash-ref (db-ave d) a #hash())]
                                                 [e (in-hash-keys es)])
                                       (cons v e)))))
     (set-box! b (hash-set (unbox b) a w2))
     w2]))

;; Each [e v] of attribute a with v inside lo..hi, in value order (desc? reverses);
;; (proc e v) gives #f to stop.  lo / hi: #f or (cons value inclusive?).
(define (db-range-for-each d a lo hi desc? proc)
  (view-for-range (attr-view d a) lo hi desc? (lambda (v e) (proc e v))))
(define (db-range-count d a lo hi)
  (view-count-range (attr-view d a) lo hi))

;; An entity id must be of the db's kind: a UUID in a 'uuidv7 db, an integer in a 'long one.
(define (check-kind d x)
  (unless (if (eq? (db-ids d) 'uuidv7) (uuid? x) (exact-integer? x))
    (error 'transact "Entity ids of this db are ~a, got ~a"
           (if (eq? (db-ids d) 'uuidv7) "UUIDs" "integers") (edn->string x))))

;; A tempid made for a map without :db/id.
(struct auto-tempid (n) #:transparent)
(define (tempid? x) (or (string? x) (and (exact-integer? x) (< x 0)) (auto-tempid? x)))

(define (coll-value? v) (or (list? v) (set? v) (and (vector? v) #t)))
(define (lookup-ref? v) (and (vector? v) (= (vector-length v) 2) (keyword? (vector-ref v 0))))

;; Turn tx-data into a flat list of (list op e a v); op is 'add or 'retract,
;; or (list 'retract-entity e) / (list 'retract-attr e a).
(define (expand d tx-data)
  (define counter 0)
  (define (fresh) (set! counter (add1 counter)) (auto-tempid counter))
  (define out '())
  (define order '())                    ; tempids, in the order they appear
  (define (note! id) (when (tempid? id) (set! order (cons id order))))
  (define (emit! x) (set! out (cons x out)))
  (define (value-of a v)
    ;; a nested map under a ref attr is an entity of its own
    (if (hash? v) (entity! v) v))
  (define (entity! m)
    (define id (hash-ref m KW-DB-ID (lambda () (fresh))))
    (note! id)
    (for ([(a v) m] #:unless (eq? a KW-DB-ID))
      (cond
        [(attr-reverse? a)
         (define fa (reverse->forward a))
         (for ([x (if (and (coll-value? v) (not (lookup-ref? v))) (sequence->list* v) (list v))])
           (emit! (list 'add (value-of fa x) fa id)))]
        [(and (attr-many? d a) (coll-value? v) (not (and (attr-ref? d a) (lookup-ref? v))))
         (for ([x (sequence->list* v)]) (emit! (list 'add id a (value-of a x))))]
        [else (emit! (list 'add id a (value-of a v)))]))
    id)
  (for ([t tx-data])
    (cond
      [(hash? t) (entity! t)]
      [(or (vector? t) (list? t))
       (define xs (sequence->list* t))
       (define op (car xs))
       (cond
         [(eq? op (kw "db/add"))
          (match-define (list _ e a v) xs)
          (note! e)
          (emit! (list 'add e a (value-of a v)))]
         [(and (eq? op (kw "db/retract")) (= (length xs) 4))
          (match-define (list _ e a v) xs)
          (emit! (list 'retract e a v))]
         [(eq? op (kw "db/retract"))
          (emit! (list 'retract-attr (cadr xs) (caddr xs)))]
         [(memq op (list (kw "db/retractEntity") (kw "db.fn/retractEntity")))
          (emit! (list 'retract-entity (cadr xs)))]
         [else (error 'transact "Unknown operation ~a" (edn->string op))])]
      [else (error 'transact "Bad transaction data ~a" (edn->string t))]))
  (values (reverse out) (reverse order)))

(define (sequence->list* v)
  (cond [(list? v) v] [(vector? v) (vector->list v)] [(set? v) (set->list v)] [else (list v)]))

(define (transact d tx-data)
  (define-values (ops order) (expand d tx-data))
  (define tx (db-max-tx d))
  ;; 1. tempids: upsert through unique identity attributes, then new ids
  (define tempids (make-hash))
  (for ([o ops] #:when (and (eq? (car o) 'add) (tempid? (cadr o))))
    (match-define (list _ e a v) o)
    (when (and (eq? (attr-unique d a) 'identity) (not (hash-has-key? tempids e)))
      (define v* (if (and (attr-ref? d a) (not (tempid? v))) (resolve-eid d v) v))
      (define found (hash-keys (hash-ref (hash-ref (db-ave d) a #hash()) v* #hash())))
      (unless (null? found) (hash-set! tempids e (car found)))))
  (define next-eid (db-max-eid d))
  (define (eid-of x)
    (cond [(tempid? x)
           (hash-ref tempids x
                     (lambda ()
                       (define id (if (eq? (db-ids d) 'uuidv7)
                                      (uuidv7)
                                      (begin (set! next-eid (add1 next-eid)) next-eid)))
                       (hash-set! tempids x id)
                       id))]
          [(eid? x) (check-kind d x) x]
          [else (or (resolve-eid d x)
                    (error 'transact "Nothing found for entity id ~a" (edn->string x)))]))
  ;; allocate in the order the tempids appear
  (for ([t order]) (eid-of t))
  (for ([o ops] #:when (memq (car o) '(add retract)))
    (when (tempid? (cadr o)) (eid-of (cadr o)))
    (when (and (attr-ref? d (caddr o)) (tempid? (cadddr o))) (eid-of (cadddr o))))
  ;; 2. apply, one op at a time
  (define report '())
  (define touched (mutable-set))
  (define cur d)
  (define (log! dm) (when dm (set! report (cons dm report))))
  (define (add! e a v)
    (when (and (attr-unique cur a)
               (for/or ([e2 (in-hash-keys (hash-ref (hash-ref (db-ave cur) a #hash()) v #hash()))])
                 (not (equal? e2 e))))
      (error 'transact "Unique constraint violation: ~a ~a" (edn->string a) (edn->string v)))
    (unless (attr-many? cur a)
      (for ([old (db-values cur e a)] #:unless (equal? old v))
        (define-values (d2 dm) (raw-retract cur e a old tx))
        (set! cur d2) (log! dm)))
    (define-values (d2 dm) (raw-add cur e a v tx))
    (set! cur d2) (log! dm)
    (set-add! touched e))
  (define (retract! e a v)
    (define-values (d2 dm) (raw-retract cur e a v tx))
    (set! cur d2) (log! dm)
    (set-add! touched e))
  (define (retract-entity! e)
    (for* ([a (db-attrs-of cur e)] [v (db-values cur e a)])
      (retract! e a v)
      (when (and (attr-component? cur a) (eid? v)) (retract-entity! v)))
    ;; and every ref that points at it
    (for* ([(a vs) (db-ave cur)] #:when (attr-ref? cur a)
           [e2 (in-hash-keys (hash-ref vs e #hash()))])
      (retract! e2 a e)))
  (for ([o ops])
    (case (car o)
      [(add retract)
       (match-define (list op e0 a v0) o)
       (define e (eid-of e0))
       (define v (if (and (attr-ref? cur a) (or (tempid? v0) (lookup-ref? v0) (keyword? v0) (eid? v0)))
                     (eid-of v0)
                     v0))
       (if (eq? op 'add) (add! e a v) (retract! e a v))]
      [(retract-attr)
       (define e (eid-of (cadr o)))
       (for ([v (db-values cur e (caddr o))]) (retract! e (caddr o) v))]
      [(retract-entity) (retract-entity! (eid-of (cadr o)))]))
  ;; 3. composite tuples (:db/tupleAttrs) follow their parts
  (define tuple-attrs
    (for/list ([(a p) (db-schema cur)] #:when (attr-tuple-attrs cur a)) a))
  (for* ([e touched] [ta tuple-attrs])
    (define parts (for/list ([c (attr-tuple-attrs cur ta)])
                    (define vs (db-values cur e c))
                    (if (null? vs) nil (car vs))))
    (define now (db-values cur e ta))
    (cond
      [(andmap nil? parts) (for ([v now]) (retract! e ta v))]
      [else
       (define t (apply edn-vector parts))
       (unless (equal? now (list t)) (add! e ta t))]))
  (define d-after (struct-copy db cur [max-tx (add1 tx)] [max-eid (max next-eid (db-max-eid cur))]))
  (tx-report d d-after (reverse report)
             (for/hash ([(k v) tempids] #:unless (auto-tempid? k)) (values k v))))

(define (db-with d tx-data) (tx-report-db-after (transact d tx-data)))

;; ---------------------------------------------------------------- fulltext
;; A small search: words are runs of letters and digits, lower-cased; a
;; document is one [e a v] of a :db/fulltext attribute; the score is BM25.

(define (tokenize s)
  (for/list ([w (regexp-match* #px"(?:\\p{L}|\\p{N})+" (string-downcase s))]) w))

(define (fulltext-index d)
  (define c (db-cache d))
  (or (unbox c)
      (let ()
        (define docs
          (for*/list ([(a vs) (db-ave d)] #:when (attr-fulltext? d a)
                      [(v es) vs] #:when (string? v) [e (in-hash-keys es)])
            (vector e a v (tokenize v))))
        (define df (make-hash))
        (for ([doc docs]) (for ([w (remove-duplicates (vector-ref doc 3))]) (hash-update! df w add1 0)))
        (define avg (if (null? docs) 1 (/ (for/sum ([x docs]) (length (vector-ref x 3))) (length docs))))
        (define idx (vector docs df (max 1 avg)))
        (set-box! c idx)
        idx)))

;; (fulltext-search d query #:attr a #:top n) -> list of (vector e a v), best first
(define (fulltext-search d q #:attr [attr #f] #:top [top 10])
  (define idx (fulltext-index d))
  (define docs (vector-ref idx 0))
  (define df (vector-ref idx 1))
  (define avg (vector-ref idx 2))
  (define n (length docs))
  (define terms (remove-duplicates (tokenize q)))
  (define k1 1.2)
  (define b 0.75)
  (define scored
    (for*/list ([doc docs]
                #:when (or (not attr) (eq? attr (vector-ref doc 1)))
                [words (in-value (vector-ref doc 3))]
                [s (in-value (for/sum ([t terms])
                               (define tf (count (lambda (w) (string=? w t)) words))
                               (if (zero? tf) 0
                                   (let* ([dfn (hash-ref df t 0)]
                                          [idf (log (+ 1 (/ (+ (- n dfn) 0.5) (+ dfn 0.5))))])
                                     (* idf (/ (* tf (+ k1 1))
                                               (+ tf (* k1 (+ (- 1 b) (* b (/ (length words) avg)))))))))))]
                #:when (> s 0))
      (cons s doc)))
  (define ranked (sort scored (lambda (x y)
                                (or (> (car x) (car y))
                                    (and (= (car x) (car y))
                                         (eid<? (vector-ref (cdr x) 0) (vector-ref (cdr y) 0)))))))
  (for/list ([x (take ranked (min top (length ranked)))])
    (define doc (cdr x))
    (edn-vector (vector-ref doc 0) (vector-ref doc 1) (vector-ref doc 2))))
