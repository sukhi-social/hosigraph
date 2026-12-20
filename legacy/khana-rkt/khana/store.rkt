#lang racket/base
;; The store: datoms kept in three immutable indexes, a schema, and transact.
;;
;;   eav : e -> a -> v -> tx      (what an entity has)
;;   ave : a -> v -> e -> tx      (who has this value; also the reverse of refs)
;;   cnt : a -> number of datoms  (what the planner guesses with)
;;
;; A db is a value: transact returns a new one and the old one stays as it was.
;;
;; A db can also live on disk (open-db): then the indexes are in redb
;; (disk.rkt) and the db value holds a snapshot of them; the hashes above stay
;; empty.  Every read below goes one way or the other.
(require racket/list racket/set racket/string racket/match "edn.rkt" "sorted.rkt" "id.rkt"
         "disk.rkt" "codec.rkt" (only-in "redb.rkt" store-write! store-verify store-verified-whole? snap-close
                  store-snapshot store-address store-attach))

(provide (struct-out db) (struct-out datom) (struct-out tx-report) (struct-out exn:fail:khana-unique)
         empty-db db-with transact db-datoms datom->vector db-id-kind eid?
         ANY ANY? db-match db-for-each-match db-estimate db-range-for-each db-range-count db-entity-count db-attr-count db-attr-distinct
         db-values db-entity db-attrs-of resolve-eid
         attr-many? attr-ref? attr-unique attr-component? attr-fulltext? attr-auto-domain? attr-tuple-attrs
         attr-reverse? reverse->forward
         fulltext-search tokenize
         open-db close-db db-on-disk? db-seq db-sync! db-release! db-verify verify-db-file
         db-store-address db-view db-view-newest db-for-each-from db-total-datoms
         KW-DB-ID)

(define KW-DB-ID (kw "db/id"))

(struct datom (e a v tx added?) #:transparent)
(define (datom->vector d) (edn-vector (datom-e d) (datom-a d) (datom-v d) (datom-tx d)))

;; views: a box of hasheq attr -> sorted view (sorted.rkt), made when first asked for
;; ids: 'uuidv7 (new entities get a UUIDv7) or 'long (new entities get the next integer)
;; ecnt: a -> how many entities have a value of a (for "values per entity")
;; disk: #f, or the reader of the snapshot this db value sees (disk.rkt)
(struct db (schema eav ave cnt max-eid max-tx cache views ids ecnt disk))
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
  (db (for/hash ([(k v) schema]) (values k v)) #hash() #hash() #hash() 0 1 (box #f) (box (hasheq)) ids #hash() #f))
(define (db-id-kind d) (db-ids d))

;; ---------------------------------------------------------------- reading

(define (db-on-disk? d) (and (db-disk d) #t))
(define (right-kind? d e) (if (eq? (db-ids d) 'uuidv7) (uuid? e) (exact-integer? e)))

(define (db-entity d e)
  (define r (db-disk d))
  (if r
      (and (eid? e) (right-kind? d e) (r-entity r e))
      (hash-ref (db-eav d) e #f)))
(define (db-values d e a) (hash-keys (hash-ref (or (db-entity d e) #hash()) a #hash())))
(define (db-attrs-of d e) (hash-keys (or (db-entity d e) #hash())))
(define (db-entity-count d)
  (define r (db-disk d))
  (if r (reader-ents r) (hash-count (db-eav d))))
(define (db-attr-count d a)
  (define r (db-disk d))
  (if r (let ([i (attr-info r a)]) (if i (ainfo-cnt i) 0)) (hash-ref (db-cnt d) a 0)))
(define (db-attr-distinct d a)
  (define r (db-disk d))
  (if r (let ([i (attr-info r a)]) (if i (ainfo-distinct i) 0)) (hash-count (hash-ref (db-ave d) a #hash()))))
(define (db-attr-entities d a)
  (define r (db-disk d))
  (if r (let ([i (attr-info r a)]) (if i (ainfo-ecnt i) 0)) (hash-ref (db-ecnt d) a 0)))
(define (db-all-attrs d)
  (define r (db-disk d))
  (if r (hash-keys (reader-attrs r)) (hash-keys (db-ave d))))
;; the entities with value v of a
(define (db-es d a v)
  (define r (db-disk d))
  (if r (r-es r a v) (hash-keys (hash-ref (hash-ref (db-ave d) a #hash()) v #hash()))))
;; (proc e v) for every datom of a
(define (db-for-each-of-attr d a proc)
  (define r (db-disk d))
  (if r
      (r-for-each-attr r a proc)
      (for* ([(v es) (in-hash (hash-ref (db-ave d) a #hash()))] [e (in-hash-keys es)]) (proc e v))))

;; (proc e a v) for each datom from entity lo on (#f: from the first): by
;; entity, and within one entity by attribute and value as the index keeps
;; them; stops when proc gives #f
(define (db-for-each-from d lo proc)
  (define r (db-disk d))
  (cond
    [r (r-for-each-from r lo proc)]
    [else
     (let/ec stop
       (for ([e (in-list (sort (for/list ([e (in-hash-keys (db-eav d))] #:when (or (not lo) (>= e lo))) e) <))])
         (define av (hash-ref (db-eav d) e))
         (for* ([a (in-list (sort-values (hash-keys av)))] [v (in-list (sort-values (hash-keys (hash-ref av a))))])
           (unless (proc e a v) (stop (void))))))]))

(define (db-datoms d)
  (define r (db-disk d))
  (cond
    [r (define acc '())
       (r-for-each-all r (lambda (e a v tx) (set! acc (cons (datom e a v tx #t) acc))))
       (reverse acc)]
    [else (for*/list ([(e av) (db-eav d)] [(a vs) av] [(v tx) vs]) (datom e a v tx #t))]))

;; Every datom [e a v tx] that agrees with the given parts; ANY matches all.
(define (db-match d e a v)
  (cond
    [(db-disk d)
     (define acc '())
     (db-for-each-match d e a v (lambda (e a v) (set! acc (cons (datom e a v 0 #t) acc))))
     (reverse acc)]
    [else (db-match/mem d e a v)]))

(define (db-match/mem d e a v)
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
  (define r (db-disk d))
  (cond
    [(and r (not (ANY? e)))
     (define av (db-entity d e))
     (when av
       (cond
         [(not (ANY? a))
          (define vs (hash-ref av a #f))
          (when vs
            (if (ANY? v)
                (for ([v (in-hash-keys vs)]) (proc e a v))
                (when (hash-has-key? vs v) (proc e a v))))]
         [else (for* ([(a vs) (in-hash av)] [v2 (in-hash-keys vs)] #:when (or (ANY? v) (equal? v v2)))
                 (proc e a v2))]))]
    [(and r (not (ANY? a)))
     (if (ANY? v)
         (r-for-each-attr r a (lambda (e v) (proc e a v)))
         (for ([e (in-list (r-es r a v))]) (proc e a v)))]
    [(and r (not (ANY? v))) (r-for-each-value r v (lambda (e a) (proc e a v)))]
    [r (r-for-each-all r (lambda (e a v tx) (proc e a v)))]
    [else (db-for-each-match/mem d e a v proc)]))

(define (db-for-each-match/mem d e a v proc)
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
(define (db-total-datoms d)
  (define r (db-disk d))
  (if r
      (for/sum ([(a i) (in-hash (reader-attrs r))]) (ainfo-cnt i))
      (for/sum ([(a n) (db-cnt d)]) n)))

;; how many entities have value v of a (on disk, counted up to a cap)
(define ESTIMATE-CAP 100000)
(define (db-count-av d a v)
  (define r (db-disk d))
  (if r (r-count-av r a v ESTIMATE-CAP) (hash-count (hash-ref (hash-ref (db-ave d) a #hash()) v #hash()))))

(define (db-estimate d e a v)
  (define total (max 1 (db-total-datoms d)))
  (define ents (max 1 (db-entity-count d)))
  (define (known? x) (not (or (ANY? x) (eq? x 'bound))))
  (cond
    [(known? a)
     (define n (db-attr-count d a))
     (define per-e (if (zero? n) 0 (/ n (max 1 (db-attr-distinct d a)))))
     (cond
       [(and (known? e) (known? v)) (if (member v (db-values d e a)) 1 0)]
       [(known? e) (length (db-values d e a))]
       [(known? v) (db-count-av d a v)]
       [(and (eq? e 'bound) (eq? v 'bound)) (min 1 n)]
       [(eq? e 'bound) (if (zero? n) 0 (max 1 (/ n (max 1 (let ([k (db-attr-entities d a)]) (if (zero? k) 1 k))))))]
       [(eq? v 'bound) (if (zero? n) 0 (max 1 per-e))]
       [else n])]
    [(known? e) (for/sum ([(a vs) (or (db-entity d e) #hash())]) (hash-count vs))]
    [(eq? e 'bound) (/ total ents)]
    [(known? v) (for/sum ([a (db-all-attrs d)]) (db-count-av d a v))]
    [else total]))

;; An entity id from an id, a lookup ref [attr value], or a :db/ident keyword.
(define (resolve-eid d x)
  (cond
    [(eid? x) x]
    [(and (vector? x) (= (vector-length x) 2) (keyword? (vector-ref x 0)))
     (define a (vector-ref x 0))
     (unless (attr-unique d a)
       (error 'khana "Lookup ref attribute should be marked as :db/unique: ~a" (edn->string x)))
     (define es (db-es d a (vector-ref x 1)))
     (if (null? es) #f (car es))]
    [(keyword? x)
     (define es (db-es d (kw "db/ident") x))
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
  (define r (db-disk d))
  (if r
      (r-range-for-each r a lo hi desc? proc)
      (view-for-range (attr-view d a) lo hi desc? (lambda (v e) (proc e v)))))
(define (db-range-count d a lo hi)
  (define r (db-disk d))
  (if r
      (r-range-count r a lo hi)
      (view-count-range (attr-view d a) lo hi)))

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

;; The state a transact works on: the memory db (as raw-add / raw-retract make
;; new values of it), or, on disk, the snapshot with the entities it touches
;; loaded and changed in memory (an overlay), written back as one redb
;; transaction at the end.
(struct work (values attrs es add! retract! finish fresh!))

(define (memory-work d)
  (define cur d)
  (work (lambda (e a) (db-values cur e a))
        (lambda (e) (db-attrs-of cur e))
        (lambda (a v) (db-es cur a v))
        (lambda (e a v tx) (define-values (d2 dm) (raw-add cur e a v tx)) (set! cur d2) dm)
        (lambda (e a v tx) (define-values (d2 dm) (raw-retract cur e a v tx)) (set! cur d2) dm)
        (lambda (max-tx max-eid seq durable?)
          (struct-copy db cur [max-tx max-tx] [max-eid (max max-eid (db-max-eid cur))]))
        void))

(define (transact d tx-data #:seq [seq #f] #:durable? [durable? #f])
  (define r (db-disk d))
  (cond
    [r
     ;; one writer at a time per file, and the head is checked under that lock,
     ;; so two transacts on the same db cannot both pass and both commit
     (call-with-semaphore (kstore-lock (reader-ks r))
       (lambda () (check-head d) (transact* d tx-data seq durable?)))]
    [else (transact* d tx-data seq durable?)]))

(define (transact* d tx-data seq durable?)
  (define-values (ops order) (expand d tx-data))
  (define tx (db-max-tx d))
  (define w (if (db-disk d) (disk-work d) (memory-work d)))
  (define (w-values e a) ((work-values w) e a))
  (define (w-es a v) ((work-es w) a v))
  ;; 1. tempids: upsert through unique identity attributes, then new ids
  (define tempids (make-hash))
  (for ([o ops] #:when (and (eq? (car o) 'add) (tempid? (cadr o))))
    (match-define (list _ e a v) o)
    (when (and (eq? (attr-unique d a) 'identity) (not (hash-has-key? tempids e)))
      (define v* (if (and (attr-ref? d a) (not (tempid? v))) (resolve-eid d v) v))
      (define found (w-es a v*))
      (unless (null? found) (hash-set! tempids e (car found)))))
  (define next-eid (db-max-eid d))
  (define (eid-of x)
    (cond [(tempid? x)
           (hash-ref tempids x
                     (lambda ()
                       (define id (if (eq? (db-ids d) 'uuidv7)
                                      (uuidv7)
                                      (begin (set! next-eid (add1 next-eid)) next-eid)))
                       ((work-fresh! w) id)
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
  (define (log! dm) (when dm (set! report (cons dm report))))
  (define (add! e a v)
    (define holder (and (attr-unique d a) (for/first ([e2 (in-list (w-es a v))] #:unless (equal? e2 e)) e2)))
    (when holder
      (raise (exn:fail:khana-unique
              (format "transact: Unique constraint violation: ~a ~a" (edn->string a) (edn->string v))
              (current-continuation-marks) e a v holder)))
    (unless (attr-many? d a)
      (for ([old (w-values e a)] #:unless (equal? old v))
        (log! ((work-retract! w) e a old tx))))
    (log! ((work-add! w) e a v tx))
    (set-add! touched e))
  (define (retract! e a v)
    (log! ((work-retract! w) e a v tx))
    (set-add! touched e))
  (define ref-attrs (for/list ([(a p) (db-schema d)] #:when (attr-ref? d a)) a))
  (define (retract-entity! e)
    (for* ([a ((work-attrs w) e)] [v (w-values e a)])
      (retract! e a v)
      (when (and (attr-component? d a) (eid? v)) (retract-entity! v)))
    ;; and every ref that points at it
    (for* ([a ref-attrs] [e2 (w-es a e)])
      (retract! e2 a e)))
  (for ([o ops])
    (case (car o)
      [(add retract)
       (match-define (list op e0 a v0) o)
       (define e (eid-of e0))
       (define v (if (and (attr-ref? d a) (or (tempid? v0) (lookup-ref? v0) (keyword? v0) (eid? v0)))
                     (eid-of v0)
                     v0))
       (if (eq? op 'add) (add! e a v) (retract! e a v))]
      [(retract-attr)
       (define e (eid-of (cadr o)))
       (for ([v (w-values e (caddr o))]) (retract! e (caddr o) v))]
      [(retract-entity) (retract-entity! (eid-of (cadr o)))]))
  ;; 3. composite tuples (:db/tupleAttrs) follow their parts
  (define tuple-attrs
    (for/list ([(a p) (db-schema d)] #:when (attr-tuple-attrs d a)) a))
  (for* ([e touched] [ta tuple-attrs])
    (define parts (for/list ([c (attr-tuple-attrs d ta)])
                    (define vs (w-values e c))
                    (if (null? vs) nil (car vs))))
    (define now (w-values e ta))
    (cond
      [(andmap nil? parts) (for ([v now]) (retract! e ta v))]
      [else
       (define t (apply edn-vector parts))
       (unless (equal? now (list t)) (add! e ta t))]))
  (define d-after ((work-finish w) (add1 tx) (max next-eid (db-max-eid d)) seq durable?))
  (tx-report d d-after (reverse report)
             (for/hash ([(k v) tempids] #:unless (auto-tempid? k)) (values k v))))

;; a value of a unique attribute that another entity (holder) has already
(struct exn:fail:khana-unique exn:fail (e a v holder) #:transparent)

;; ---------------------------------------------------------------- on disk

(define (check-head d)
  (define r (db-disk d))
  (define ks (reader-ks r))
  (when (kstore-closed? ks) (error 'transact "the khana at ~a is closed" (kstore-path ks)))
  (when (eq? (kstore-head ks) 'view)
    (error 'transact "this db of ~a only reads: it is a view (db-view), and the place that opened the file writes"
           (kstore-path ks)))
  (unless (= (db-max-tx d) (kstore-head ks))
    (error 'transact "this db is not the newest of ~a: a khana on disk only moves forward"
           (kstore-path ks))))

;; The overlay of one transact: each entity it touches, loaded whole and
;; changed here; (a . v) -> the loaded entities that have it.
(define (disk-work d)
  (define r (db-disk d))
  (define kind (db-ids d))
  (define ents (make-hash))             ; e -> entity now (hasheq a -> hash v -> tx)
  (define orig (make-hash))             ; e -> entity as it was
  (define ov (make-hash))               ; (cons a v) -> mutable set of loaded e
  (define max-eid (db-max-eid d))
  (define (ov-add! a v e) (set-add! (hash-ref! ov (cons a v) mutable-set) e))
  (define (ov-remove! a v e) (define st (hash-ref ov (cons a v) #f)) (when st (set-remove! st e)))
  ;; an id made in this transact has nothing on disk
  (define (fresh! e) (hash-set! ents e (hasheq)) (hash-set! orig e (hasheq)))
  (define (load! e)
    (or (hash-ref ents e #f)
        (let ([ent (or (and (right-kind? d e) (r-entity r e)) (hasheq))])
          (hash-set! ents e ent)
          (hash-set! orig e ent)
          (for* ([(a vs) (in-hash ent)] [v (in-hash-keys vs)]) (ov-add! a v e))
          ent)))
  (define (es a v)
    (append (for/list ([e (in-list (r-es r a v))] #:unless (hash-has-key? ents e)) e)
            (let ([st (hash-ref ov (cons a v) #f)]) (if st (set->list st) '()))))
  (define (add! e a v tx)
    (define ent (load! e))
    (define vs (hash-ref ent a #hash()))
    (cond
      [(hash-has-key? vs v) #f]
      [else
       (check-kind d e)
       (hash-set! ents e (hash-set ent a (hash-set vs v tx)))
       (ov-add! a v e)
       (when (exact-integer? e) (set! max-eid (max max-eid e)))
       (datom e a v tx #t)]))
  (define (retract! e a v tx)
    (define ent (load! e))
    (define vs (hash-ref ent a #hash()))
    (cond
      [(not (hash-has-key? vs v)) #f]
      [else
       (define vs2 (hash-remove vs v))
       (hash-set! ents e (if (zero? (hash-count vs2)) (hash-remove ent a) (hash-set ent a vs2)))
       (ov-remove! a v e)
       (datom e a v tx #f)]))
  (define (finish max-tx next-eid seq durable?)
    (commit-overlay d r ents orig ov max-tx (max next-eid max-eid) seq durable?))
  (work (lambda (e a) (hash-keys (hash-ref (load! e) a #hash())))
        (lambda (e) (hash-keys (load! e)))
        es add! retract! finish fresh!))

;; Write what the overlay changed, with the counts, as one redb transaction;
;; the db after it reads a new snapshot.
(define (commit-overlay d r ents orig ov max-tx max-eid seq durable?)
  (define kind (db-ids d))
  (define ks (reader-ks r))
  (define attrs (reader-attrs r))
  (define ids (reader-ids r))
  (define next-id (add1 (for/fold ([m 0]) ([(a i) (in-hash attrs)]) (max m (ainfo-id i)))))
  (define (id-of! a)
    (define i (hash-ref attrs a #f))
    (cond [i (ainfo-id i)]
          [else (define id next-id)
                (set! next-id (add1 next-id))
                (set! attrs (hash-set attrs a (ainfo id 0 0 0)))
                (set! ids (hash-set ids id a))
                id]))
  (define ops '())
  (define (op! o) (set! ops (cons o ops)))
  (define dcnt (make-hasheq))           ; a -> change in datoms
  (define decnt (make-hasheq))          ; a -> change in entities with a
  (define touched-av (make-hash))       ; (cons a v) -> #t
  (define dents 0)
  (for ([(e now) (in-hash ents)])
    (define before (hash-ref orig e))
    (unless (eq? now before)
      (define eb (eid->bytes e kind))
      (for ([a (remove-duplicates (append (hash-keys before) (hash-keys now)) eq?)])
        (define bvs (hash-ref before a #hash()))
        (define nvs (hash-ref now a #hash()))
        (unless (eq? bvs nvs)
          (define ib (u32 (id-of! a)))
          (for ([v (in-hash-keys bvs)] #:unless (hash-has-key? nvs v))
            (define vb (value->bytes v))
            (op! (list 'del "eav" (bytes-append eb ib vb)))
            (op! (list 'del "ave" (bytes-append ib vb eb)))
            (hash-update! dcnt a sub1 0)
            (hash-set! touched-av (cons a v) #t))
          (for ([(v tx) (in-hash nvs)] #:unless (hash-has-key? bvs v))
            (define vb (value->bytes v))
            (define txb (u64 tx))
            (op! (list 'put "eav" (bytes-append eb ib vb) txb))
            (op! (list 'put "ave" (bytes-append ib vb eb) txb))
            (hash-update! dcnt a add1 0)
            (hash-set! touched-av (cons a v) #t))
          (define had? (positive? (hash-count bvs)))
          (define has? (positive? (hash-count nvs)))
          (unless (eq? had? has?) (hash-update! decnt a (if has? add1 sub1) 0))))
      (define was? (positive? (hash-count before)))
      (define is? (positive? (hash-count now)))
      (unless (eq? was? is?) (set! dents (+ dents (if is? 1 -1))))))
  ;; distinct values: did (a v) exist before, does it now?
  (define ddist (make-hasheq))
  (define loaded (hash-count ents))
  (define orig-av (make-hash))          ; (cons a v) that a loaded entity had
  (for* ([(e ent) (in-hash orig)] [(a vs) (in-hash ent)] [v (in-hash-keys vs)])
    (hash-set! orig-av (cons a v) #t))
  ;; what the loaded entities say first; the disk (one call for all) only when they cannot tell
  (define avs (hash-keys touched-av))
  (define ask (for/list ([av (in-list avs)] #:unless (hash-has-key? orig-av av)) av))
  (define on-disk (for/hash ([av (in-list ask)] [x (in-list (r-exists-many r ask))]) (values av x)))
  (for ([av (in-list avs)])
    (define a (car av))
    (define v (cdr av))
    (define before? (or (hash-has-key? orig-av av) (hash-ref on-disk av)))
    (define after? (or (let ([st (hash-ref ov av #f)]) (and st (positive? (set-count st))))
                       (and before?
                            (for/or ([e (in-list (r-es r a v #:limit (add1 loaded)))])
                              (not (hash-has-key? ents e))))))
    (unless (eq? before? after?) (hash-update! ddist a (if after? add1 sub1) 0)))
  (for ([a (remove-duplicates (append (hash-keys dcnt) (hash-keys decnt) (hash-keys ddist)) eq?)])
    (define i (hash-ref attrs a))
    (define i2 (ainfo (ainfo-id i) (+ (ainfo-cnt i) (hash-ref dcnt a 0))
                      (+ (ainfo-ecnt i) (hash-ref decnt a 0)) (+ (ainfo-distinct i) (hash-ref ddist a 0))))
    (set! attrs (hash-set attrs a i2))
    (op! (list 'put "attrs" (string->bytes/utf-8 (keyword->string a))
               (bytes-append (u32 (ainfo-id i2)) (u64 (ainfo-cnt i2)) (u64 (ainfo-ecnt i2)) (u64 (ainfo-distinct i2))))))
  (define ents-now (+ (reader-ents r) dents))
  (op! (list 'put "meta" #"max-tx" (u64 max-tx)))
  (op! (list 'put "meta" #"max-eid" (u64 max-eid)))
  (op! (list 'put "meta" #"ents" (u64 ents-now)))
  (when seq (op! (list 'put "meta" #"seq" (u64 seq))))
  ;; a break between the write and moving the head would leave the old db
  ;; writable over the new data: neither or both
  (parameterize-break #f
    (store-write! (kstore-st ks) (reverse ops) #:durable? durable?)
    (set-kstore-head! ks max-tx))
  (struct-copy db d [max-tx max-tx] [max-eid max-eid] [cache (box #f)]
               [disk (make-reader ks kind #:attrs attrs #:ids ids)]))

;; (open-db path [schema] #:ids) -> the newest db of the khana in that file
;; (made when there is none).  The schema given is laid over the one kept;
;; ids: 'uuidv7 or 'long, kept with the file.
(define (open-db path [schema #hash()] #:ids [ids #f])
  (define ks (open-kstore path))
  (define snap #f)
  (with-handlers ([(lambda (e) #t) (lambda (e) (when snap (snap-close snap)) (close-kstore ks) (raise e))])
    (set! snap (reader-snap (make-reader ks 'uuidv7)))
    (define kept-ids (let ([b (meta-get snap "ids")]) (and b (string->symbol (bytes->string/utf-8 b)))))
    (when (and ids kept-ids (not (eq? ids kept-ids)))
      (error 'open-db "~a keeps ~a ids, not ~a" path kept-ids ids))
    (define kind (or kept-ids ids 'uuidv7))
    (unless (memq kind '(uuidv7 long)) (raise-argument-error 'open-db "'uuidv7 or 'long" kind))
    (define kept-schema (let ([b (meta-get snap "schema")]) (if b (string->edn (bytes->string/utf-8 b)) (hash))))
    (define sch (for/fold ([h kept-schema]) ([(k v) schema]) (hash-set h k v)))
    (define (num k dflt) (let ([b (meta-get snap k)]) (if b (bytes->u64 b) dflt)))
    (define max-tx (num "max-tx" 1))
    (define max-eid (num "max-eid" 0))
    ;; an attribute made unique now must not have a value two entities share
    (define (unique-of h a) (hash-ref (props h a) (kw "db/unique") #f))
    (define newly-unique
      (for/list ([(a p) (in-hash sch)] #:when (and (unique-of sch a) (not (unique-of kept-schema a)))) a))
    (unless (null? newly-unique)
      (define r (make-reader ks kind))
      (dynamic-wind
       void
       (lambda ()
         (for ([a (in-list newly-unique)])
           (define dup (r-first-duplicate r a))
           (when dup
             (error 'open-db "~a cannot be made unique: more than one entity has ~a"
                    (edn->string a) (edn->string (unbox dup))))))
       (lambda () (snap-close (reader-snap r)))))
    (unless (and kept-ids (equal? sch kept-schema))
      (store-write! (kstore-st ks)
                    (list (list 'put "meta" #"ids" (string->bytes/utf-8 (symbol->string kind)))
                          (list 'put "meta" #"schema" (string->bytes/utf-8 (edn->string sch)))
                          (list 'put "meta" #"max-tx" (u64 max-tx)))
                    #:durable? #t))
    (snap-close snap)
    (set-kstore-head! ks max-tx)
    (db sch #hash() #hash() #hash() max-eid max-tx (box #f) (box (hasheq)) kind #hash()
        (make-reader ks kind))))

(define (close-db d)
  (define r (db-disk d))
  (cond [(not r) (void)]
        ;; a view closes only what it holds: the file belongs to the place that opened it
        [(eq? (kstore-head (reader-ks r)) 'view) (snap-close (reader-snap r))]
        [else (close-kstore (reader-ks r))]))

;; ---------------------------------------------------------------- views
;; A view reads a khana that another place opened (open-db there): it is given
;; the store's address (store-address of the opener's store, a number, which
;; crosses between places) and reads the newest commit, never writing.  Several
;; places can each hold one, and read while the opener writes.
;;
;;   opener:  (db-store-address db)          -> n
;;   reader:  (define v (db-view n path))    ; the newest commit now
;;            (db-view-newest v)             ; the same view if nothing was committed since, else a new one
;;            (close-db v)                   ; closes its snapshot, not the file
;;
;; The opener closes the file only after every view of it is closed.

(define (db-store-address d)
  (define r (db-disk d))
  (unless r (raise-argument-error 'db-store-address "a db on disk" d))
  (store-address (kstore-st (reader-ks r))))

(define (db-view addr path)
  (define ks (kstore (store-attach addr) path 'view #f (make-semaphore 1)))
  (define snap (store-snapshot (kstore-st ks)))
  (with-handlers ([(lambda (e) #t) (lambda (e) (snap-close snap) (raise e))])
    (define kind (let ([b (meta-get snap "ids")]) (if b (string->symbol (bytes->string/utf-8 b)) 'uuidv7)))
    (define sch (let ([b (meta-get snap "schema")]) (if b (string->edn (bytes->string/utf-8 b)) (hash))))
    (define (num k dflt) (let ([b (meta-get snap k)]) (if b (bytes->u64 b) dflt)))
    (db sch #hash() #hash() #hash() (num "max-eid" 0) (num "max-tx" 1) (box #f) (box (hasheq)) kind #hash()
        (make-reader ks kind #:snap snap))))

;; the newest commit: v itself when its max-tx is still the newest (head, the
;; opener's, when known; otherwise read from the file), else a fresh view (v
;; is then closed)
(define (db-view-newest v [head #f])
  (define r (db-disk v))
  (define ks (reader-ks r))
  (define now (or head (let* ([snap (store-snapshot (kstore-st ks))]
                              [b (meta-get snap "max-tx")])
                         (snap-close snap)
                         (if b (bytes->u64 b) 1))))
  (cond [(= now (db-max-tx v)) v]
        [else (define v2 (db-view (store-address (kstore-st ks)) (kstore-path ks)))
              (close-db v)
              v2]))

;; the seq given to the last transact that had one (#f: none yet)
(define (db-seq d) (let ([r (db-disk d)]) (and r (reader-seq r))))

;; Let go of the snapshot `old` reads from, once `new`, written over it, has its own (a write
;; that changed nothing hands the same one on). A snapshot keeps redb from using again the pages
;; freed after it, and the finalizer closes it only when the collector gets to it: left to that,
;; the file grows to many times what is in it. `old` is not read again after this.
(define (db-release! old new)
  (define r (db-disk old))
  (when r
    (define s (reader-snap r))
    (define n (db-disk new))
    (unless (and n (eq? s (reader-snap n))) (snap-close s))))

;; make what was written durable now (fsync)
(define (db-sync! d)
  (define r (db-disk d))
  (when r (store-write! (kstore-st (reader-ks r)) '() #:durable? #t)))

;; read and check every record (see store-verify): the number of records.
;; Only the records: this db holds a snapshot, and redb checks its own
;; structure only when none is open (see verify-db-file).
(define (db-verify d)
  (define r (db-disk d))
  (and r (store-verify (kstore-st (reader-ks r)))))

;; read and check a file that is not open: every record, and redb's own check
;; of its structure, which cannot run while a db of the file is open (each db
;; holds a snapshot).  The number of records.  A file that is not there is an
;; error, not an empty khana.  What is checked is the file as redb opens it:
;; when it was not closed cleanly, redb repairs it first, and this checks the
;; repaired file.
(define (verify-db-file path)
  (unless (file-exists? path)
    (raise-argument-error 'verify-db-file "an existing khana file" path))
  (define ks (open-kstore path))
  (dynamic-wind
   void
   (lambda ()
     (define st (kstore-st ks))
     (define n (store-verify st))
     (unless (store-verified-whole? st)
       (error 'verify-db-file "~a: redb could not check its structure" path))
     n)
   (lambda () (close-kstore ks))))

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
          (let ([acc '()])
            (for ([a (db-all-attrs d)] #:when (attr-fulltext? d a))
              (db-for-each-of-attr d a (lambda (e v)
                                         (when (string? v) (set! acc (cons (vector e a v (tokenize v)) acc))))))
            acc))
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
