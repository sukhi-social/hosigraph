#lang racket/base
;; A khana on disk: EAV and AVE in redb (redb.rkt), keys in the order of
;; value-compare (codec.rkt).  What the memory store keeps in hashes, this
;; reads from a snapshot; nothing has to fit in RAM but the attributes.
;;
;; Tables (keys and values are bytes; checked on every read by ../store):
;;
;;   eav    [e][attr u32][value]    -> tx u64
;;   ave    [attr u32][value][e]    -> tx u64
;;   attrs  attribute keyword text  -> [id u32][datoms u64][entities u64][distinct values u64]
;;   meta   "ids" "schema" "max-eid" "max-tx" "ents" "seq"
;;
;; e is 16 bytes (UUIDs) or 8 (longs); an attribute is its number in attrs.
;;
;; A `reader` is one snapshot with what was read from it kept in small caches
;; that are thrown away when they grow; a db value holds one, and old db
;; values keep reading what they saw.
(require racket/list "redb.rkt" "codec.rkt" "edn.rkt")

(provide (struct-out kstore) (struct-out reader) (struct-out ainfo)
         open-kstore close-kstore make-reader
         attr-info attr-of-id
         r-entity r-es r-has? r-count-av r-for-each-attr r-for-each-from r-first-duplicate r-for-each-value r-for-each-all
         r-range-for-each r-range-count
         ave-prefix eav-key ave-key u64 bytes->u64 u32 meta-get r-exists-many)

;; one open file; head: the max-tx of the newest db, the only one that may be written on
;; lock: held by a transact from its head check through its commit
(struct kstore (st path [head #:mutable] [closed? #:mutable] lock))

;; attrs: hasheq kw -> ainfo; ids: hasheqv id -> kw
(struct ainfo (id cnt ecnt distinct) #:transparent)
(struct reader (ks snap kind attrs ids ents seq ecache acache ncache))

(define (u64 n) (integer->integer-bytes n 8 #f #t))
(define (u32 n) (integer->integer-bytes n 4 #f #t))
(define (bytes->u64 b [i 0]) (integer-bytes->integer b #f #t i (+ i 8)))
(define (bytes->u32 b [i 0]) (integer-bytes->integer b #f #t i (+ i 4)))

(define (open-kstore path)
  (define st (store-open path))
  (kstore st path 0 #f (make-semaphore 1)))

(define (close-kstore ks)
  (unless (kstore-closed? ks)
    (set-kstore-closed?! ks #t)
    (store-close (kstore-st ks))))

(define (meta-get snap k) (snap-get snap "meta" (if (string? k) (string->bytes/utf-8 k) k)))

;; every attribute's info, from a snapshot
(define (read-attrs snap)
  (for/fold ([attrs (hasheq)] [ids (hasheqv)]) ([kv (in-list (snap-range snap "attrs" #f #f #:limit 1000000))])
    (define a (string->keyword (bytes->string/utf-8 (car kv))))
    (define b (cdr kv))
    (define info (ainfo (bytes->u32 b 0) (bytes->u64 b 4) (bytes->u64 b 12) (bytes->u64 b 20)))
    (values (hash-set attrs a info) (hash-set ids (ainfo-id info) a))))

(define (make-reader ks kind #:attrs [attrs #f] #:ids [ids #f] #:snap [snap0 #f])
  (define snap (or snap0 (store-snapshot (kstore-st ks))))
  (define-values (as is) (if attrs (values attrs ids) (read-attrs snap)))
  (define (num k) (let ([b (meta-get snap k)]) (if b (bytes->u64 b) 0)))
  (define seq (meta-get snap "seq"))
  (reader ks snap kind as is (num "ents") (and seq (bytes->u64 seq)) (make-hash) (make-hash) (make-hash)))

(define (attr-info r a) (hash-ref (reader-attrs r) a #f))
(define (attr-of-id r id) (hash-ref (reader-ids r) id))

;; ---------------------------------------------------------------- keys

(define (ave-prefix id v)
  (define out (open-output-bytes))
  (write-bytes (u32 id) out)
  (when v (write-value v out))
  (get-output-bytes out))
;; ((a . v) ...) -> list of booleans: does some entity have v of a, in this snapshot
(define (r-exists-many r avs)
  (define known (for/list ([av (in-list avs)]) (attr-info r (car av))))
  (define asked (for/list ([av (in-list avs)] [i (in-list known)] #:when i) (ave-prefix (ainfo-id i) (cdr av))))
  (define found (if (null? asked) '() (snap-exists (reader-snap r) "ave" asked)))
  (let loop ([ks known] [fs found])
    (cond [(null? ks) '()]
          [(car ks) (cons (car fs) (loop (cdr ks) (cdr fs)))]
          [else (cons #f (loop (cdr ks) fs))])))

(define (ave-key id v e kind)
  (define out (open-output-bytes))
  (write-bytes (u32 id) out) (write-value v out) (write-eid e kind out)
  (get-output-bytes out))
(define (eav-key e id v kind)
  (define out (open-output-bytes))
  (write-eid e kind out) (write-bytes (u32 id) out) (write-value v out)
  (get-output-bytes out))

;; ---------------------------------------------------------------- scans
;; Every record lo <= key < hi, in order or reversed, a chunk at a time; (proc
;; buf ks ke vs) for each record gives #f to stop (vs: where its value, the tx, starts).

(define (scan r table lo hi desc? proc)
  (define snap (reader-snap r))
  (let loop ([lo lo] [hi hi] [chunk 64])
    (define last #f)
    (define stopped? #f)
    (define n
      (snap-range-each snap table lo hi #:reverse? desc? #:limit chunk
                       (lambda (b ks ke vs ve)
                         (unless stopped?
                           (set! last (subbytes b ks ke))
                           (unless (proc b ks ke vs) (set! stopped? #t))))))
    (when (and (not stopped?) (= n chunk))
      (define next (min 8192 (* chunk 4)))
      (if desc?
          (loop lo last next)
          (loop (bytes-append last #"\0") hi next)))))

(define (cache-put! h k v)
  (when (> (hash-count h) 100000) (hash-clear! h))
  (hash-set! h k v))

;; ---------------------------------------------------------------- entities

;; all of e: hasheq attr -> hash value -> tx (the shape of the memory store), or #f
(define (r-entity r e)
  (define c (reader-ecache r))
  (define hit (hash-ref c e 'none))
  (cond
    [(not (eq? hit 'none)) hit]
    [else
     (define kind (reader-kind r))
     (define p (eid->bytes e kind))
     (define w (eid-width kind))
     (define ent
       (let ([acc (hasheq)])
         (scan r "eav" p (prefix-end p) #f
               (lambda (b ks ke vs)
                 (define a (attr-of-id r (integer-bytes->integer b #f #t (+ ks w) (+ ks w 4))))
                 (define-values (v _) (read-value b (+ ks w 4)))
                 (set! acc (hash-set acc a (hash-set (hash-ref acc a #hash()) v (bytes->u64 b vs))))
                 #t))
         (and (positive? (hash-count acc)) acc)))
     (cache-put! c e ent)
     ent]))

(define (r-has? r e a v)
  (define ent (r-entity r e))
  (and ent (hash-has-key? (hash-ref ent a #hash()) v)))

;; the entities with value v of a; at most `limit` (then not cached)
(define (r-es r a v #:limit [limit #f])
  (define info (attr-info r a))
  (cond
    [(not info) '()]
    [else
     (define c (reader-acache r))
     (define k (cons a v))
     (define hit (and (not limit) (hash-ref c k #f)))
     (or hit
         (let ()
           (define kind (reader-kind r))
           (define p (ave-prefix (ainfo-id info) v))
           (define n (bytes-length p))
           (define acc '())
           (define count 0)
           (scan r "ave" p (prefix-end p) #f
                 (lambda (b ks ke vs)
                   (set! acc (cons (read-eid b (+ ks n) kind) acc))
                   (set! count (add1 count))
                   (or (not limit) (< count limit))))
           (define es (reverse acc))
           (when (and (not limit) (<= count 512)) (cache-put! c k es))
           es))]))

(define (r-count-av r a v cap)
  (define info (attr-info r a))
  (cond
    [(not info) 0]
    [else
     (define c (reader-ncache r))
     (define k (vector a v cap))
     (or (hash-ref c k #f)
         (let* ([p (ave-prefix (ainfo-id info) v)]
                [n (snap-count (reader-snap r) "ave" p (prefix-end p) cap)])
           (cache-put! c k n)
           n))]))

;; (proc e v) for every datom of a, in value order
(define (r-for-each-attr r a proc)
  (define info (attr-info r a))
  (when info
    (define kind (reader-kind r))
    (define p (ave-prefix (ainfo-id info) #f))
    (scan r "ave" p (prefix-end p) #f
          (lambda (b ks ke vs)
            (define-values (v j) (read-value b (+ ks 4)))
            (proc (read-eid b j kind) v)
            #t))))

;; a box of the first value of a that two entities have (the value may be
;; #f), or #f when there is none.  The ave keys run by value then entity, so
;; two entities with one value are next to each other.
(define (r-first-duplicate r a)
  (define info (attr-info r a))
  (define kind (reader-kind r))
  (define found #f)
  (when info
    (define p (ave-prefix (ainfo-id info) #f))
    (define prev-e #f)
    (define prev-v #f)
    (scan r "ave" p (prefix-end p) #f
          (lambda (b ks ke vs)
            (define-values (v j) (read-value b (+ ks 4)))
            (define e (read-eid b j kind))
            (cond [(and prev-e (equal? v prev-v) (not (equal? e prev-e))) (set! found (box v)) #f]
                  [else (set! prev-e e) (set! prev-v v) #t]))))
  found)

;; (proc e a) for every datom with value v, whatever its attribute
(define (r-for-each-value r v proc)
  (for ([(a info) (in-hash (reader-attrs r))])
    (for ([e (in-list (r-es r a v))]) (proc e a))))

;; (proc e a v tx) for every datom
(define (r-for-each-all r proc)
  (define kind (reader-kind r))
  (define w (eid-width kind))
  (scan r "eav" #f #f #f
        (lambda (b ks ke vs)
          (define e (read-eid b ks kind))
          (define a (attr-of-id r (integer-bytes->integer b #f #t (+ ks w) (+ ks w 4))))
          (define-values (v _) (read-value b (+ ks w 4)))
          (proc e a v (bytes->u64 b vs))
          #t)))

;; (proc e a v) for every datom from entity lo on (#f: from the first), in the
;; order of the eav keys; stops when proc gives #f
(define (r-for-each-from r lo proc)
  (define kind (reader-kind r))
  (define w (eid-width kind))
  (scan r "eav" (and lo (eid->bytes lo kind)) #f #f
        (lambda (b ks ke vs)
          (define e (read-eid b ks kind))
          (define a (attr-of-id r (integer-bytes->integer b #f #t (+ ks w) (+ ks w 4))))
          (define-values (v _) (read-value b (+ ks w 4)))
          (proc e a v))))

;; ---------------------------------------------------------------- ranges
;; lo / hi: #f, or (cons value inclusive?)

(define (range-keys id lo hi)
  (define p (u32 id))
  (define (at v) (bytes-append p (value-range-prefix v)))
  (values (cond [(not lo) p]
                [(cdr lo) (at (car lo))]
                [else (or (prefix-end (at (car lo))) (prefix-end p))])
          (cond [(not hi) (prefix-end p)]
                [(cdr hi) (or (prefix-end (at (car hi))) (prefix-end p))]
                [else (at (car hi))])))

;; (proc e v) for each datom of a with v inside lo..hi, in value order (or
;; reversed); stops when proc gives #f
(define (r-range-for-each r a lo hi desc? proc)
  (define info (attr-info r a))
  (when info
    (define kind (reader-kind r))
    (define-values (lk hk) (range-keys (ainfo-id info) lo hi))
    (scan r "ave" lk hk desc?
          (lambda (b ks ke vs)
            (define-values (v j) (read-value b (+ ks 4)))
            (proc (read-eid b j kind) v)))))

(define RANGE-COUNT-CAP 250000)
(define (r-range-count r a lo hi)
  (define info (attr-info r a))
  (cond
    [(not info) 0]
    [else
     (define c (reader-ncache r))
     (define k (vector 'range a lo hi))
     (or (hash-ref c k #f)
         (let-values ([(lk hk) (range-keys (ainfo-id info) lo hi)])
           (define n (snap-count (reader-snap r) "ave" lk hk RANGE-COUNT-CAP))
           (cache-put! c k n)
           n))]))
