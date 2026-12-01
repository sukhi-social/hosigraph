#lang racket/base
;; A khana on disk (open-db) answers as the same khana in memory.  Skipped when
;; the Rust library is not built (cargo build --release in store/).
(require rackunit racket/file racket/list racket/set
         "../khana/main.rkt" "../khana/store.rkt" "../khana/redb.rkt"
         (only-in "../khana/vocab/activitypub.rkt" ap-schema ap-rules ap->tx))

(define (K s) (kw s))
(define (fresh name)
  (define p (make-temporary-file (string-append name "-~a.redb")))
  (delete-file p)
  (path->string p))

(define schema
  (hash (K "person/handle") (hash (K "db/unique") (K "db.unique/identity"))
        (K "person/follows") (hash (K "db/valueType") (K "db.type/ref") (K "db/cardinality") (K "db.cardinality/many"))
        (K "person/city") (hash)
        (K "note/by") (hash (K "db/valueType") (K "db.type/ref"))
        (K "note/at") (hash)
        (K "note/tag") (hash (K "db/cardinality") (K "db.cardinality/many"))
        (K "note/text") (hash (K "db/fulltext") #t)
        (K "note/by+at") (hash (K "db/tupleAttrs") (vector (K "note/by") (K "note/at")))))

(define (datoms-of d) (for/set ([x (db-datoms d)]) (list (datom-e x) (datom-a x) (datom-v x))))

(define (same-stats? m d)
  (and (= (db-entity-count m) (db-entity-count d))
       (for/and ([a (hash-keys schema)])
         (and (= (db-attr-count m a) (db-attr-count d a))
              (= (db-attr-distinct m a) (db-attr-distinct d a))
              (= (db-estimate m ANY a 'bound) (db-estimate d ANY a 'bound))))))

(define queries
  (list
   "[:find ?h ?c :where [?p :person/handle ?h] [?p :person/city ?c]]"
   "[:find ?h (count ?n) :where [?n :note/by ?p] [?p :person/handle ?h]]"
   "[:find ?a ?b :where [?x :person/follows ?y] [?x :person/handle ?a] [?y :person/handle ?b]]"
   "[:find ?n ?t :where [?n :note/at ?t] [(>= ?t 20)] [(< ?t 60)]]"
   "[:find ?n ?t :where [?n :note/at ?t] [(> ?t 20)] [(<= ?t 60)]]"
   "[:find ?tag (count ?n) :where [?n :note/tag ?tag]]"
   "[:find ?n :where [?n :note/tag \"t1\"] (not [?n :note/tag \"t2\"])]"
   "[:find ?n ?t :where [?n :note/at ?t] :order-by [?t :desc] :limit 5]"
   "[:find ?k :where [?n :note/by+at ?k]]"
   "[:find ?n ?e :where [?n :note/by ?e]]"
   "[:find ?c :where [_ :person/city ?c]]"
   "[:find (pull ?p [:person/handle {:person/follows [:person/handle]} :note/_by]) :where [?p :person/city \"c1\"]]"))

;; the same random transactions on both; the same answers after each
(define (run-random ids)
  (define path (fresh "random"))
  (define d0 (open-db path schema #:ids ids))
  (define handles (for/list ([i 12]) (format "p~a" i)))
  (define (ref h) (edn-vector (K "person/handle") h))
  (define notes '())
  (define (rnd xs) (list-ref xs (random (length xs))))
  (define (random-tx m)
    (for/list ([_ (add1 (random 6))])
      (case (let ([k (random 9)]) (if (and (eq? ids 'uuidv7) (memv k '(5 6))) 0 k))
        [(0 1) (hash (K "person/handle") (rnd handles) (K "person/city") (format "c~a" (random 3)))]
        [(2) (hash (K "person/handle") (rnd handles) (K "person/follows") (list (ref (rnd handles))))]
        [(3 4)
         (hash (K "note/by") (ref (rnd handles)) (K "note/at") (if (zero? (random 5)) (+ 0.5 (random 80)) (random 80))
               (K "note/tag") (list (format "t~a" (random 4)) (format "t~a" (random 4)))
               (K "note/text") (rnd '("hello world" "good morning" "hello again")))]
        [(5) (let ([ns (for/list ([x (db-datoms m)] #:when (eq? (datom-a x) (K "note/at"))) (datom-e x))])
               (if (null? ns) (hash (K "person/handle") (rnd handles))
                   (vector (K "db/retractEntity") (rnd ns))))]
        [(6) (let ([ns (for/list ([x (db-datoms m)] #:when (eq? (datom-a x) (K "note/tag"))) x)])
               (if (null? ns) (hash (K "person/handle") (rnd handles))
                   (let ([x (rnd ns)]) (vector (K "db/retract") (datom-e x) (K "note/tag") (datom-v x)))))]
        [(7) (vector (K "db/retract") (ref (rnd handles)) (K "person/city"))]
        [else (vector (K "db/retractEntity") (ref (rnd handles)))])))
  (define (ensure-people m)
    ;; lookup refs need the people to be there
    (for/list ([h handles]) (hash (K "person/handle") h)))
  (let loop ([m (empty-db schema #:ids ids)] [d d0] [i 0])
    (cond
      [(< i 40)
       (define tx (if (zero? i) (ensure-people m)
                      (append (if (zero? (modulo i 7)) (ensure-people m) '()) (random-tx m))))
       (define rm (with-handlers ([exn:fail? (lambda (e) (exn-message e))]) (transact m tx)))
       (define rd (with-handlers ([exn:fail? (lambda (e) (exn-message e))]) (transact d tx #:seq i)))
       (check-equal? (string? rd) (string? rm) (format "both refuse or both take tx ~a" i))
       (cond
         [(string? rm) (loop m d (add1 i))]
         [else
          (define m2 (tx-report-db-after rm))
          (define d2 (tx-report-db-after rd))
          (when (eq? ids 'long) (check-equal? (tx-report-tempids rd) (tx-report-tempids rm)))
          (when (eq? ids 'long) (check-equal? (datoms-of d2) (datoms-of m2) (format "datoms after tx ~a" i)))
          (check-true (same-stats? m2 d2) (format "counts after tx ~a" i))
          (when (eq? ids 'long)
            (for ([qq queries])
              (check-equal? (q qq d2) (q qq m2) (format "~s after tx ~a" qq i)))
            (check-equal? (fulltext-search d2 "hello") (fulltext-search m2 "hello")))
          (check-equal? (db-seq d2) i)
          (loop m2 d2 (add1 i))])]
      [else
       (close-db d)
       ;; and again from the file
       (define d3 (open-db path))
       (check-equal? (db-id-kind d3) ids)
       (check-equal? (db-schema d3) schema)
       (when (eq? ids 'long)
         (check-equal? (datoms-of d3) (datoms-of m))
         (for ([qq queries]) (check-equal? (q qq d3) (q qq m))))
       (check-true (same-stats? m d3))
       (check-true (>= (db-verify d3) (* 2 (length (db-datoms m)))) "every datom is in eav and in ave")
       (close-db d3)
       (check-true (>= (verify-db-file path) (* 2 (length (db-datoms m)))) "closed, redb checks its structure too")
       (delete-file path)])))

(when (store-available?)

  (test-case "random transactions: the same datoms, counts and answers as in memory (long ids)"
    (random-seed 7)
    (run-random 'long))

  (test-case "random transactions with UUIDv7 ids: the same counts"
    (random-seed 8)
    (run-random 'uuidv7))

  (test-case "an old db value keeps what it saw; only the newest one can be written on"
    (define path (fresh "snap"))
    (define d1 (db-with (open-db path schema #:ids 'long) (list (hash (K "person/handle") "a"))))
    (define d2 (db-with d1 (list (hash (K "person/handle") "b"))))
    (check-equal? (q "[:find ?h :where [_ :person/handle ?h]]" d1) (set (vector "a")))
    (check-equal? (q "[:find ?h :where [_ :person/handle ?h]]" d2) (set (vector "a") (vector "b")))
    (check-exn #rx"not the newest" (lambda () (transact d1 (list (hash (K "person/handle") "c")))))
    (close-db d2)
    (check-exn #rx"closed" (lambda () (transact d2 (list (hash (K "person/handle") "c")))))
    (delete-file path))

  (test-case "two threads writing on the same db: one commits, the other is told it is not the newest"
    (define path (fresh "race"))
    (define d0 (open-db path schema #:ids 'long))
    (for ([round 5])
      (define d (db-with d0 (list (hash (K "person/handle") (format "seed~a" round)))))
      (set! d0 d)
      (define results
        (for/list ([i 2])
          (define ch (make-channel))
          (thread (lambda ()
                    (channel-put ch (with-handlers ([exn:fail? exn-message])
                                      (transact d (for/list ([j 3000]) (hash (K "person/handle") (format "r~a-t~a-~a" round i j))))))))
          ch))
      (define got (map channel-get results))
      (define oks (filter tx-report? got))
      (check-equal? (length oks) 1)
      (check-true (for/and ([g got] #:unless (tx-report? g)) (regexp-match? #rx"not the newest" g)))
      (set! d0 (tx-report-db-after (car oks))))
    (check-equal? (set-count (q "[:find ?h :where [_ :person/handle ?h]]" d0)) (* 5 3001))
    (close-db d0)
    (delete-file path))

  (test-case "an attribute is made unique on reopening only when no two entities share a value"
    (define path (fresh "unique"))
    (define d (db-with (open-db path schema #:ids 'long)
                       (list (hash (K "person/handle") "a" (K "person/city") "Kyoto")
                             (hash (K "person/handle") "b" (K "person/city") "Osaka")
                             (hash (K "person/handle") "c" (K "person/city") "Kyoto"))))
    (close-db d)
    (define city-unique (hash-set schema (K "person/city") (hash (K "db/unique") (K "db.unique/value"))))
    (check-exn #rx":person/city cannot be made unique: more than one entity has \"Kyoto\""
               (lambda () (open-db path city-unique)))
    ;; #f is a value too
    (close-db (db-with (open-db path) (list (hash (K "person/handle") "f1" (K "note/at") #f)
                                            (hash (K "person/handle") "f2" (K "note/at") #f))))
    (check-exn #rx":note/at cannot be made unique: more than one entity has false"
               (lambda () (open-db path (hash-set schema (K "note/at") (hash (K "db/unique") (K "db.unique/value"))))))
    (check-exn #rx"an existing khana file" (lambda () (verify-db-file (string-append path ".missing"))))
    ;; nothing was kept from the refused schema
    (define d2 (open-db path))
    (check-equal? (db-schema d2) schema)
    (define d3 (db-with d2 (list (vector (K "db/retract") (vector (K "person/handle") "c") (K "person/city") "Kyoto"))))
    (close-db d3)
    (define d4 (open-db path city-unique))
    (check-equal? (db-schema d4) city-unique)
    (check-exn #rx"Unique constraint" (lambda () (transact d4 (list (hash (K "person/handle") "c" (K "person/city") "Osaka")))))
    (close-db d4)
    (delete-file path))

  (test-case "the ids a file keeps cannot be changed"
    (define path (fresh "ids"))
    (close-db (open-db path schema #:ids 'long))
    (check-exn #rx"keeps long ids" (lambda () (open-db path schema #:ids 'uuidv7)))
    (delete-file path))

  (test-case "ActivityPub on disk: the same timeline as in memory"
    (define path (fresh "ap"))
    (define U "https://a.example/users/")
    (define P "https://www.w3.org/ns/activitystreams#Public")
    (define (actor n) (hasheq 'id (string-append U n) 'type "Person" 'preferredUsername n
                              'followers (string-append U n "/followers")))
    (define (note id by at #:to [to (list P)])
      (hasheq 'id (string-append id "/act") 'type "Create" 'actor by
              'object (hasheq 'id id 'type "Note" 'attributedTo by 'content id 'to to
                              'published (format "2026-12-01T09:0~a:00Z" at))))
    (define acts
      (list (actor "alice") (actor "bob")
            (hasheq 'id "f1" 'type "Follow" 'actor (string-append U "alice") 'object (string-append U "bob"))
            (hasheq 'type "Accept" 'object "f1")
            (note "n1" (string-append U "bob") 1)
            (note "n2" (string-append U "bob") 2 #:to (list (string-append U "bob/followers")))
            (note "n3" (string-append U "alice") 3)
            (hasheq 'id "l1" 'type "Like" 'actor (string-append U "alice") 'object "n1")))
    (define d (for/fold ([d (open-db path ap-schema)]) ([a acts]) (db-with d (ap->tx d a))))
    (define m (for/fold ([m (empty-db ap-schema)]) ([a acts]) (db-with m (ap->tx m a))))
    (define timeline
      "[:find ?id ?t :in $ % ?me :where [?a :ap/id ?me] (follows ?a ?b) [?n :ap/attributedTo ?b] (visible ?n ?a) [?n :ap/id ?id] [?n :ap/published ?t] :order-by [?t :desc]]")
    (define public "[:find ?id :in $ % :where (public ?n) [?n :ap/id ?id]]")
    (check-equal? (q timeline d ap-rules (string-append U "alice")) (q timeline m ap-rules (string-append U "alice")))
    (check-equal? (q timeline d ap-rules (string-append U "alice")) '(#("n2" 1796115720000) #("n1" 1796115660000)))
    (check-equal? (q public d ap-rules) (q public m ap-rules))
    (check-equal? (q public d ap-rules) (set (vector "n1") (vector "n3")))
    (close-db d)
    (delete-file path))

  (test-case "a damaged file is caught by a query, not answered"
    (define path (fresh "damage"))
    (define marker "KHANA-MARKER-VALUE-0123456789")
    (define d (db-with (open-db path schema #:ids 'long)
                       (cons (hash (K "person/handle") "x" (K "person/city") marker)
                             (for/list ([i 200]) (hash (K "person/handle") (format "h~a" i) (K "person/city") "c")))))
    (db-sync! d)
    (close-db d)
    (define bs (file->bytes path))
    (define m (string->bytes/utf-8 marker))
    (define ats (for/list ([i (in-range (- (bytes-length bs) (bytes-length m)))]
                           #:when (equal? (subbytes bs i (+ i (bytes-length m))) m))
                  i))
    (check-true (pair? ats))
    (call-with-output-file path #:exists 'update
      (lambda (o) (for ([at ats]) (file-position o (+ at 3)) (write-bytes #"#" o))))
    (define d2 (open-db path))
    (check-exn (lambda (e) (and (exn:khana-store? e) (eq? (exn:khana-store-kind e) 'corrupted)))
               (lambda () (q "[:find ?c :where [_ :person/city ?c]]" d2)))
    (close-db d2)
    (delete-file path)))
