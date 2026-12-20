#lang racket/base
;; hosigraph's reads through the reader places (khana-op-async): each answers
;; as khana-op does, from the newest commit when it starts; writes are
;; refused there; the readers are one pool for the process, started at the
;; first async read, shared by every khana.
(require rackunit racket/file racket/place racket/string racket/list
         "../khana/embed.rkt" "../khana/main.rkt" "../khana/redb.rkt")

(define (fresh name)
  (define p (make-temporary-file (string-append name "-~a.redb")))
  (delete-file p)
  (path->bytes p))
(define (edn-of b) (string->edn (bytes->string/utf-8 b)))
(define (ok b)
  (define v (edn-of b))
  (check-equal? (vector-ref v 0) (kw "ok") (bytes->string/utf-8 b))
  (vector-ref v 1))
(define (err b)
  (define v (edn-of b))
  (check-equal? (vector-ref v 0) (kw "error") (bytes->string/utf-8 b))
  (vector-ref v 1))
(define (B s) (string->bytes/utf-8 s))

(define schema
  (B (string-append
      "{:hosi.meta/folded-seq {:db/valueType :db.type/long}"
      " :name {:db/valueType :db.type/string :db/unique :db.unique/identity}"
      " :at {:db/valueType :db.type/long}"
      " :room {:db/valueType :db.type/string}"
      " :room+at {:db/tupleAttrs [:room :at]}}")))

(define (write! h from to)
  (ok (khana-op h (B (string-append
                      "{:op :transact :ops ["
                      (string-join (for/list ([i (in-range from to)])
                                     (format "[:db/add ~a :name \"n~a\"] [:db/add ~a :at ~a] [:db/add ~a :room \"~a\"]"
                                             (+ 100 i) i (+ 100 i) (* 10 (modulo i 3)) (+ 100 i) (if (even? i) "a" "b")))
                                   " ")
                      "]}")))))

(define reads
  '("{:op :entity :e 100}" "{:op :entities :es [101 999 101]}" "{:op :entity-and-count :e 103}" "{:op :count}"
    "{:op :datoms}" "{:op :page :lo nil :n 7}" "{:op :page :lo 104 :n 3}"
    "{:op :highest :a :at :cur nil :n 4}" "{:op :highest-in :a :room+at :keys [\"a\" \"b\"] :cur nil :n 3}"
    "{:op :lookup :a :name :vs [\"n1\" \"zz\"]}"
    "{:op :query :q \"[:find ?n :in $ ?r :where [?e :room ?r] [?e :name ?n]]\" :in [\"a\"]}"
    "{:op :query-many :qs [[\"[:find (count ?e) . :where [?e :name]]\" []] [\"[:find ?e :where [?e :at 20]]\" []]]}"))

(when (store-available?)
  (test-case "reads through the readers answer as khana-op does, beside the writes"
    (define path (fresh "hosi-async"))
    (define h (ok (khana-open-file path schema #"long" 3)))
    (define-values (mine theirs) (place-channel))
    (define (async req tag) (check-equal? (ok (khana-op-async h (B req) theirs tag)) tag))
    (define (answers n) (for/hash ([_ n]) (define m (place-channel-get mine)) (values (car m) (cdr m))))
    (write! h 0 6)
    ;; every read, many times at once: each answer is khana-op's
    (define expected (for/list ([r reads]) (khana-op h (B r))))
    (for ([round 5]) (for ([r reads] [i (in-naturals)]) (async r (+ (* round 100) i))))
    (define got (answers (* 5 (length reads))))
    (for* ([round 5] [(r i) (in-indexed reads)])
      (check-equal? (edn-of (hash-ref got (+ (* round 100) i))) (edn-of (list-ref expected i)) r))
    ;; a read asked after a write sees it
    (for ([k (in-range 6 30)])
      (write! h k (add1 k))
      (async "{:op :count}" k)
      (check-equal? (ok (cdr (place-channel-get mine))) (* 4 (add1 k)) (format "after write ~a" k)))
    ;; writes are khana-op's; a bad request is an answer, and the readers go on
    (check-regexp-match #rx"write" (err (khana-op-async h #"{:op :transact :ops []}" theirs 1)))
    (check-regexp-match #rx"map with :op" (err (khana-op-async h #"[1]" theirs 1)))
    (async "{:op :nonsense}" 2)
    (check-regexp-match #rx"not a read" (err (cdr (place-channel-get mine))))
    (async "{:op :count}" 3)
    (check-equal? (ok (cdr (place-channel-get mine))) 120)
    (ok (khana-close h))
    (delete-file (bytes->path path)))

  (test-case "a khana never read through the readers closes at once"
    (define path (fresh "hosi-lazy"))
    (define h (ok (khana-open-file path schema #"long" 4)))
    (write! h 0 3)
    (define t0 (current-inexact-milliseconds))
    (ok (khana-close h))
    (check-true (< (- (current-inexact-milliseconds) t0) 150) "no places to wait for")
    (delete-file (bytes->path path)))

  (test-case "khanas share the pool: reads of each answer from its own file, and one closed leaves the others"
    (define ks (for/list ([k 6]) (define path (fresh (format "hosi-pool~a" k)))
                 (cons path (ok (khana-open-file path schema #"long" 2)))))
    (define-values (mine theirs) (place-channel))
    ;; khana k holds k+1 entities, so a count says whose file was read
    (for ([pk ks] [k (in-naturals)]) (write! (cdr pk) 0 (add1 k)))
    (for* ([round 10] [(pk k) (in-indexed ks)])
      (ok (khana-op-async (cdr pk) #"{:op :count}" theirs (+ (* 100 round) k))))
    (define got (for/hash ([_ 60]) (define m (place-channel-get mine)) (values (car m) (cdr m))))
    (for* ([round 10] [k 6])
      (check-equal? (ok (hash-ref got (+ (* 100 round) k))) (* 4 (add1 k)) (format "khana ~a, round ~a" k round)))
    ;; close half, while the others are being read; the others go on
    (for ([pk ks] [k (in-naturals)])
      (ok (khana-op-async (cdr pk) #"{:op :count}" theirs k))
      (when (even? k) (ok (khana-close (cdr pk)))))
    (for ([_ 6]) (place-channel-get mine))
    (for ([pk ks] [k (in-naturals)])
      (if (even? k)
          (check-regexp-match #rx"no khana" (err (khana-op-async (cdr pk) #"{:op :count}" theirs 0)))
          (begin (ok (khana-op-async (cdr pk) #"{:op :count}" theirs k))
                 (check-equal? (ok (cdr (place-channel-get mine))) (* 4 (add1 k))))))
    (for ([pk ks] [k (in-naturals)])
      (when (odd? k) (ok (khana-close (cdr pk))))
      (delete-file (bytes->path (car pk)))))

  (test-case "a khana with no readers says so"
    (define path (fresh "hosi-none"))
    (define h (ok (khana-open-file path schema #"long" 0)))
    (define-values (mine theirs) (place-channel))
    (check-regexp-match #rx"no readers" (err (khana-op-async h #"{:op :count}" theirs 1)))
    (ok (khana-close h))
    (delete-file (bytes->path path))))
