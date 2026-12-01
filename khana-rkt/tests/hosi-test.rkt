#lang racket/base
;; hosigraph's operations on a khana (khana/hosi.rkt), through the door
;; (khana-op), on disk with long ids, as hosigraph opens it.
(require rackunit racket/file racket/string "../khana/embed.rkt" "../khana/main.rkt" "../khana/redb.rkt")

(define (fresh name)
  (define p (make-temporary-file (string-append name "-~a.redb")))
  (delete-file p)
  (path->bytes p))
(define (ok b)
  (define v (string->edn (bytes->string/utf-8 b)))
  (check-equal? (vector-ref v 0) (kw "ok") (bytes->string/utf-8 b))
  (vector-ref v 1))
(define (err b)
  (define v (string->edn (bytes->string/utf-8 b)))
  (check-equal? (vector-ref v 0) (kw "error") (bytes->string/utf-8 b))
  (vector-ref v 1))
(define (op h s) (khana-op h (string->bytes/utf-8 s)))
(define (K s) (kw s))

(define schema
  (string-append
   "{:hosi.meta/folded-seq {:db/valueType :db.type/long}"
   " :name {:db/valueType :db.type/string :db/unique :db.unique/identity}"
   " :at {:db/valueType :db.type/long}"
   " :room {:db/valueType :db.type/string}"
   " :tag {:db/cardinality :db.cardinality/many}"
   " :room+at {:db/tupleAttrs [:room :at]}}"))

(when (store-available?)
  (test-case "hosigraph's operations"
    (define path (fresh "hosi"))
    (define h (ok (khana-open-file path (string->bytes/utf-8 schema) #"long" 0)))
    ;; entities 100..105: a name, a time, a room, tags
    (ok (op h (string-append
               "{:op :transact :ops ["
               (string-join (for/list ([i 6])
                              (format "[:db/add ~a :name \"n~a\"] [:db/add ~a :at ~a] [:db/add ~a :room \"~a\"] [:db/add ~a :tag :t~a]"
                                      (+ 100 i) i (+ 100 i) (* 10 (modulo i 3)) (+ 100 i) (if (even? i) "a" "b") (+ 100 i) (modulo i 2)))
                            " ")
               " [:db/add 1 :hosi.meta/folded-seq 6]]}")))
    (check-equal? (ok (op h "{:op :entity :e 100}"))
                  (vector (vector (K "at") 0) (vector (K "name") "n0") (vector (K "room") "a")
                          (vector (K "room+at") (vector "a" 0)) (vector (K "tag") (K "t0"))))
    (check-equal? (ok (op h "{:op :entity :e 999}")) (vector))
    (check-equal? (vector-length (ok (op h "{:op :entities :es [101 999 101]}"))) 3)
    ;; 6 entities x 5 datoms, and the bookkeeping one
    (check-equal? (ok (op h "{:op :count}")) 31)
    (define ec (ok (op h "{:op :entity-and-count :e 1}")))
    (check-equal? ec (vector (vector (vector (K "hosi.meta/folded-seq") 6)) 31))
    (check-equal? (vector-length (ok (op h "{:op :datoms}"))) 31)
    ;; pages: whole entities, and where the next starts
    (define p1 (ok (op h "{:op :page :lo nil :n 7}")))
    (check-equal? (vector-ref p1 1) 101)                    ; 8 are read: 1 (1 datom), 100 (5), two of 101
    (check-equal? (vector-length (vector-ref p1 0)) 6)      ; 101 goes whole to the next page
    (check-equal? (vector-ref (ok (op h "{:op :page :lo nil :n 2}")) 1) 100)   ; 1 alone
    (define big (ok (op h "{:op :page :lo 100 :n 2}")))     ; 100 has 5: the page grows to hold it
    (check-equal? (vector-length (vector-ref big 0)) 5)
    (check-equal? (vector-ref big 1) 101)
    (define p-last (ok (op h "{:op :page :lo 105 :n 100}")))
    (check-equal? (vector-ref p-last 1) nil)
    (check-equal? (vector-length (vector-ref p-last 0)) 5)
    ;; highest :at: 20 (102 105), 10 (101 104), 0 (100 103); ties by the larger entity first
    (define (es rows) (for/list ([r (in-vector rows)]) (vector-ref r 0)))
    (check-equal? (es (ok (op h "{:op :highest :a :at :cur nil :n 3}"))) '(105 102 104))
    (check-equal? (es (ok (op h "{:op :highest :a :at :cur [20 102] :n 3}"))) '(104 101 103))
    (check-equal? (es (ok (op h "{:op :highest :a :at :cur [0 100] :n 3}"))) '())
    ;; highest-in the tuple room+at, for room "b" only: 101 (10), 103 (0), 105 (20)
    (define hi (ok (op h "{:op :highest-in :a :room+at :keys [\"b\"] :cur nil :n 2}")))
    (check-equal? (es hi) '(105 101))
    (check-equal? (vector-ref (vector-ref hi 0) 2) (vector "b" 20))
    (check-equal? (es (ok (op h "{:op :highest-in :a :room+at :keys [\"b\" \"a\"] :cur [10 101] :n 10}"))) '(103 100))   ; (10 104) is before the cursor
    ;; lookup through a unique attribute
    (check-equal? (ok (op h "{:op :lookup :a :name :vs [\"n2\" \"nope\"]}"))
                  (vector (vector "n2" 102) (vector "nope" nil)))
    ;; queries, one and many on one snapshot
    (check-equal? (ok (op h "{:op :query :q \"[:find ?e . :in $ ?n :where [?e :name ?n]]\" :in [\"n3\"]}")) 103)
    (check-equal? (ok (op h "{:op :query-many :qs [[\"[:find (count ?e) . :where [?e :name]]\" []] [\"[:find ?n . :where [104 :name ?n]]\" []]]}"))
                  (vector 6 "n4"))
    ;; a keyword EDN cannot spell travels as #hosi/kw
    (ok (op h "{:op :transact :ops [[:db/add 200 :name \"iri\"] [:db/add 200 :tag #hosi/kw \"https://ex.example/a b\"]]}"))
    (check-regexp-match #rx"\\(hosi/kw \"https://ex.example/a b\"\\)" (bytes->string/utf-8 (op h "{:op :entity :e 200}")))
    ;; a unique value another entity holds: in Datalevin's words, which hosigraph reads
    (check-equal? (err (op h "{:op :transact :ops [[:db/add 300 :name \"n1\"]]}"))
                  "Cannot add #datalevin/Datom [300 :name \"n1\"] because of unique constraint: 101")
    ;; rules travel as text
    (check-equal? (ok (op h "{:op :query :q \"[:find ?e . :in $ % :where (named ?e \\\"n2\\\")]\" :in [#hosi/rules \"[[(named ?e ?n) [?e :name ?n]]]\"]}")) 102)
    ;; retract the entities of a range, and one more fact with them; tuples go with their parts
    (check-equal? (ok (op h "{:op :retract-ranges :ranges [[100 101] [104 104]] :extra [:db/add 1 :hosi.meta/folded-seq 7]}")) 12)
    (check-equal? (ok (op h "{:op :entity :e 101}")) (vector))
    (check-equal? (ok (op h "{:op :entity :e 1}")) (vector (vector (K "hosi.meta/folded-seq") 7)))
    (check-equal? (ok (op h "{:op :count}")) (+ 31 2 -15))
    ;; a compacted copy has every datom
    (define copy (bytes->string/utf-8 (fresh "hosi-copy")))
    (check-equal? (ok (op h (format "{:op :copy-to :path ~s}" copy))) nil)
    (define h2 (ok (khana-open-file (string->bytes/utf-8 copy) #"" #"" 0)))
    (define (as-set v) (sort (map edn->string (vector->list v)) string<?))   ; the same datoms; the order inside an entity follows the file's attribute numbers
    (check-equal? (as-set (ok (op h2 "{:op :datoms}"))) (as-set (ok (op h "{:op :datoms}"))))
    (ok (khana-close h2))
    ;; refusals
    (check-regexp-match #rx"not a read" (err (op h "{:op :nonsense}")))
    (check-regexp-match #rx"map with :op" (err (op h "[1 2]")))
    (ok (khana-close h))
    (delete-file (bytes->path path))
    (delete-file copy)))
