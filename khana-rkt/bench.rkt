#lang racket/base
;; A rough timing: 20,000 people with 3 friends each, 20,000 notes, and a tree of
;; 20,000 nodes.  Each query runs 5 times; the median is shown.
;;   racket bench.rkt
(require racket/list "khana/main.rkt")
(define N 20000)
(define schema (string->edn "{:name {:db/unique :db.unique/identity}
                              :friend {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}
                              :by {:db/valueType :db.type/ref}
                              :parent {:db/valueType :db.type/ref}}"))
(random-seed 7)
(define people (for/list ([i N])
                 (hash (kw "db/id") (- -1 i) (kw "name") (format "p~a" i) (kw "age") (random 100)
                       (kw "friend") (for/list ([_ 3]) (- -1 (random N))))))
(define notes (for/list ([i N])
                (hash (kw "by") (- -1 (random N)) (kw "at") (random 1000000))))
;; node i hangs under node (i-1)/4: a tree four wide
(define tree (for/list ([i N])
               (if (zero? i)
                   (hash (kw "db/id") (- -100000 i) (kw "node") i)
                   (hash (kw "db/id") (- -100000 i) (kw "node") i (kw "parent") (- -100000 (quotient (sub1 i) 4))))))
(define-values (d build-ms)
  (let ([t (current-inexact-milliseconds)])
    (define d (db-with (empty-db schema) (append people notes tree)))
    (values d (- (current-inexact-milliseconds) t))))
(printf "transact ~a entities: ~a ms\n" (* 3 N) (round build-ms))
(define rules (string->edn "[[(below ?x ?y) [?y :parent ?x]] [(below ?x ?y) [?z :parent ?x] (below ?z ?y)]]"))

(define authors (q "[:find [?e ...] :in $ [?n ...] :where [?e :name ?n]]" d
                   (for/list ([i 200]) (format "p~a" (* i 7)))))
(define (median xs) (list-ref (sort xs <) (quotient (length xs) 2)))
(for ([c (list (list "point lookup"       "[:find ?a . :where [?e :name \"p42\"] [?e :age ?a]]")
               (list "two hops from one"  "[:find (count ?n) . :where [?e :name \"p42\"] [?e :friend ?f] [?f :friend ?g] [?g :name ?n]]")
               (list "filter + join"      "[:find (count ?f) . :where [?e :age 30] [?e :friend ?f] [?f :age ?a] [(> ?a 90)]]")
               (list "range"              "[:find (count ?e) . :where [?e :age ?a] [(>= ?a 98)]]")
               (list "range + join"       "[:find (count ?n) . :where [?e :age ?a] [(> ?a 97)] [?n :by ?e]]")
               (list "group by age"       "[:find ?a (count ?e) :where [?e :age ?a]]")
               (list "big join"           "[:find (count ?f) . :where [?e :age ?a] [(> ?a 50)] [?e :friend ?f] [?f :age ?b] [(< ?b 10)]]")
               (list "not"                "[:find (count ?e) . :where [?e :age 1] (not [?e :friend ?f] [?f :age 1])]")
               (list "newest 20"          "[:find ?e ?at :where [?e :at ?at] :order-by [?at :desc ?e :desc] :limit 20]")
               (list "newest 20 of some"  "[:find ?e ?at :in $ [?p ...] :where [?e :by ?p] [?e :at ?at] :order-by [?at :desc ?e :desc] :limit 20]")
               (list "subtree, recursive" "[:find (count ?y) . :in $ % :where [?x :node 1] (below ?x ?y)]"))])
  (define qy (string->edn (cadr c)))
  (define args (cond [(regexp-match? #rx"%" (cadr c)) (list rules)]
                     [(regexp-match? #rx"\\?p \\.\\.\\." (cadr c)) (list authors)]
                     [else '()]))
  (define-values (ms r)
    (for/fold ([ms '()] [r #f]) ([_ 5])
      (define t (current-inexact-milliseconds))
      (define r (apply q qy d args))
      (values (cons (- (current-inexact-milliseconds) t) ms) r)))
  (printf "~a: ~a ms  ~a\n" (car c) (/ (round (* 10 (median ms))) 10)
          (let ([s (edn->string r)]) (if (> (string-length s) 40) (string-append (substring s 0 40) "…") s))))
