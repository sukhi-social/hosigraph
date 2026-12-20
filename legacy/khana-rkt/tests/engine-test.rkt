#lang racket/base
(require rackunit racket/set racket/list racket/string "../khana/main.rkt")

(define (E s) (string->edn s))
(define schema
  (E "{:name {:db/unique :db.unique/identity}
       :friend {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}
       :tags {:db/cardinality :db.cardinality/many}
       :email {:db/unique :db.unique/value}
       :part {:db/valueType :db.type/ref :db/isComponent true}
       :a+b {:db/tupleAttrs [:a :b]}}"))
(define d0 (empty-db schema #:ids (quote long)))
(define (Q s d . args) (apply q (E s) d args))

;; ---------------------------------------------------------------- transact

(test-case "card one replaces, card many adds"
  (define d (db-with d0 (E "[{:db/id -1 :name \"x\" :age 1 :tags [:a :b]}]")))
  (define d2 (db-with d (E "[[:db/add 1 :age 2] [:db/add 1 :tags :c]]")))
  (check-equal? (Q "[:find ?a . :where [1 :age ?a]]" d2) 2)
  (check-equal? (Q "[:find (count ?t) . :where [1 :tags ?t]]" d2) 3)
  ;; the old db is untouched
  (check-equal? (Q "[:find ?a . :where [1 :age ?a]]" d) 1))

(test-case "upsert through a unique identity"
  (define d (db-with d0 (E "[{:name \"x\" :age 1}]")))
  (define r (transact d (E "[{:db/id \"t\" :name \"x\" :age 5}]")))
  (check-equal? (hash-ref (tx-report-tempids r) "t") 1)
  (check-equal? (Q "[:find ?e ?a :where [?e :age ?a]]" (tx-report-db-after r)) (set (vector 1 5))))

(test-case "unique value refuses a second owner"
  (define d (db-with d0 (E "[{:name \"x\" :email \"m\"}]")))
  (check-exn #rx"Unique" (lambda () (db-with d (E "[{:name \"y\" :email \"m\"}]")))))

(test-case "retract, retract an attribute, retract an entity"
  (define d (db-with d0 (E "[{:db/id -1 :name \"x\" :tags [:a :b] :part {:name \"p\"}}
                             {:db/id -2 :name \"y\" :friend [-1]}]")))
  (check-equal? (Q "[:find [?t ...] :where [1 :tags ?t]]" (db-with d (E "[[:db/retract 1 :tags :a]]")))
                (list (kw "b")))
  (check-equal? (Q "[:find ?t :where [1 :tags ?t]]" (db-with d (E "[[:db/retract 1 :tags]]"))) (set))
  (define gone (db-with d (E "[[:db/retractEntity 1]]")))
  ;; the component and the ref to it go too
  (check-equal? (Q "[:find ?n :where [_ :name ?n]]" gone) (set (vector "y")))
  (check-equal? (Q "[:find ?f :where [_ :friend ?f]]" gone) (set)))

(test-case "lookup refs and reverse attributes in maps"
  ;; a lookup ref reads the db as it was before the transaction, as in Datalevin
  (define d (db-with (db-with d0 (E "[{:name \"x\"}]")) (E "[{:name \"y\" :_friend [[:name \"x\"]]}]")))
  (check-equal? (Q "[:find ?n2 . :where [?a :name \"x\"] [?a :friend ?b] [?b :name ?n2]]" d) "y"))

(test-case "composite tuples follow their parts"
  (define d (db-with d0 (E "[{:db/id -1 :a 1 :b 2}]")))
  (check-equal? (Q "[:find ?t . :where [1 :a+b ?t]]" d) (vector 1 2))
  (check-equal? (Q "[:find ?t . :where [1 :a+b ?t]]" (db-with d (E "[[:db/add 1 :b 3]]"))) (vector 1 3))
  (check-equal? (Q "[:find ?t . :where [1 :a+b ?t]]" (db-with d (E "[[:db/retract 1 :b 2]]"))) (vector 1 nil))
  (check-equal? (Q "[:find ?e . :where [?e :a+b [1 2]]]" d) 1))

;; ---------------------------------------------------------------- query

(define people
  (db-with d0 (E "[{:db/id -1 :name \"a\" :age 10 :friend [-2]}
                   {:db/id -2 :name \"b\" :age 20 :friend [-3]}
                   {:db/id -3 :name \"c\" :age 30 :friend [-1]}]")))

(test-case "user functions and aggregates"
  (parameterize ([current-query-functions
                  (hasheq 'double (lambda (x) (* 2 x))
                          'span (lambda (xs) (- (apply max xs) (apply min xs))))])
    (check-equal? (sort (Q "[:find [?d ...] :where [_ :age ?a] [(double ?a) ?d] [(> ?d 30)]]" people) <)
                  (list 40 60))
    (check-equal? (Q "[:find (span ?a) . :where [_ :age ?a]]" people) 20)))

(test-case "a function passed as an input"
  (check-equal? (Q "[:find ?n :in $ ?f :where [?e :name ?n] [?e :age ?a] [(?f ?a)]]" people (lambda (a) (> a 15)))
                (set (vector "b") (vector "c"))))

(test-case "(aggregate ?f ?x)"
  (check-equal? (Q "[:find (aggregate ?f ?a) . :in $ ?f :where [_ :age ?a]]" people (lambda (xs) (apply * xs)))
                6000))

(test-case "a collection of tuples is a source"
  (define rel (list (vector "a" "red") (vector "b" "blue")))
  (check-equal? (Q "[:find ?n ?col :in $ $c :where [?e :name ?n] [$c ?n ?col]]" people rel)
                (set (vector "a" "red") (vector "b" "blue"))))

(test-case "recursive rules end on a cycle"
  (define rules (E "[[(reach ?x ?y) [?x :friend ?y]] [(reach ?x ?y) [?x :friend ?z] (reach ?z ?y)]]"))
  (check-equal? (Q "[:find (count ?y) . :in $ % :where [?x :name \"a\"] (reach ?x ?y)]" people rules) 3))

(test-case "rules given as a string"
  (check-equal? (Q "[:find ?n :in $ % :where (old ?e) [?e :name ?n]]" people
                   "[[(old ?e) [?e :age ?a] [(>= ?a 30)]]]")
                (set (vector "c"))))

(test-case "the planner starts from the narrow clause"
  (define plan (filter (lambda (l) (not (string-prefix? l "  running"))) 
                       (explain-plan (E "[:find ?n :where [?e :age ?a] [?e :name ?n] [?e :name \"b\"]]") people)))
  (check-true (string-prefix? (first plan) "[?e :name \"b\"]")))

(test-case ":timeout"
  (define big (db-with d0 (for/list ([i 300]) (hash (kw "age") i))))
  (check-exn #rx"too long"
             (lambda () (Q "[:find ?a ?b ?c :where [_ :age ?a] [_ :age ?b] [_ :age ?c] :timeout 50]" big)))
  ;; variables that nobody asks for are only checked for existence: no product
  (check-equal? (Q "[:find (count ?a) . :where [_ :age ?a] [_ :age ?b] [_ :age ?c] :timeout 2000]" big) 300))

(test-case "errors name the problem"
  (check-exn #rx"Insufficient bindings" (lambda () (Q "[:find ?e :where [(> ?a 1)] [?e :name _]]" people)))
  (check-exn #rx"not bound" (lambda () (Q "[:find ?x :where [?e :name _]]" people)))
  (check-exn #rx"Unknown function" (lambda () (Q "[:find ?e :where [?e :age ?a] [(nope ?a)]]" people)))
  (check-exn #rx"Wrong number" (lambda () (Q "[:find ?e :in $ ?x :where [?e :name ?x]]" people)))
  (check-exn #rx"same set of free vars" (lambda () (Q "[:find ?e :where (or [?e :name ?n] [?e :age ?a])]" people))))

(test-case "pull outside a query"
  (check-equal? (pull people (E "[:name {:friend [:name]}]") 1)
                (hash (kw "name") "a" (kw "friend") (vector (hash (kw "name") "b"))))
  (check-equal? (pull people (E "[:name]") (E "[:name \"c\"]")) (hash (kw "name") "c"))
  (check-false (pull people (E "[:name]") 99)))

(test-case "EDN round trip"
  (for ([s '("[1 2.5 \"s\" :k/w sym nil true false #{1} {:a [1]} #uuid \"0190a3b4-0000-7000-8000-000000000001\" #inst \"2020-01-01\" \\c]")])
    (check-equal? (string->edn (edn->string (string->edn s))) (string->edn s))))

;; ---------------------------------------------------------------- ranges and index order

(define nums
  (db-with (empty-db #:ids (quote long))
           (for/list ([i 200]) (hash (kw "n") (if (even? i) i (+ i 0.5)) (kw "k") (modulo i 7)))))

;; the same query, with the comparison kept as a plain filter (it follows a
;; function, so it cannot become a range)
(define (by-filter qs) (string-replace qs "[?e :n ?x]" "[?e :n ?y] [(identity ?y) ?x]"))

(test-case "a comparison on a pattern's value reads a range, with the same answer"
  (for ([w '("[(> ?x 150)]" "[(>= ?x 150)]" "[(< ?x 10.5)]" "[(<= ?x 10.5)]"
             "[(< 20 ?x 30)]" "[(<= 20 ?x 30.5)]" "[(> ?x 50)] [(< ?x 60)] [(> ?x 55)]"
             "[(> ?x 1000)]" "[(< ?x \"a\")]")])
    (define qs (string-append "[:find ?e ?x :where [?e :n ?x] " w "]"))
    (check-equal? (Q qs nums) (Q (by-filter qs) nums) w))
  (check-true (for/or ([l (explain-plan (E "[:find ?e :where [?e :n ?x] [(> ?x 150)]]") nums)])
                (string-contains? l "[?e :n ?x] [(> ?x 150)]  rows 1 -> 49"))
              "the comparison runs inside the pattern"))

(test-case "a range bound may come from :in"
  (check-equal? (Q "[:find (count ?e) . :in $ ?lo :where [?e :n ?x] [(>= ?x ?lo)]]" nums 190) 10))

(test-case "the sorted index follows writes"
  (check-equal? (Q "[:find (count ?e) . :where [?e :n ?x] [(>= ?x 190)]]" nums) 10)
  ;; a few writes stay in the delta, many fold back into the arrays
  (for ([k (list 5 500)])
    (define d (db-with nums (for/list ([i k]) (list (kw "db/add") (+ 1 i) (kw "n") (+ 1000 i)))))
    (define d* (db-with d (list (list (kw "db/retract") 1 (kw "n") 1000))))
    (define (cnt db) (Q "[:find (count ?e) . :where [?e :n ?x] [(>= ?x 190)]]" db))
    (define (cnt-filter db) (Q (by-filter "[:find (count ?e) . :where [?e :n ?x] [(>= ?x 190)]]") db))
    (check-equal? (cnt d) (cnt-filter d) (format "~a writes" k))
    (check-equal? (cnt d*) (cnt-filter d*) (format "~a writes and a retract" k))
    (check-equal? (cnt nums) 10 "the old db does not see them")))

(test-case "order-by + limit read the index in order, with the general answer"
  (for ([o '("[?x :desc ?e :desc]" "[?x ?e]" "[?x :desc]")]
        #:when #t
        [w '("" "[(< ?x 100)]")]
        [lim '(":limit 5" ":limit 5 :offset 3" ":limit 0")])
    (define qs (format "[:find ?e ?x :where [?e :n ?x] ~a :order-by ~a ~a]" w o lim))
    (define general (string-replace qs ":where" ":where [?e :k _]"))
    (check-equal? (Q qs nums) (Q general nums) qs))
  (check-true (for/or ([l (explain-plan (E "[:find ?e ?x :where [?e :n ?x] :order-by [?x :desc] :limit 3]") nums)])
                (string-contains? l "by the sorted index"))))

(test-case "a tuple source narrower than three columns"
  (check-equal? (Q "[:find ?a :in $ :where [$ ?a]]" (list (vector 1) (vector 2))) (set (vector 1) (vector 2))))

;; ---------------------------------------------------------------- UUIDv7

(test-case "UUIDv7: version, variant, order, time"
  (define g (make-uuidv7-generator))
  (define xs (for/list ([_ 20000]) (g)))
  (for ([u xs])
    (define n (uuid-n u))
    (check-equal? (bitwise-and (arithmetic-shift n -76) #xf) 7 (uuid-str u))
    (check-equal? (bitwise-and (arithmetic-shift n -62) #b11) #b10 (uuid-str u)))
  (check-equal? xs (sort xs (lambda (a b) (< (uuid-n a) (uuid-n b)))) "one generator's ids only go up")
  (check-equal? (length (remove-duplicates xs)) 20000)
  (check-true (< (abs (- (uuid-ms (car xs)) (current-milliseconds))) 5000))
  ;; a clock that stands still: the counter carries on, then borrows the next millisecond
  (define still (make-uuidv7-generator #:clock (lambda () 1000) #:random (lambda (n) 0)))
  (define ys (for/list ([_ 5000]) (still)))
  (check-equal? ys (sort ys (lambda (a b) (< (uuid-n a) (uuid-n b)))))
  (check-equal? (uuid-ms (last ys)) 1001)
  (check-equal? (uuid-str (uuid (uuid-str (car ys)))) (uuid-str (car ys))))

(test-case "a UUIDv7 db: new entities get UUIDv7s, ids of the other kind are refused"
  (define d (db-with (empty-db schema) (E "[{:db/id -1 :name \"x\"} {:db/id -2 :name \"y\" :friend [-1]}]")))
  (define ids (Q "[:find [?e ...] :where [?e :name _]]" d))
  (check-true (andmap uuidv7? ids))
  (check-equal? (Q "[:find ?n . :where [?a :name \"y\"] [?a :friend ?b] [?b :name ?n]]" d) "x")
  (check-exn #rx"Entity ids of this db are UUIDs" (lambda () (db-with d (E "[[:db/add 5 :name \"z\"]]"))))
  (define u (uuidv7))
  (check-equal? (Q "[:find ?n . :in $ ?e :where [?e :name ?n]]" (db-with d (list (list (kw "db/add") u (kw "name") "given"))) u)
                "given" "an id given by the host is taken as it is"))

(test-case "rows stay a set: blanks, duplicated inputs, rule calls with _"
  (define d (db-with d0 (E "[{:db/id -1 :age 5} {:db/id -2 :age 5} {:db/id -3 :age 7 :friend [-1 -2]}]")))
  (check-equal? (Q "[:find (sum ?a) . :where [_ :age ?a]]" d) 12)
  (check-equal? (Q "[:find (count ?a) . :where [?e :age ?a]]" d) 2)
  (check-equal? (Q "[:find (sum ?x) . :in $ [?x ...]]" d (list 1 1 2)) 3)
  (check-equal? (Q "[:find (count ?e) . :in $ % :where (knows ?e _)]" d "[[(knows ?a ?b) [?a :friend ?b]]]") 1))

;; ---------------------------------------------------------------- planner and time

(test-case ":timeout stops a query inside a large step, not only between clauses"
  (define big (db-with d0 (for/list ([i 400]) (hash (kw "age") i))))
  (define t0 (current-inexact-milliseconds))
  (check-exn #rx"too long"
             (lambda () (Q "[:find ?a ?b ?c :where [_ :age ?a] [_ :age ?b] [_ :age ?c] :timeout 100]" big)))
  (check-true (< (- (current-inexact-milliseconds) t0) 1500)
              "it stops within a little of the limit"))

(test-case "a branch that only has to exist is a semi-join, with the same answer"
  ;; 300 people, each following 30; ?x is only there to exist
  (define d (db-with d0 (for/list ([i 300])
                          (hash (kw "db/id") (- -1 i) (kw "name") (format "n~a" i) (kw "age") (modulo i 7)
                                (kw "friend") (for/list ([j 30]) (- -1 (modulo (+ i (* 7 j)) 300)))))))
  (define as-exists "[:find ?n :where [?a :age 3] [?a :friend ?b] [?b :friend ?x] [?x :age 5] [?a :name ?n]]")
  (define written-out "[:find ?n :where [?a :age 3] [?a :name ?n] [(identity ?a) ?a2] [?a2 :friend ?b] [?b :friend ?x] [?x :age 5]]")
  (check-equal? (Q as-exists d) (Q written-out d))
  (check-true (for/or ([l (explain-plan (E as-exists) d)]) (string-prefix? l "(exists"))
              "the branch ran as a semi-join"))

;; string->edn reads the common forms straight off the string; it must answer as the port reader
;; does, value for value and refusal for refusal.
(test-case "string->edn answers as the port reader does"
  (define (answer read)
    (with-handlers ([exn:fail? (lambda (e) (list 'refused (exn-message e)))])
      (define v (read))
      (if (eof-object? v) 'nothing (format "~s" v))))
  (define (same s)
    (define slow (answer (lambda () (read-edn (open-input-string s)))))
    (define fast (answer (lambda () (string->edn s))))
    (unless (eq? slow 'nothing)
      (check-equal? fast slow (format "~s" s))))
  (define pieces
    (vector "[" "]" "{" "}" "(" ")" "#{" " " " " "," "\n" "\u3000" ";" "#_" "#" "##Inf" "\"" "\\" "\\n" "\\u0041" "\\q"
            ":" ":a/b" "a" "?x" "nil" "true" "false" "0" "12" "-" "+" "-7" "+5" "1.5" "1/2" "3N" "2M" "1a" "١"
            "#uuid " "\"0190a1b2-c3d4-7e5f-8a9b-0c1d2e3f4a5b\"" "#inst " "#hosi/kw " "#:ns" "日本語" "\"s\""))
  (random-seed 20261218)
  (for ([_ 40000])
    (same (apply string-append
                 (for/list ([_ (in-range (random 1 9))])
                   (vector-ref pieces (random (vector-length pieces)))))))
  (same "{:op :transact :ops [[:db/add [:tmp 1] :note/content \"a\\\"b\\\\c\\nd 本文\"] {}]}"))
