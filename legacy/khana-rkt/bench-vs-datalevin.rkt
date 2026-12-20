#lang racket/base
;; The same SNS data and the same query texts, in Datalevin (a resident repl,
;; the way hosigraph talks to it) and in khana-rkt (in process).
;;
;;   racket bench-vs-datalevin.rkt PATH/TO/dtlv                    the native build
;;   racket bench-vs-datalevin.rkt PATH/TO/datalevin-standalone.jar   the JVM (java -jar … repl)
;;
;; Each query is first run with other inputs to warm up (up to 40 times or 5
;; s, the same for both engines: a JVM compiles what runs often), then 5 times
;; with a different input each time (Datalevin keeps the answers of a query it
;; has seen with the same inputs); the median of the 5 is shown.  The time to Datalevin includes the pipe; the pipe alone (a form that
;; does nothing) is measured too, and "engine" is the time without it.  Both
;; engines must give the same answer, or the line says so.
(require racket/list racket/string racket/port racket/system racket/file racket/set
         "khana/main.rkt" (only-in "khana/parse.rkt" parse-query query-find-spec query-order-by))

(define dtlv (vector-ref (current-command-line-arguments) 0))
(random-seed 20261201)
(define A 2000)
(define N 100000)
(define T0 1800000000000)

;; ---------------------------------------------------------------- the data

(define schema-text
  "{:handle  {:db/valueType :db.type/string :db/unique :db.unique/identity}
    :follows {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}
    :by      {:db/valueType :db.type/ref}
    :at      {:db/valueType :db.type/long}}")
(define (h i) (format "a~a" i))
(define (ref i) (vector-immutable (kw "handle") (h i)))
(define txs
  (append
   (list (for/list ([i A]) (hash (kw "handle") (h i))))
   (for/list ([part (in-list (let loop ([i 0] [acc '()])
                               (if (>= i A) (reverse acc)
                                   (loop (+ i 200) (cons (range i (min A (+ i 200))) acc)))))])
     (for/list ([i part])
       (hash (kw "db/id") (ref i)
             (kw "follows") (remove-duplicates (for/list ([_ 100]) (ref (random A)))))))
   (let ([notes (for/list ([i N]) (hash (kw "by") (ref (random A)) (kw "at") (+ T0 (* 1000 i) (random 1000))))])
     (let loop ([xs notes] [acc '()])
       (if (null? xs) (reverse acc)
           (loop (if (> (length xs) 2000) (drop xs 2000) '())
                 (cons (if (> (length xs) 2000) (take xs 2000) xs) acc)))))))

;; ---------------------------------------------------------------- dtlv repl

(define jvm? (regexp-match? #rx"[.]jar$" dtlv))
(define-values (proc out in err)
  (if jvm?
      (subprocess #f #f #f (find-executable-path "java") "-jar" dtlv "repl")
      (subprocess #f #f #f dtlv "repl")))
(printf "Datalevin: ~a\n" (if jvm? (format "JVM, java -jar ~a" dtlv) (format "native, ~a" dtlv)))
(void (thread (lambda () (copy-port err (open-output-nowhere)))))   ; it talks on stderr too
(define PROMPT #"user> ")
(define (read-to-prompt)
  (define buf (open-output-bytes))
  (let loop ()
    (define b (read-byte out))
    (when (eof-object? b) (error 'dtlv "the repl ended"))
    (write-byte b buf)
    (define s (get-output-bytes buf))
    (define n (bytes-length s))
    (if (and (>= n 6) (equal? (subbytes s (- n 6)) PROMPT)
             (or (= n 6) (= (bytes-ref s (- n 7)) 10)))
        (string-trim (bytes->string/utf-8 (subbytes s 0 (- n 6))))
        (loop))))
(define (send form)
  (write-string form in) (newline in) (flush-output in)
  (read-to-prompt))
(void (read-to-prompt))
(define dir (make-temporary-directory "khana-vs-dtlv-~a"))
(void (send (format "(def conn (datalevin.core/get-conn ~s (quote ~a)))" (path->string dir) schema-text)))

(define (timed f)
  (define t (current-inexact-milliseconds))
  (define r (f))
  (values (- (current-inexact-milliseconds) t) r))

(define-values (dl-load _)
  (timed (lambda () (for ([tx txs]) (send (format "(do (datalevin.core/transact! conn (quote ~a)) nil)" (edn->string (apply vector-immutable tx))))))))
(define-values (kh-load db)
  (timed (lambda () (for/fold ([d (empty-db (string->edn schema-text) #:ids 'long)]) ([tx txs]) (db-with d tx)))))
(printf "load ~a people, ~a follows, ~a notes: Datalevin ~a s, khana ~a s\n"
        A (* 100 A) N (/ (round (/ dl-load 100)) 10.0) (/ (round (/ kh-load 100)) 10.0))

;; ---------------------------------------------------------------- the queries

(define (dl-q qs args)
  (string->edn (send (format "(datalevin.core/q (quote ~a) (datalevin.core/db conn) ~a)"
                             qs (string-join (map edn->string args) " ")))))
(define (kh-q qs args) (apply q (string->edn qs) db args))

(define (median xs) (list-ref (sort xs <) (quotient (length xs) 2)))
(define (canon v ordered?)
  (define (c x) (cond [(set? x) (sort-values (map c (set->list x)))]
                      [(vector? x) (map c (vector->list x))]
                      [(list? x) (map c x)]
                      [else x]))
  (define r (c v))
  (if (and (list? r) (not ordered?)) (sort-values r) r))

(define-values (pipe _p) (values (median (for/list ([_ 21]) (let-values ([(ms r) (timed (lambda () (send "nil")))]) ms))) #f))
(printf "the pipe alone (a form that does nothing): ~a ms\n\n" (/ (round (* 100 pipe)) 100.0))

(define WARM-RUNS 40)
(define WARM-MS 5000)
;; inputs: run number -> the list of inputs; warm-up runs use 1000, 1001, …
(define (row label qs inputs)
  (define ordered? (pair? (query-order-by (parse-query (string->edn qs)))))
  (define (warm f)
    (define until (+ (current-inexact-milliseconds) WARM-MS))
    (for ([i (in-range 1000 (+ 1000 WARM-RUNS))]
          #:break (> (current-inexact-milliseconds) until))
      (f (inputs i))))
  (warm (lambda (args) (dl-q qs args)))
  (warm (lambda (args) (kh-q qs args)))
  (define-values (dl-times dl-answers)
    (for/lists (a b) ([i 5]) (timed (lambda () (dl-q qs (inputs i))))))
  (define-values (kh-times kh-answers)
    (for/lists (a b) ([i 5]) (timed (lambda () (kh-q qs (inputs i))))))
  (define same? (for/and ([x dl-answers] [y kh-answers]) (equal? (canon x ordered?) (canon y ordered?))))
  (define dl (median dl-times))
  (define (fmt x) (cond [(< x 1) (format "~a" (/ (round (* 100 x)) 100.0))]
                        [(< x 100) (format "~a" (/ (round (* 10 x)) 10.0))]
                        [else (format "~a" (round x))]))
  (printf "| ~a | ~a | ~a | ~a |~a\n" label (fmt dl) (fmt (max 0 (- dl pipe))) (fmt (median kh-times))
          (if same? "" "  ANSWERS DIFFER")))

(define (person i) (h (modulo (+ 1 (* i 37)) A)))
(define (salt i) (list i))
(define cursor-of (make-hash))

(printf "| query | Datalevin (with pipe) | Datalevin engine | khana |\n|---|---|---|---|\n")
(printf "| **daily, fixed shapes** | | | |\n")
(define home "[:find ?n ?at :in $ ?h :where [?me :handle ?h] [?me :follows ?a] [?n :by ?a] [?n :at ?at] :order-by [?at :desc ?n :desc] :limit 20]")
(row "home, newest 20" home (lambda (i) (list (person i))))
(row "home, next page"
     "[:find ?n ?at :in $ ?h ?before :where [?me :handle ?h] [?me :follows ?a] [?n :by ?a] [?n :at ?at] [(< ?at ?before)] :order-by [?at :desc ?n :desc] :limit 20]"
     (lambda (i)
       (define p (person i))
       (list p (hash-ref! cursor-of p (lambda () (vector-ref (last (kh-q home (list p))) 1))))))
(row "one person's newest 20"
     "[:find ?n ?at :in $ ?h :where [?a :handle ?h] [?n :by ?a] [?n :at ?at] :order-by [?at :desc] :limit 20]"
     (lambda (i) (list (person i))))
(row "the whole server's newest 20"
     "[:find ?n ?at :in $ ?salt :where [?n :at ?at] :order-by [?at :desc] :limit 20]" salt)
(row "does A follow B"
     "[:find ?a . :in $ ?h1 ?h2 :where [?a :handle ?h1] [?b :handle ?h2] [?a :follows ?b]]"
     (lambda (i) (list (person i) (h (modulo (* i 11) A)))))
(row "a profile: notes and followers"
     "[:find [(count-distinct ?n) (count-distinct ?f)] :in $ ?h :where [?a :handle ?h] [?n :by ?a] [?f :follows ?a]]"
     (lambda (i) (list (person i))))

(printf "| **analysis, ad hoc** | | | |\n")
(row "notes per person (100,000 rows)"
     "[:find ?h (count ?n) :in $ ?salt :where [?n :by ?a] [?a :handle ?h]]" salt)
(row "mutual follows (200,000 × 200,000)"
     "[:find (count ?a) . :in $ ?salt :where [?a :follows ?b] [?b :follows ?a]]" salt)
(row "who to follow: friends of friends"
     "[:find ?c (count ?b) :in $ ?h :where [?a :handle ?h] [?a :follows ?b] [?b :follows ?c] (not [?a :follows ?c]) [(not= ?a ?c)]]"
     (lambda (i) (list (person i))))
(row "quiet people since a time"
     "[:find (count ?a) . :in $ ?from :where [?a :handle _] (not-join [?a ?from] [?n :by ?a] [?n :at ?at] [(>= ?at ?from)])]"
     (lambda (i) (list (+ T0 (* 1000 (- N 2000 (* (modulo i 97) 100)))))))
(row "notes per hour"
     "[:find ?hour (count ?n) :in $ ?salt :where [?n :at ?at] [(quot ?at 3600000) ?hour]]" salt)
(row "clauses in a poor order"
     "[:find (count ?n) . :in $ ?h :where [?n :at ?at] [?n :by ?a] [?a :follows ?b] [?b :handle ?h]]"
     (lambda (i) (list (person i))))
(row "a time range, joined"
     "[:find (count ?n) . :in $ ?lo ?hi :where [?n :at ?at] [(>= ?at ?lo)] [(< ?at ?hi)] [?n :by ?a] [?a :follows ?b] [?b :handle \"a1\"]]"
     (lambda (i)
       ;; 1237 is prime to the range: no input comes twice (a repeat would be answered from Datalevin's cache)
       (define lo (* 1000 (modulo (* i 1237) (- N 20000))))
       (list (+ T0 lo) (+ T0 lo 20000000))))

(printf "| **writes** | | | |\n")
(for ([i (in-range 100 140)])
  (send (format "(do (datalevin.core/transact! conn [{:by [:handle ~s] :at ~a}]) nil)" (h i) (+ T0 (* 1000 N) i))))
(define-values (dl-w _w)
  (values (median (for/list ([i 21])
                    (let-values ([(ms r) (timed (lambda () (send (format "(do (datalevin.core/transact! conn [{:by [:handle ~s] :at ~a}]) nil)" (h i) (+ T0 (* 1000 N) i)))))]) ms)))
          #f))
(define-values (kh-w _k)
  (values (median (for/list ([i 21])
                    (let-values ([(ms r) (timed (lambda () (db-with db (list (hash (kw "by") (ref i) (kw "at") (+ T0 (* 1000 N) i))))))]) ms)))
          #f))
(printf "| one note | ~a | ~a | ~a |\n" (/ (round (* 100 dl-w)) 100.0) (/ (round (* 100 (max 0 (- dl-w pipe)))) 100.0)
        (/ (round (* 100 kh-w)) 100.0))

(void (send "(datalevin.core/close conn)"))
(close-output-port in)
(subprocess-kill proc #t)
(delete-directory/files dir #:must-exist? #f)
