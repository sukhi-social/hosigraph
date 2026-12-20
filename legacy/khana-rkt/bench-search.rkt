#lang racket/base
;; Searching with many conditions, the way an LLM agent looks for knowledge:
;; every question has a new shape, written in whatever order came to mind.
;;
;;   racket bench-search.rkt PATH/TO/dtlv            (or a standalone .jar, run with java)
;;
;; Data: 2,000 people (city, role, join time), 100,000 follows, 50,000 notes
;; (tags, language, replies, mentions, likes).  Then:
;;   * 80 generated queries: 2 to 5 hops (follows, wrote, replied to,
;;     mentioned, liked), filters on the things met, sometimes not, not-join or
;;     or; the clauses shuffled.  Each asked once, cold, by both engines.
;;   * a few searches written by hand, with recursive rules.
;; Both engines must answer the same; every query has a :timeout of 20 s.
(require racket/list racket/string racket/port racket/file racket/set racket/math
         "khana/main.rkt")

(define dtlv (vector-ref (current-command-line-arguments) 0))
(define jvm? (regexp-match? #rx"[.]jar$" dtlv))
(random-seed 4242)
(define P 2000)
(define NN 50000)
(define T0 1800000000000)
(define cities (for/list ([i 20]) (format "city~a" i)))
(define roles '("dev" "artist" "researcher" "mod" "bot"))
(define tags (for/list ([i 40]) (format "t~a" i)))
(define langs '("ja" "en" "ko" "de"))
(define (pick xs) (list-ref xs (random (length xs))))

;; ---------------------------------------------------------------- data

(define schema-text
  "{:handle    {:db/valueType :db.type/string :db/unique :db.unique/identity}
    :nid       {:db/valueType :db.type/long :db/unique :db.unique/identity}
    :city      {:db/valueType :db.type/string}
    :role      {:db/valueType :db.type/string}
    :joined    {:db/valueType :db.type/long}
    :follows   {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}
    :by        {:db/valueType :db.type/ref}
    :at        {:db/valueType :db.type/long}
    :tag       {:db/valueType :db.type/string :db/cardinality :db.cardinality/many}
    :lang      {:db/valueType :db.type/string}
    :reply-to  {:db/valueType :db.type/ref}
    :mentions  {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}
    :liked-by  {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}}")
(define (h i) (format "p~a" i))
(define (pref i) (vector-immutable (kw "handle") (h i)))
(define (nref i) (vector-immutable (kw "nid") i))
(define (chunks xs n) (if (null? xs) '() (if (> (length xs) n) (cons (take xs n) (chunks (drop xs n) n)) (list xs))))
(define txs
  (append
   (list (for/list ([i P])
           (hash (kw "handle") (h i) (kw "city") (pick cities) (kw "role") (pick roles)
                 (kw "joined") (+ T0 (* 1000 (random 10000000))))))
   (chunks (for/list ([i P])
             (hash (kw "db/id") (pref i)
                   (kw "follows") (remove-duplicates (for/list ([_ 50]) (pref (random P))))))
           200)
   (chunks (for/list ([i NN])
             (let* ([m (hash (kw "nid") i (kw "by") (pref (random P)) (kw "at") (+ T0 (* 1000 (* 200 i)) (random 1000))
                             (kw "lang") (pick langs)
                             (kw "tag") (remove-duplicates (for/list ([_ (add1 (random 3))]) (pick tags))))]
                    ;; a reply points at a note of an earlier transaction (a lookup ref reads the db before)
                    [done (* 2000 (quotient i 2000))]
                    [m (if (and (> done 0) (< (random 10) 3)) (hash-set m (kw "reply-to") (nref (random done))) m)]
                    [ms (for/list ([_ (random 3)]) (pref (random P)))]
                    [m (if (null? ms) m (hash-set m (kw "mentions") (remove-duplicates ms)))]
                    [ls (for/list ([_ (random 5)]) (pref (random P)))]
                    [m (if (null? ls) m (hash-set m (kw "liked-by") (remove-duplicates ls)))])
               m))
           2000)))

;; ---------------------------------------------------------------- generated queries
;; A walk over the graph: each step adds a thing and the clause that ties it in.

(define (gen-query n)
  (define counter 0)
  (define (fresh kind) (set! counter (add1 counter)) (string->symbol (format "?~a~a" kind counter)))
  (define start (if (zero? (random 2)) 'person 'note))
  (define first-var (fresh (if (eq? start 'person) "p" "n")))
  (define clauses '())
  (define (add! c) (set! clauses (cons c clauses)))
  (define nodes (list (cons first-var start)))
  (define hops (+ 2 (random 4)))
  (for ([_ hops])
    (define from (pick nodes))
    (define v (car from))
    (case (cdr from)
      [(person)
       (case (random 4)
         [(0) (define q (fresh "p")) (add! (format "[~a :follows ~a]" v q)) (set! nodes (cons (cons q 'person) nodes))]
         [(1) (define q (fresh "p")) (add! (format "[~a :follows ~a]" q v)) (set! nodes (cons (cons q 'person) nodes))]
         [(2) (define m (fresh "n")) (add! (format "[~a :by ~a]" m v)) (set! nodes (cons (cons m 'note) nodes))]
         [else (define m (fresh "n")) (add! (format "[~a :mentions ~a]" m v)) (set! nodes (cons (cons m 'note) nodes))])]
      [(note)
       (case (random 4)
         [(0) (define q (fresh "p")) (add! (format "[~a :by ~a]" v q)) (set! nodes (cons (cons q 'person) nodes))]
         [(1) (define m (fresh "n")) (add! (format "[~a :reply-to ~a]" v m)) (set! nodes (cons (cons m 'note) nodes))]
         [(2) (define m (fresh "n")) (add! (format "[~a :reply-to ~a]" m v)) (set! nodes (cons (cons m 'note) nodes))]
         [else (define q (fresh "p")) (add! (format "[~a :liked-by ~a]" v q)) (set! nodes (cons (cons q 'person) nodes))])]))
  ;; filters on some of the things met
  (for ([node nodes] #:when (< (random 10) 6))
    (define v (car node))
    (case (cdr node)
      [(person)
       (case (random 4)
         [(0) (add! (format "[~a :city ~s]" v (pick cities)))]
         [(1) (add! (format "[~a :role ~s]" v (pick roles)))]
         [(2) (define t (fresh "t")) (add! (format "[~a :joined ~a]" v t))
              (add! (format "[(< ~a ~a)]" t (+ T0 (* 1000 (random 10000000)))))]
         [else (add! (format "(not [~a :role \"bot\"])" v))])]
      [(note)
       (case (random 5)
         [(0) (add! (format "[~a :tag ~s]" v (pick tags)))]
         [(1) (add! (format "[~a :lang ~s]" v (pick langs)))]
         [(2) (define t (fresh "t")) (define lo (+ T0 (* 1000 200 (random NN))))
              (add! (format "[~a :at ~a]" v t))
              (add! (format "[(>= ~a ~a)]" t lo)) (add! (format "[(< ~a ~a)]" t (+ lo (* 1000 200 5000))))]
         [(3) (add! (format "(or [~a :tag ~s] [~a :tag ~s])" v (pick tags) v (pick tags)))]
         [else (define q (fresh "p"))
               (add! (format "(not-join [~a] [~a :by ~a] [~a :city ~s])" v v q q (pick cities)))])]))
  ;; something to anchor on, as a question usually has: a person or a tag named
  (define anchor (pick nodes))
  (add! (if (eq? (cdr anchor) 'person)
            (format "[~a :handle ~s]" (car anchor) (h (random P)))
            (format "[~a :tag ~s]" (car anchor) (pick tags))))
  (define target (car (pick nodes)))
  (format "[:find (count ~a) . :where ~a :timeout 20000]" target (string-join (shuffle clauses) " ")))

;; a few without an anchor: they range over everything
(define (gen-wide-query) (regexp-replace #rx"\\[\\?[a-z0-9]+ :(handle|tag) \"[a-z0-9]+\"\\] ?" (gen-query 0) ""))

(define generated (for/list ([i 80]) (if (< i 64) (gen-query i) (gen-wide-query))))

(define handwritten
  (list
   (list "researchers in a city, liked by people who follow someone in another city"
         "[:find (count ?n) . :where [?a :role \"researcher\"] [?a :city \"city3\"] [?n :by ?a] [?n :liked-by ?l] [?l :follows ?f] [?f :city \"city7\"] :timeout 20000]")
   (list "Japanese notes tagged t1 or t2, replying to someone a dev mentioned"
         "[:find (count ?n) . :where (or [?n :tag \"t1\"] [?n :tag \"t2\"]) [?n :lang \"ja\"] [?n :reply-to ?m] [?m :by ?b] [?x :mentions ?b] [?x :by ?d] [?d :role \"dev\"] :timeout 20000]")
   (list "whole threads under notes tagged t5 (recursive)"
         "[:find (count ?r) . :in $ % :where [?root :tag \"t5\"] (below ?root ?r) :timeout 20000]")
   (list "people two follows away from p1 who wrote about t9, not bots"
         "[:find (count ?c) . :where [?a :handle \"p1\"] [?a :follows ?b] [?b :follows ?c] [?n :by ?c] [?n :tag \"t9\"] (not [?c :role \"bot\"]) :timeout 20000]")
   (list "notes liked by their own author's followers, in Korean"
         "[:find (count ?n) . :where [?n :lang \"ko\"] [?n :by ?a] [?n :liked-by ?l] [?l :follows ?a] :timeout 20000]")
   (list "mods who never wrote in English"
         "[:find (count ?m) . :where [?m :role \"mod\"] (not-join [?m] [?n :by ?m] [?n :lang \"en\"]) :timeout 20000]")))
(define rules-text "[[(below ?a ?b) [?b :reply-to ?a]] [(below ?a ?b) [?m :reply-to ?a] (below ?m ?b)]]")

;; ---------------------------------------------------------------- the repl

(define-values (proc out in err)
  (if jvm?
      (subprocess #f #f #f (find-executable-path "java") "-jar" dtlv "repl")
      (subprocess #f #f #f dtlv "repl")))
(define err-lines (box '()))
(void (thread (lambda () (for ([l (in-lines err)]) (set-box! err-lines (cons l (unbox err-lines)))))))
(define PROMPT #"user> ")
(define (read-to-prompt)
  (define buf (open-output-bytes))
  (let loop ()
    (define b (read-byte out))
    (when (eof-object? b) (error 'dtlv "the repl ended"))
    (write-byte b buf)
    (define s (get-output-bytes buf))
    (define n (bytes-length s))
    (if (and (>= n 6) (equal? (subbytes s (- n 6)) PROMPT) (or (= n 6) (= (bytes-ref s (- n 7)) 10)))
        (string-trim (bytes->string/utf-8 (subbytes s 0 (- n 6))))
        (loop))))
(define (send form) (write-string form in) (newline in) (flush-output in) (read-to-prompt))
(void (read-to-prompt))
(define dir (make-temporary-directory "khana-search-~a"))
(void (send (format "(def conn (datalevin.core/get-conn ~s (quote ~a)))" (path->string dir) schema-text)))

(define (timed f)
  (define t (current-inexact-milliseconds))
  (define r (f))
  (values (- (current-inexact-milliseconds) t) r))
(define-values (dl-load _) (timed (lambda () (for ([tx txs]) (send (format "(do (datalevin.core/transact! conn (quote ~a)) nil)" (edn->string (apply vector-immutable tx))))))))
(define-values (kh-load db) (timed (lambda () (for/fold ([d (empty-db (string->edn schema-text) #:ids 'long)]) ([tx txs]) (db-with d tx)))))
(printf "Datalevin: ~a\nload: Datalevin ~a s, khana ~a s\n\n"
        (if jvm? "JVM (java -jar)" "native (dtlv)") (/ (round (/ dl-load 100)) 10.0) (/ (round (/ kh-load 100)) 10.0))

;; an answer, or 'timeout / (cons 'error message)
(define (dl-ask qs args)
  (set-box! err-lines '())
  ;; inputs are data: quoted, or Clojure would call (below ?a ?b) in a rules vector
  (define r (send (format "(datalevin.core/q (quote ~a) (datalevin.core/db conn) ~a)" qs
                          (string-join (for/list ([a args]) (format "(quote ~a)" a)) " "))))
  (cond [(string=? r "") (if (ormap (lambda (l) (regexp-match? #rx"(?i:took too long|timeout)" l)) (unbox err-lines))
                             'timeout
                             (cons 'error (string-join (reverse (unbox err-lines)) " ")))]
        [else (string->edn r)]))
(define (kh-ask qs args)
  (with-handlers ([exn:fail? (lambda (e) (if (regexp-match? #rx"too long" (exn-message e)) 'timeout (cons 'error (exn-message e))))])
    (apply q (string->edn qs) db (map string->edn args))))

(define (fmt x) (cond [(< x 1) (format "~a" (/ (round (* 100 x)) 100.0))]
                      [(< x 100) (format "~a" (/ (round (* 10 x)) 10.0))]
                      [else (format "~a" (round x))]))
(define (pct xs p) (let ([s (sort xs <)]) (list-ref s (min (sub1 (length s)) (exact-floor (* p (length s)))))))

;; ---------------------------------------------------------------- run

(define results
  (for/list ([qs generated] [i (in-naturals)])
    (define-values (dt da) (timed (lambda () (dl-ask qs '()))))
    (define-values (kt ka) (timed (lambda () (kh-ask qs '()))))
    (list i qs dt da kt ka)))

(define (summary label ts)
  (format "| ~a | ~a | ~a | ~a | ~a |" label (fmt (pct ts 0.5)) (fmt (pct ts 0.9)) (fmt (apply max ts)) (fmt (apply + ts))))
(define dl-ts (map caddr results))
(define kh-ts (map (lambda (r) (list-ref r 4)) results))
(define differ (filter (lambda (r) (not (equal? (list-ref r 3) (list-ref r 5)))) results))
(printf "80 generated queries, each asked once (ms):\n\n| | median | p90 | worst | total |\n|---|---|---|---|---|\n~a\n~a\n\n"
        (summary "Datalevin" dl-ts) (summary "khana" kh-ts))
(printf "faster: Datalevin ~a, khana ~a; timeouts: Datalevin ~a, khana ~a; answers differ: ~a\n\n"
        (count (lambda (r) (< (caddr r) (list-ref r 4))) results)
        (count (lambda (r) (> (caddr r) (list-ref r 4))) results)
        (count (lambda (r) (eq? (list-ref r 3) 'timeout)) results)
        (count (lambda (r) (eq? (list-ref r 5) 'timeout)) results)
        (length differ))
(printf "the 5 where khana is furthest behind (Datalevin ms, khana ms):\n")
(for ([r (take (sort results > #:key (lambda (r) (/ (+ 0.1 (list-ref r 4)) (+ 0.1 (caddr r))))) 5)])
  (printf "  ~a / ~a  ~a\n" (fmt (caddr r)) (fmt (list-ref r 4)) (list-ref r 1)))
(printf "the 5 where Datalevin is furthest behind:\n")
(for ([r (take (sort results > #:key (lambda (r) (/ (+ 0.1 (caddr r)) (+ 0.1 (list-ref r 4))))) 5)])
  (printf "  ~a / ~a  ~a\n" (fmt (caddr r)) (fmt (list-ref r 4)) (list-ref r 1)))
(for ([r differ])
  (printf "DIFFER #~a: Datalevin ~a, khana ~a\n  ~a\n" (car r) (list-ref r 3) (list-ref r 5) (list-ref r 1)))

(printf "\nwritten by hand (ms): | search | Datalevin | khana |\n")
(for ([hw handwritten])
  (define args (if (regexp-match? #rx"%" (cadr hw)) (list rules-text) '()))
  (define-values (dt da) (timed (lambda () (dl-ask (cadr hw) args))))
  (define-values (kt ka) (timed (lambda () (kh-ask (cadr hw) args))))
  (printf "| ~a | ~a | ~a |~a\n" (car hw) (fmt dt) (fmt kt) (if (equal? da ka) "" (format "  ANSWERS DIFFER: ~a / ~a" da ka))))

(void (send "(datalevin.core/close conn)"))
(close-output-port in)
(subprocess-kill proc #t)
(delete-directory/files dir #:must-exist? #f)
