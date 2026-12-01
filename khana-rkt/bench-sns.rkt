#lang racket/base
;; Timelines at SNS scale: 2,000 actors, each following 100, and 100,000 notes.
;; Each query runs 5 times; the median is shown.  "ordinary" is the same query
;; with the time passed through identity, so the ordered read cannot be used.
;;   racket bench-sns.rkt          the db in memory
;;   racket bench-sns.rkt --disk   the db on disk (redb), in a temporary file
(require racket/list racket/string racket/sequence racket/file "khana/main.rkt")
(define disk? (member "--disk" (vector->list (current-command-line-arguments))))
(define the-path #f)
(define (start schema)
  (cond
    [disk?
     (define p (make-temporary-file "khana-bench-~a.redb"))
     (set! the-path (path->string p))
     (delete-file p)
     (plumber-add-flush! (current-plumber) (lambda (_) (when (file-exists? p) (delete-file p))))
     (open-db (path->string p) schema)]
    [else (empty-db schema)]))
(random-seed 11)
(define A 2000)
(define N 100000)
(define schema (string->edn "{:handle {:db/unique :db.unique/identity}
                              :follows {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}
                              :by {:db/valueType :db.type/ref}
                              :at {:db/valueType :db.type/long}
                              :by+at {:db/valueType :db.type/tuple :db/tupleAttrs [:by :at]}}"))
(define actors (for/list ([i A]) (hash (kw "db/id") (format "a~a" i) (kw "handle") (format "a~a" i))))
(define follows (for/list ([i A])
                  (hash (kw "db/id") (format "a~a" i)
                        (kw "follows") (for/list ([_ 100]) (format "a~a" (random A))))))
(define notes (for/list ([i N])
                (hash (kw "by") (vector-immutable (kw "handle") (format "a~a" (random A))) (kw "at") (+ 1800000000000 (* 1000 i) (random 1000)))))
(define t0 (current-inexact-milliseconds))
(define d (for/fold ([d (db-with (start schema) (append actors follows))])
                    ([chunk (in-slice 10000 notes)])
            (db-with d chunk)))
(printf "transact ~a actors, ~a follows, ~a notes: ~a ms\n" A (* 100 A) N (round (- (current-inexact-milliseconds) t0)))
(define me (q "[:find ?e . :where [?e :handle \"a1\"]]" d))

(define (median xs) (list-ref (sort xs <) (quotient (length xs) 2)))
(define (time-it f)
  (define-values (ms r)
    (for/fold ([ms '()] [r #f]) ([_ 5])
      (define t (current-inexact-milliseconds))
      (define r (f))
      (values (cons (- (current-inexact-milliseconds) t) ms) r)))
  (values (/ (round (* 10 (median ms))) 10) r))
(define (ordinary qs) (string-replace qs "[?n :at ?at]" "[?n :at ?t0] [(identity ?t0) ?at]"))

(define home "[:find ?n ?at :in $ ?me :where [?me :follows ?a] [?n :by ?a] [?n :at ?at] :order-by [?at :desc ?n :desc] :limit 20]")
(define page2 "[:find ?n ?at :in $ ?me ?before :where [?me :follows ?a] [?n :by ?a] [?n :at ?at] [(< ?at ?before)] :order-by [?at :desc ?n :desc] :limit 20]")
(define outbox "[:find ?n ?at :in $ ?a :where [?n :by ?a] [?n :at ?at] :order-by [?at :desc] :limit 20]")
(define global "[:find ?n ?at :where [?n :at ?at] :order-by [?at :desc] :limit 20]")
(define-values (_ first-page) (time-it (lambda () (q home d me))))
(define before (vector-ref (last first-page) 1))
(define home-prepared (prepare home))
(for ([c (list (list "home, newest 20" home (list me))
               (list "home, next page" page2 (list me before))
               (list "one actor's newest 20" outbox (list me))
               (list "whole server, newest 20" global '()))])
  (define-values (fast r1) (time-it (lambda () (apply q (cadr c) d (caddr c)))))
  (define-values (slow r2) (time-it (lambda () (apply q (ordinary (cadr c)) d (caddr c)))))
  (printf "~a: ~a ms (ordinary ~a ms)~a\n" (car c) fast slow (if (equal? r1 r2) "" "  ANSWERS DIFFER")))
(define-values (p _2) (time-it (lambda () (home-prepared d me))))
(printf "home, prepared: ~a ms\n" p)

;; on disk: each query once right after opening the file again, with nothing
;; in khana's caches (the OS may still have the file's pages)
(when disk?
  (close-db d)
  (for ([c (list (list "home, newest 20" home (list me))
                 (list "home, next page" page2 (list me before))
                 (list "one actor's newest 20" outbox (list me))
                 (list "whole server, newest 20" global '()))])
    (define d2 (open-db the-path))
    (define t (current-inexact-milliseconds))
    (apply q (cadr c) d2 (caddr c))
    (printf "~a, first run after opening: ~a ms\n" (car c) (/ (round (* 10 (- (current-inexact-milliseconds) t))) 10))
    (close-db d2)))
