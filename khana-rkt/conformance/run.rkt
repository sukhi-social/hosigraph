#lang racket/base
;; The meaning of the query language, pinned: 120 queries over a small world,
;; and the answers they must give.
;;
;;   racket conformance/run.rkt          the db in memory
;;   racket conformance/run.rkt --disk   the same db on disk (redb, through store/)
;;
;; The answers in expected.edn were taken, on 2026-12-01, from Datalevin
;; (dtlv 1.2.11), so that khana's Datalog means the same, and are kept as
;; khana's own.  A new query gets its answer written into expected.edn by
;; hand, after checking it.  An entry with :diverges carries khana's answer
;; where it chose differently, with the reason.
(require racket/list racket/set racket/match racket/file
         racket/runtime-path racket/string racket/math
         "../khana/main.rkt" (only-in "../khana/parse.rkt" query-find-spec))

(define-runtime-path here ".")
(define (here/ f) (build-path here f))
(define (read-file f) (call-with-input-file (here/ f) read-edn))

(define (K s) (kw s))
(define (entries) (vector->list (read-file "queries.edn")))
(define (get m k [d #f]) (hash-ref m (K k) d))

;; ---------------------------------------------------------------- compare

;; Sets, and the order of results that has no order, do not count.
(define (canon v)
  (cond [(set? v) (sort-values (map canon (set->list v)))]
        [(hash? v) (for/hash ([(k x) v]) (values k (if (vector? x) (sort-values (map canon (vector->list x))) (canon x))))]
        [(vector? v) (map canon (vector->list v))]
        [(list? v) (map canon v)]
        [else v]))

(define (same? a b)
  (cond [(and (real? a) (real? b))
         (or (= a b) (and (inexact? a) (inexact? b) (< (abs (- a b)) (* 1e-9 (max 1 (abs a))))))]
        [(and (list? a) (list? b)) (and (= (length a) (length b)) (andmap same? a b))]
        [(and (hash? a) (hash? b))
         (and (= (hash-count a) (hash-count b))
              (for/and ([(k x) a]) (and (hash-has-key? b k) (same? x (hash-ref b k)))))]
        [else (equal? a b)]))

(define (top-canon spec ordered? v)
  (define c (canon v))
  (if (and (not ordered?) (memq spec '(rel coll)) (list? c)) (sort-values c) c))

(define (compare-all [disk? #f])
  (define expected (for/hash ([r (vector->list (read-file "expected.edn"))]) (values (get r "id") r)))
  (define data (vector->list (read-file "data.edn")))
  (define d
    (cond
      [disk?
       (define path (make-temporary-file "khana-conformance-~a.redb"))
       (delete-file path)
       (plumber-add-flush! (current-plumber) (lambda (_) (when (file-exists? path) (delete-file path))))
       (db-with (open-db (path->string path) (read-file "schema.edn") #:ids 'long) data)]
      [else (db-with (empty-db (read-file "schema.edn") #:ids (quote long)) data)]))
  (define fails 0)
  (define n 0)
  (for ([e (entries)])
    (set! n (add1 n))
    (define id (get e "id"))
    (define exp (hash-ref expected id #f))
    (define args (vector->list (get e "args" (vector))))
    (define got
      (with-handlers ([exn:fail? (lambda (x) (cons 'error (exn-message x)))])
        (cons 'ok (apply q (get e "q") d args))))
    (define spec (with-handlers ([exn:fail? (lambda (_) 'rel)]) (query-find-spec (parse-query (get e "q")))))
    (define ordered? (get e "ordered" #f))
    (define diverges (get e "diverges"))
    (define verdict
      (cond
        [diverges
         (printf "KNOWN ~a: ~a\n" id diverges)
         (if (and (eq? (car got) 'ok)
                  (same? (top-canon spec ordered? (get e "khana")) (top-canon spec ordered? (cdr got))))
             #f
             (format "khana's own answer changed: ~a" (edn->string (cdr got))))]
        [(not exp) "no expected answer in expected.edn"]
        [(get exp "error")
         (if (eq? (car got) 'error) #f
             (format "should be refused (~a) but khana answered ~a" (get exp "error") (edn->string (cdr got))))]
        [(eq? (car got) 'error)
         (format "khana refused (~a); expected ~a" (cdr got) (edn->string (get exp "result")))]
        [(same? (top-canon spec ordered? (get exp "result")) (top-canon spec ordered? (cdr got))) #f]
        [else (format "\n    expected: ~a\n    khana:    ~a" (edn->string (get exp "result")) (edn->string (cdr got)))]))
    (when verdict
      (set! fails (add1 fails))
      (printf "FAIL ~a: ~a\n" id verdict)))
  (printf "~a of ~a answer as pinned\n" (- n fails) n)
  (exit (if (zero? fails) 0 1)))

(module+ main
  (match (current-command-line-arguments)
    [(vector) (compare-all)]
    [(vector "--disk") (compare-all #t)]
    [_ (displayln "usage: racket conformance/run.rkt [--disk]")]))
