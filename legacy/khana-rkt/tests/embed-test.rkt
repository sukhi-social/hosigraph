#lang racket/base
;; The host's door (khana/embed.rkt), on a khana in memory and on disk, with
;; reader places answering beside the writes.  The disk part is skipped when
;; the Rust library is not built (cargo build --release in store/).
(require rackunit racket/file racket/place racket/list racket/string
         "../khana/embed.rkt" "../khana/main.rkt" "../khana/redb.rkt" ffi/unsafe/vm)

(define (fresh name)
  (define p (make-temporary-file (string-append name "-~a.redb")))
  (delete-file p)
  (path->bytes p))

(define (ok? b) (string-prefix? (bytes->string/utf-8 b) "[:ok "))
(define (value-of b)
  (define v (string->edn (bytes->string/utf-8 b)))
  (check-equal? (vector-ref v 0) (kw "ok") (bytes->string/utf-8 b))
  (vector-ref v 1))
(define (error-of b)
  (define v (string->edn (bytes->string/utf-8 b)))
  (check-equal? (vector-ref v 0) (kw "error") (bytes->string/utf-8 b))
  (vector-ref v 1))

(define schema #"{:person/handle {:db/unique :db.unique/identity} :person/age {}}")
(define (person i) (format "{:person/handle \"p~a\" :person/age ~a}" i i))
(define count-q #"[:find (count ?p) . :where [?p :person/handle]]")
(define age-q #"[:find ?a . :in $ ?h :where [?p :person/handle ?h] [?p :person/age ?a]]")

(test-case "a khana in memory: write, ask, and no readers to ask"
  (define h (value-of (khana-open schema #"uuidv7")))
  (check-true (ok? (khana-transact h (string->bytes/utf-8 (format "[~a]" (person 1))))))
  (check-equal? (value-of (khana-query h age-q #"[\"p1\"]")) 1)
  (define-values (ch _) (place-channel))
  (check-regexp-match #rx"no readers" (error-of (khana-query-async/channel h count-q #"[]" ch 1)))
  (check-true (ok? (khana-close h)))
  (check-regexp-match #rx"no khana" (error-of (khana-query h count-q #"[]"))))

(when (store-available?)
  (test-case "a khana on disk: readers answer what was committed before they were asked, beside the writes"
    (define path (fresh "embed"))
    (define h (value-of (khana-open-file path schema #"" 3)))
    (define-values (mine theirs) (place-channel))
    (define (ask-async q args tag) (check-equal? (value-of (khana-query-async/channel h q args theirs tag)) tag))
    (define (answers n) (for/hash ([_ n]) (define m (place-channel-get mine)) (values (car m) (cdr m))))
    ;; each write, then a question to the readers: every answer counts at least what was written before it was asked
    (for ([i (in-range 1 41)])
      (check-true (ok? (khana-transact h (string->bytes/utf-8 (format "[~a]" (person i))))))
      (ask-async count-q #"[]" i))
    (define got (answers 40))
    (for ([i (in-range 1 41)])
      (check-true (>= (value-of (hash-ref got i)) i) (format "answer ~a" i)))
    ;; many at once, all come back, each to its own tag, right
    (for ([i (in-range 1 201)]) (ask-async age-q (string->bytes/utf-8 (format "[\"p~a\"]" (add1 (modulo i 40)))) i))
    (define got2 (answers 200))
    (check-equal? (sort (hash-keys got2) <) (range 1 201))
    (for ([i (in-range 1 201)]) (check-equal? (value-of (hash-ref got2 i)) (add1 (modulo i 40))))
    ;; a bad question is an answer too, and the readers go on
    (ask-async #"[:find ?x :where]" #"[]" 7)
    (check-true (string? (error-of (cdr (place-channel-get mine)))))
    (ask-async count-q #"[]" 8)
    (check-equal? (value-of (cdr (place-channel-get mine))) 40)
    ;; the synchronous door reads the same
    (check-equal? (value-of (khana-query h count-q #"[]")) 40)
    (check-regexp-match #rx"integer tag" (error-of (khana-query-async/channel h count-q #"[]" theirs 'x)))
    (check-regexp-match #rx"C function" (error-of (khana-query-async h count-q #"[]" theirs 1)))
    ;; closing waits for the readers, so the file opens again with all of it
    (ask-async count-q #"[]" 9)
    (check-true (ok? (khana-close h)))
    (check-equal? (value-of (cdr (place-channel-get mine))) 40)
    (define h2 (value-of (khana-open-file path #"" #"" 0)))
    (check-equal? (value-of (khana-query h2 count-q #"[]")) 40)
    (check-regexp-match #rx"no readers" (error-of (khana-query-async/channel h2 count-q #"[]" theirs 1)))
    ;; one opener at a time
    (check-regexp-match #rx"already open" (error-of (khana-open-file path #"" #"" 0)))
    (check-true (ok? (khana-close h2)))
    ;; the file keeps its kind of ids: asking for another one is refused
    (check-regexp-match #rx"keeps uuidv7 ids" (error-of (khana-open-file path #"" #"long" 2)))
    (delete-file (bytes->path path)))

  (test-case "a view reads, and does not write or close the file"
    (define path (bytes->string/utf-8 (fresh "view")))
    (define d (open-db path (string->edn (bytes->string/utf-8 schema))))
    (define d1 (db-with d (list (string->edn (person 1)))))
    (define v (db-view (db-store-address d1) path))
    (check-equal? (q (bytes->string/utf-8 count-q) v) 1)
    (check-exn #rx"only reads" (lambda () (transact v (list (string->edn (person 2))))))
    (define d2 (db-with d1 (list (string->edn (person 2)))))
    (check-eq? (db-view-newest v (db-max-tx v)) v)
    (define v2 (db-view-newest v))
    (check-equal? (q (bytes->string/utf-8 count-q) v2) 2)
    (close-db v2)
    ;; the file is still open for its opener
    (check-equal? (q (bytes->string/utf-8 count-q) (db-with d2 (list (string->edn (person 3))))) 3)
    (close-db d2)
    (delete-file path)))

;; Each write makes a db value holding a read snapshot, and a snapshot keeps redb from using again
;; the pages freed after it. A finalizer closes it when the collector gets to it, which in a C host
;; can be long after. The door closes what its writes leave behind: here no collection runs, so
;; nothing else would.
(when (and (store-available?) (eq? (system-type 'vm) 'chez-scheme))
  (test-case "a khana on disk: writes do not leave snapshots that make the file grow"
    (define path (fresh "grow"))
    (define h (value-of (khana-open-file path schema #"" 0)))
    (define (batch b)
      (string->bytes/utf-8
       (format "[~a]" (string-join (for/list ([i 200]) (person (+ i (* 200 b)))) " "))))
    (vm-eval '(define kept-handler (collect-request-handler)))
    (vm-eval '(collect-request-handler void))
    (for ([b 100]) (check-true (ok? (khana-transact h (batch b)))))
    (vm-eval '(collect-request-handler kept-handler))
    (define size (file-size (bytes->path path)))
    (printf "~a MB after 20,000 entities\n" (quotient size 1048576))
    (check-true (< size (* 40 1024 1024)) (format "~a bytes" size))
    (check-equal? (value-of (khana-query h count-q #"[]")) 20000)
    (check-true (ok? (khana-close h)))
    (delete-file (bytes->path path))))
