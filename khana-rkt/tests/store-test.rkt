#lang racket/base
;; khana's store on redb (khana/redb.rkt, store/).  Skipped when the Rust
;; library is not built (cargo build --release in store/).
(require rackunit racket/file racket/list "../khana/redb.rkt")

(define (fresh name)
  (define p (make-temporary-file (string-append name "-~a.redb")))
  (delete-file p)
  (path->string p))
(define (k i) (integer->integer-bytes i 4 #f #t))

(when (store-available?)

  (test-case "write, read, range, delete, verify, reopen"
    (define path (fresh "basic"))
    (define st (store-open path))
    (store-write! st (for/list ([i 100]) (list 'put "ave" (k i) (bytes i))))
    (store-write! st (list (list 'del "ave" (k 5)) (list 'put "eav" #"x" #"y")) #:durable? #t)
    (check-equal? (store-get st "ave" (k 4)) (bytes 4))
    (check-false (store-get st "ave" (k 5)))
    (check-false (store-get st "nothing" (k 1)) "a table that does not exist has nothing")
    (check-equal? (map car (store-range st "ave" (k 0) (k 10) #:reverse? #t #:limit 3)) (list (k 9) (k 8) (k 7)))
    (check-equal? (length (store-range st "ave" #f #f #:limit 1000)) 99)
    (check-equal? (store-verify st) 100)
    (store-close st)
    (define st2 (store-open path))
    (check-equal? (store-get st2 "eav" #"x") #"y" "what was durable is there after reopening")
    (check-equal? (store-verify st2) 100)
    (store-close st2)
    (delete-file path))

  (test-case "a damaged record is caught when read, not returned"
    (define path (fresh "damage"))
    (define st (store-open path))
    (define marker #"KHANA-MARKER-VALUE-0123456789")
    (store-write! st (cons (list 'put "ave" #"the-key" marker)
                           (for/list ([i 1000]) (list 'put "ave" (k i) #"other"))) #:durable? #t)
    (store-close st)
    ;; find the stored value in the file, change one byte of it
    (define bs (file->bytes path))
    (define at (for/first ([i (in-range (- (bytes-length bs) (bytes-length marker)))]
                           #:when (equal? (subbytes bs i (+ i (bytes-length marker))) marker))
                 i))
    (check-true (exact-integer? at) "the value is in the file")
    (call-with-output-file path #:exists 'update
      (lambda (o) (file-position o (+ at 3)) (write-bytes #"#" o)))
    (define st2 (store-open path))
    (check-exn (lambda (e) (and (exn:khana-store? e) (eq? (exn:khana-store-kind e) 'corrupted)))
               (lambda () (store-get st2 "ave" #"the-key")))
    (check-exn (lambda (e) (and (exn:khana-store? e) (eq? (exn:khana-store-kind e) 'corrupted)))
               (lambda () (store-range st2 "ave" #f #f #:limit 2000)))
    (check-exn (lambda (e) (and (exn:khana-store? e) (eq? (exn:khana-store-kind e) 'corrupted)))
               (lambda () (store-verify st2)))
    (check-equal? (store-get st2 "ave" (k 7)) #"other" "the records that are whole still read")
    (store-close st2)
    (delete-file path))

  (test-case "a closed store says so"
    (define path (fresh "closed"))
    (define st (store-open path))
    (store-close st)
    (check-exn exn:khana-store? (lambda () (store-get st "ave" (k 1))))
    (delete-file path)))
