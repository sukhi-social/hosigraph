#lang racket/base
;; khana-rkt behind the comparison protocol (../README.md).  usage: racket serve-rkt.rkt KHANA_DIR
(require racket/string net/base64)
(define dir (vector-ref (current-command-line-arguments) 0))
(define door (dynamic-require (build-path dir "embed.rkt") 'khana-door))
(define (dec s) (base64-decode (string->bytes/utf-8 s)))
(define (call name . args) (apply (door name) args))
(define handles (make-hash))            ; recorded handle -> ours
(define (ours h) (hash-ref handles h (lambda () -1)))
(define (opened h answer)
  (define m (regexp-match #rx#"^\\[:ok ([0-9]+)\\]" answer))
  (when m (hash-set! handles h (string->number (bytes->string/utf-8 (cadr m)))))
  (if m #"[:ok true]" answer))
(for ([line (in-lines)])
  (define f (string-split line "\t" #:trim? #f))
  (define h (cadr f))
  (define out
    (with-handlers ([exn:fail? (lambda (e) (string->bytes/utf-8 (format "[:error ~s]" (exn-message e))))])
      (case (car f)
        [("open") (opened h (call 'khana-open (dec (list-ref f 2)) (dec (list-ref f 3))))]
        [("open-file")
         (define path (bytes->string/utf-8 (dec (list-ref f 2))))
         (when (and (equal? (list-ref f 6) "0") (file-exists? path)) (delete-file path))
         (opened h (call 'khana-open-file (dec (list-ref f 2)) (dec (list-ref f 3)) (dec (list-ref f 4)) 0))]
        [("op") (call 'khana-op (ours h) (dec (list-ref f 2)))]
        [("transact") (call 'khana-transact (ours h) (dec (list-ref f 2)))]
        [("query") (call 'khana-query (ours h) (dec (list-ref f 2)) (dec (list-ref f 3)))]
        [("close") (call 'khana-close (ours h))]
        [else #"[:error \"unknown request\"]"])))
  (write-bytes (base64-encode out #""))
  (newline)
  (flush-output))
