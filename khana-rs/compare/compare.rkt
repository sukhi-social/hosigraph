#lang racket/base
;; Replay a recorded khana log against two khanas and compare the answers.
;; usage: racket compare.rkt KHANA_DIR LOG "command A" "command B"
;; exit status: 0 all the same, 1 some differ
(require racket/string racket/list net/base64 racket/file racket/system)
(define-values (dir log cmd-a cmd-b)
  (let ([v (current-command-line-arguments)])
    (values (vector-ref v 0) (vector-ref v 1) (vector-ref v 2) (vector-ref v 3))))
(define string->edn (dynamic-require (build-path dir "edn.rkt") 'string->edn))

(define (dec s) (bytes->string/utf-8 (base64-decode (string->bytes/utf-8 s))))
(define (enc s) (bytes->string/utf-8 (base64-encode (string->bytes/utf-8 s) #"")))

;; each side gets its own directory; the same recorded path is the same file again
(struct side (name in out work paths [ns #:mutable]))
(define (start name cmd)
  (define-values (p out in err) (subprocess #f #f (current-error-port) "/bin/sh" "-c" (string-append "exec " cmd)))
  (side name in out (make-temporary-file "khana-~a" 'directory) (make-hash) 0))
(define (local s path)
  (hash-ref! (side-paths s) path
             (lambda () (path->string (build-path (side-work s) (format "~a.redb" (hash-count (side-paths s))))))))
(define (for-side s f)
  (case (car f)
    [("open-file") (list-set f 2 (enc (local s (dec (list-ref f 2)))))]
    [("op")
     (define req (dec (list-ref f 2)))
     (define m (regexp-match #rx":path \"([^\"]*)\"" req))
     (if (and m (regexp-match? #rx":copy-to" req))
         (list-set f 2 (enc (string-replace req (cadr m) (local s (cadr m)))))
         f)]
    [else f]))
(define (ask s f)
  (define t0 (current-inexact-milliseconds))
  (write-string (string-join (for-side s f) "\t") (side-in s))
  (newline (side-in s))
  (flush-output (side-in s))
  (define line (read-line (side-out s)))
  (set-side-ns! s (+ (side-ns s) (- (current-inexact-milliseconds) t0)))
  (when (eof-object? line) (error 'compare "~a stopped answering at: ~a" (side-name s) (car f)))
  (dec line))

;; one spelling for one value: sets and maps in a fixed order
(define (key x) (format "~s" x))
(define (canon x)
  (cond
    [(set-like x) => (lambda (l) (cons 'set (sort (map canon l) string<? #:key key)))]
    [(hash? x) (cons 'map (sort (for/list ([(k v) (in-hash x)]) (list (canon k) (canon v))) string<? #:key key))]
    [(vector? x) (for/vector ([y (in-vector x)]) (canon y))]
    [(list? x) (map canon x)]
    [(struct? x) (struct->vector x)]
    [else x]))
(define generic-set? (dynamic-require 'racket/set 'set?))
(define set->list* (dynamic-require 'racket/set 'set->list))
(define (set-like x) (and (not (hash? x)) (not (list? x)) (generic-set? x) (set->list* x)))

(define (unordered rows)
  (cond [(vector? rows) (cons 'rows (sort (vector->list rows) string<? #:key key))]
        [(list? rows) (cons 'rows (sort rows string<? #:key key))]
        [else rows]))
(define (one-number? x y)
  (and (vector? x) (vector? y) (= (vector-length x) (vector-length y))
       (for/and ([a (in-vector x)] [b (in-vector y)])
         (if (and (real? a) (real? b)) (= a b) (equal? a b)))))
;; in every sequence, neighbouring rows that differ only in how a number is kept are put in one order
(define (settle x)
  (cond
    [(vector? x)
     (define items (for/list ([y (in-vector x)]) (settle y)))
     (let loop ([items items] [out '()])
       (cond
         [(null? items) (apply vector (reverse out))]
         [else
          (define-values (run rest)
            (splitf-at (cdr items) (lambda (y) (one-number? (car items) y))))
          (loop rest (append (reverse (sort (cons (car items) run) string<? #:key key)) out))]))]
    [(list? x) (map settle x)]
    [else x]))

(define (normalise f text)
  (cond
    [(regexp-match? #rx"^\\[:error" text) (if (regexp-match? #rx"unique constraint" text) text 'error)]
    [else
     (define v (settle (canon (string->edn text))))
     (define req (and (member (car f) '("op" "query")) (dec (list-ref f 2))))
     (cond
       [(not (and req (vector? v) (= (vector-length v) 2))) v]
       [(regexp-match? #rx":op :datoms[ ,}]" req) (vector (vector-ref v 0) (unordered (vector-ref v 1)))]
       [(regexp-match? #rx":op :page[ ,}]" req)
        (define page (vector-ref v 1))
        (define rows (vector->list (vector-ref page 0)))
        ;; the entities stay in order; only the datoms of one entity may change places
        (vector (vector-ref v 0) (map (lambda (r) (vector-ref r 0)) rows) (unordered (vector-ref page 0)) (vector-ref page 1))]
       [(equal? (car f) "query") (if (regexp-match? #rx":order-by" req) v (vector (vector-ref v 0) (unordered (vector-ref v 1))))]
       [(regexp-match? #rx":op :query-many" req)
        (define qs (vector->list (hash-ref (string->edn req) (string->keyword "qs"))))
        (define answers (vector-ref v 1))
        (vector (vector-ref v 0)
                (for/list ([q (in-list qs)] [a (in-vector (if (vector? answers) answers (vector)))])
                  (if (regexp-match? #rx":order-by" (vector-ref q 0)) a (unordered a))))]
       [(and (regexp-match? #rx":op :query[ ,}]" req) (not (regexp-match? #rx":order-by" req)))
        (vector (vector-ref v 0) (unordered (vector-ref v 1)))]
       [else v])]))

(define (label f)
  (if (equal? (car f) "op")
      (let ([m (regexp-match #rx":op :([a-z-]+)" (dec (list-ref f 2)))]) (if m (cadr m) "op"))
      (car f)))
(define (short s) (if (> (string-length s) 300) (string-append (substring s 0 300) "…") s))

(define a (start "A" cmd-a))
(define b (start "B" cmd-b))
(define total (make-hash))
(define differ (make-hash))
(define shown 0)
(define errors-a 0)
(define respelled 0)
(for ([line (in-lines (open-input-file log))] [n (in-naturals 1)])
  (define f (string-split line "\t" #:trim? #f))
  (define ra (ask a f))
  (define rb (ask b f))
  (define l (label f))
  (hash-update! total l add1 0)
  (when (regexp-match? #rx"^\\[:error" ra) (set! errors-a (add1 errors-a)))
  (define same (and (not (regexp-match? #rx"not implemented" rb))
                    (or (equal? ra rb) (equal? (normalise f ra) (normalise f rb)))))
  ;; SHOW_ERRORS=1: every error either side answers, to see that they are the same refusal
  (when (and (getenv "SHOW_ERRORS") (or (regexp-match? #rx"^\\[:error" ra) (regexp-match? #rx"^\\[:error" rb)))
    (printf "error at line ~a\n  A: ~a\n  B: ~a\n" n (short ra) (short rb)))
  (when (and same (not (equal? ra rb))) (set! respelled (add1 respelled)))
  (unless same
    (hash-update! differ l add1 0)
    (when (< shown 5)
      (set! shown (add1 shown))
      (printf "--- line ~a (~a)\n~a\n  A: ~a\n  B: ~a\n"
              n l (short (if (member (car f) '("op" "query" "transact")) (dec (list-ref f 2)) (car f))) (short ra) (short rb)))))
(printf "\n~a\n" (path->string (let-values ([(_ name __) (split-path log)]) name)))
(for ([l (in-list (sort (hash-keys total) string<?))])
  (printf "  ~a: ~a requests, ~a differ\n" l (hash-ref total l) (hash-ref differ l 0)))
(printf "  errors answered by A: ~a\n" errors-a)
(printf "  same only after normalising: ~a\n" respelled)
(printf "  time: A ~a s, B ~a s\n" (/ (round (/ (side-ns a) 100)) 10.0) (/ (round (/ (side-ns b) 100)) 10.0))
(for ([s (list a b)]) (close-output-port (side-in s)) (delete-directory/files (side-work s) #:must-exist? #f))
(exit (if (zero? (hash-count differ)) 0 1))
