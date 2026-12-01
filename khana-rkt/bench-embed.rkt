#lang racket/base
;; The host's door on disk: N questions asked one by one (khana-query, on the
;; calling thread) and the same N given to reader places (khana-query-async),
;; with 1, 2 and 4 readers.  racket bench-embed.rkt [people] [questions]
(require racket/file racket/place racket/list racket/string racket/sequence "khana/embed.rkt" "khana/main.rkt")

(define args (current-command-line-arguments))
(define people (if (> (vector-length args) 0) (string->number (vector-ref args 0)) 20000))
(define asks (if (> (vector-length args) 1) (string->number (vector-ref args 1)) 400))

(define (value-of b) (vector-ref (string->edn (bytes->string/utf-8 b)) 1))
(define schema #"{:person/handle {:db/unique :db.unique/identity} :person/age {} :person/city {}}")
;; one question: the people of a city in an age band, counted (reads a range, then entities)
(define (question i)
  (values #"[:find (count ?p) . :in $ ?c ?lo ?hi :where [?p :person/city ?c] [?p :person/age ?a] [(>= ?a ?lo)] [(< ?a ?hi)]]"
          (string->bytes/utf-8 (format "[\"c~a\" ~a ~a]" (modulo i 20) (modulo i 50) (+ 30 (modulo i 50))))))

(define path (let ([p (make-temporary-file "bench-embed-~a.redb")]) (delete-file p) (path->bytes p)))
(let ([h (value-of (khana-open-file path schema #"" 0))])
  (for ([chunk (in-slice 1000 (range people))])
    (khana-transact h (string->bytes/utf-8
                       (string-append "[" (string-join (for/list ([i chunk])
                                                         (format "{:person/handle \"p~a\" :person/age ~a :person/city \"c~a\"}"
                                                                 i (modulo (* i 7) 100) (modulo i 20))) " ") "]"))))
  (void (khana-close h)))

(define (ms thunk) (define t0 (current-inexact-milliseconds)) (thunk) (- (current-inexact-milliseconds) t0))

(let ([h (value-of (khana-open-file path #"" #"" 0))])
  (for ([i 20]) (define-values (q a) (question i)) (khana-query h q a))   ; warm
  (define t (ms (lambda () (for ([i asks]) (define-values (q a) (question i)) (khana-query h q a)))))
  (printf "~a people, ~a questions\n  one by one:  ~a ms\n" people asks (round t))
  (void (khana-close h)))

(for ([readers '(1 2 4)])
  (define h (value-of (khana-open-file path #"" #"" readers)))
  (define-values (mine theirs) (place-channel))
  (define (run n) (for ([i n]) (define-values (q a) (question i)) (khana-query-async/channel h q a theirs i))
                  (for ([i n]) (place-channel-get mine)))
  (run (* 20 readers))                                                       ; warm each reader
  (printf "  ~a reader~a:   ~a ms\n" readers (if (= readers 1) " " "s") (round (ms (lambda () (run asks)))))
  (void (khana-close h)))
(delete-file (bytes->path path))
