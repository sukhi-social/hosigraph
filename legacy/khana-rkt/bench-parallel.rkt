#lang racket/base
;; Racket 9's parallel threads beside the reader places: the same questions as bench-embed.rkt, on a khana on
;; disk, answered (a) one by one on this thread, (b) by N reader places (khana-query-async, as hosigraph reads
;; today: each request and each answer is copied between places), and (c) by N parallel threads of this place
;; (thread #:pool), each with its own view of the store (db-view), sharing the heap, so nothing is copied.
;; Every answer of (b) and (c) is checked against (a).
;;   racket bench-parallel.rkt [people] [questions] [range|short]          (Racket 9.0 or later)
;; range: the people of a city in an age band, counted (some ms each); short: one person's age, by handle
(require racket/file racket/place racket/list racket/string racket/sequence
         "khana/embed.rkt" "khana/embed-wire.rkt" "khana/main.rkt" "khana/store.rkt")

(define args (current-command-line-arguments))
(define people (if (> (vector-length args) 0) (string->number (vector-ref args 0)) 20000))
(define asks (if (> (vector-length args) 1) (string->number (vector-ref args 1)) 2000))
(define kind (if (> (vector-length args) 2) (string->symbol (vector-ref args 2)) 'range))

(define (value-of b) (vector-ref (string->edn (bytes->string/utf-8 b)) 1))
(define schema #"{:person/handle {:db/unique :db.unique/identity} :person/age {} :person/city {}}")
;; range: reads a range, then entities; short: one lookup by a unique value
(define query
  (case kind
    [(range) #"[:find (count ?p) . :in $ ?c ?lo ?hi :where [?p :person/city ?c] [?p :person/age ?a] [(>= ?a ?lo)] [(< ?a ?hi)]]"]
    [(short) #"[:find ?a . :in $ ?h :where [?p :person/handle ?h] [?p :person/age ?a]]"]
    [else (error 'bench-parallel "range or short, not ~a" kind)]))
(define (args-of i)
  (string->bytes/utf-8
   (case kind
     [(range) (format "[\"c~a\" ~a ~a]" (modulo i 20) (modulo i 50) (+ 30 (modulo i 50)))]
     [else (format "[\"p~a\"]" (modulo (* i 7919) people))])))

(define path (let ([p (make-temporary-file "bench-parallel-~a.redb")]) (delete-file p) (path->bytes p)))
(let ([h (value-of (khana-open-file path schema #"" 0))])
  (for ([chunk (in-slice 1000 (range people))])
    (khana-transact h (string->bytes/utf-8
                       (string-append "[" (string-join (for/list ([i chunk])
                                                         (format "{:person/handle \"p~a\" :person/age ~a :person/city \"c~a\"}"
                                                                 i (modulo (* i 7) 100) (modulo i 20))) " ") "]"))))
  (void (khana-close h)))

(define (ms thunk) (define t0 (current-inexact-milliseconds)) (thunk) (- (current-inexact-milliseconds) t0))
(define (row label t) (printf "  ~a ~a ms   ~a µs/question\n" label (~r0 t) (~r0 (/ (* 1000 t) asks))))
(define (~r0 x) (number->string (round (inexact->exact (round x)))))

;; (a) one by one: also the answers to check against
(define expected (make-vector asks #f))
(let ([h (value-of (khana-open-file path #"" #"" 0))])
  (for ([i 20]) (khana-query h query (args-of i)))   ; warm
  (printf "~a people, ~a ~a questions (Racket ~a)\n" people asks kind (version))
  (row "one by one:          " (ms (lambda () (for ([i asks]) (vector-set! expected i (khana-query h query (args-of i)))))))
  (void (khana-close h)))

(define (check! i got who)
  (unless (equal? got (vector-ref expected i))
    (error 'bench-parallel "~a: question ~a answered ~s, not ~s" who i got (vector-ref expected i))))

(define counts '(1 2 4 8))

;; (b) reader places
(for ([n counts])
  (define h (value-of (khana-open-file path #"" #"" n)))
  (define-values (mine theirs) (place-channel))
  (define (run k check?)
    (for ([i k]) (khana-query-async/channel h query (args-of i) theirs i))
    (for ([_ k]) (define m (place-channel-get mine)) (when check? (check! (car m) (cdr m) "places"))))
  (run (* 20 n) #f)                                                         ; warm each reader
  (row (format "~a reader place~a:   " n (if (= n 1) " " "s")) (ms (lambda () (run asks #t))))
  (void (khana-close h)))

;; (c) parallel threads: each takes the next question from a shared counter, on a view of its own
(for ([n counts])
  (define d (open-db (bytes->string/utf-8 path) (hash)))
  (define addr (db-store-address d))
  (define next (box 0))
  (define (take!) (let loop () (define i (unbox next))
                    (cond [(>= i asks) #f] [(box-cas! next i (add1 i)) i] [else (loop)])))
  (define pool (make-parallel-thread-pool n))
  (define ready (make-semaphore 0))
  (define go (make-semaphore 0))
  (define (worker)
    (define v (db-view addr (bytes->string/utf-8 path)))
    (for ([i 20]) (ask v query (args-of i)))                                 ; warm, before the clock
    (semaphore-post ready)
    (semaphore-wait go)
    (let loop () (define i (take!)) (when i (check! i (ask v query (args-of i)) "threads") (loop)))
    (close-db v))
  (define ts (for/list ([_ n]) (thread worker #:pool pool)))
  (for ([_ n]) (semaphore-wait ready))
  (define t (ms (lambda () (for ([_ n]) (semaphore-post go)) (for-each thread-wait ts))))
  (row (format "~a parallel thread~a:" n (if (= n 1) " " "s")) t)
  (parallel-thread-pool-close pool)
  (close-db d))
(delete-file (bytes->path path))
