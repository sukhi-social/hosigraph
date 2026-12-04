#lang racket/base
;; Readers of khana/embed.rkt as Racket 9's parallel threads (an experiment; issue #58), in place of reader places.
;;
;; A reader place has a heap of its own: every request is copied to it, and every answer is copied back (into a
;; malloc'ed buffer, then again by the host).  A parallel thread runs on an OS thread of its own too, but in the
;; opener's place, sharing its heap: the request is handed over as it is, and the answer goes to the host's reply
;; function straight from the bytes the query made (one copy, the host's).
;;
;;   (start-thread-readers! n)                 ; the pool grows to n readers (never shrinks)
;;   (thread-readers-send! where job reply tag); as a reader place takes it (khana/embed-reader.rkt)
;;   (thread-readers-close! h head)            ; every request of khana h answered, its views let go
;;
;; where, job, reply and tag are what embed-reader.rkt is given.  Each reader keeps a view of every khana it has
;; read (db-view), as a reader place does, and lets a stale one go.  Racket 9.0 or later (thread #:pool).
(require racket/fixnum racket/place ffi/unsafe "main.rkt" "embed-wire.rkt" "hosi.rkt")

(provide start-thread-readers! thread-readers-send! thread-readers-close! thread-reader-count)

(define tick 0.01)                    ; s, as embed-reader.rkt
(define idle-ticks 100)

;; ------------------------------------------------------------------ the queue
;; one queue for every reader: a list in a box (pushed and taken with box-cas!, no lock), and a semaphore that
;; counts what is in it.  Taken newest first; under load that is unfair, and a reader takes the oldest when it
;; can (reverse a short list): see take!.
;;
;; The semaphore is the system's (POSIX), not Racket's.  A parallel thread that waits in Racket's sync is woken by
;; the scheduler of its place, which runs on the place's main thread; in a C host that thread sleeps in C between
;; calls, so a reader waiting on a Racket semaphore is never woken (seen: every reader parked, the caller waiting
;; for an answer for ever).  A wait on the system's semaphore is woken by the system.  It is a #:blocking? call,
;; so the thread is deactivated while it waits, and does not hold up a collection.
(define queue (box '()))

(define libc (ffi-lib #f))
(define-cstruct _timespec ([sec _long] [nsec _long]))
(define sem-init (get-ffi-obj "sem_init" libc (_fun _pointer _int _uint -> _int)))
(define sem-post (get-ffi-obj "sem_post" libc (_fun _pointer -> _int)))
(define sem-timedwait (get-ffi-obj "sem_timedwait" libc (_fun #:blocking? #t _pointer _timespec-pointer -> _int)))
(define clock-gettime (get-ffi-obj "clock_gettime" libc (_fun _int _timespec-pointer -> _int)))
(define items (let ([p (malloc 64 'raw)]) (sem-init p 0 0) p))   ; sem_t is 32 bytes on Linux x86_64 and arm64

;; wait for an item for at most `seconds` (#f: a long while): #t when one was taken from the count
(define (wait-item seconds)
  (define ts (make-timespec 0 0))
  (clock-gettime 0 ts)                                ; CLOCK_REALTIME, as sem_timedwait wants
  (define ns (+ (* (timespec-sec ts) 1000000000) (timespec-nsec ts)
                (inexact->exact (round (* 1e9 (or seconds 1.0))))))
  (set-timespec-sec! ts (quotient ns 1000000000))
  (set-timespec-nsec! ts (remainder ns 1000000000))
  (zero? (sem-timedwait items ts)))

(define (push! m)
  (let loop ()
    (define q (unbox queue))
    (unless (box-cas! queue q (cons m q)) (loop)))
  (sem-post items))

;; the oldest request, or #f when another reader took the last one first (the count has more posts than
;; requests: a close wakes every reader)
(define (take!)
  (let loop ()
    (define q (unbox queue))
    (cond
      [(null? q) #f]
      [(null? (cdr q)) (if (box-cas! queue q '()) (car q) (loop))]
      [else
       ;; the oldest: the last of the list
       (define rev (reverse q))
       (if (box-cas! queue q (reverse (cdr rev))) (car rev) (loop))])))

;; ------------------------------------------------------------------ answering
;; The bytes go to the host as they are: the call is not #:blocking?, so no collection can move them while the host
;; copies them (it copies and returns at once, see khana_host.c's reply).
(define c-reply-type (_fun _int64 _bytes _size -> _void))
(define c-reply-lost (_fun _int64 _pointer _size -> _void))

(define (deliver reply tag bytes)
  (cond
    [(exact-integer? reply) ((cast reply _intptr c-reply-type) tag bytes (bytes-length bytes))]
    [(place-channel? reply) (place-channel-put reply (cons tag bytes))]   ; Racket hosts and the tests
    [else (error 'khana "a reply is a C function's address or a procedure")]))

(define (deliver/always reply tag bytes)
  (with-handlers ([exn:fail?
                   (lambda (_)
                     (when (exact-integer? reply)
                       (with-handlers ([exn:fail? void]) ((cast reply _intptr c-reply-lost) tag #f 0))))])
    (deliver reply tag bytes)))

;; ------------------------------------------------------------------ readers
(define pool #f)
(define readers '())                  ; the threads
(define readers-lock (make-semaphore 1))
(define (thread-reader-count) (length readers))

;; views: handle -> (cons view head), each reader's own
(define (drop-view! views h)
  (define vh (hash-ref views h #f))
  (when vh (with-handlers ([exn:fail? void]) (close-db (car vh))))
  (hash-remove views h))
(define (drop-stale views)
  (for/fold ([views views]) ([(h vh) (in-hash views)])
    (define head (cdr vh))
    (if (or (fx= (fxvector-ref head 1) 1) (not (fx= (fxvector-ref head 0) (db-max-tx (car vh)))))
        (drop-view! views h)
        views)))
(define (drop-all views)
  (for ([vh (in-hash-values views)]) (with-handlers ([exn:fail? void]) (close-db (car vh))))
  (hasheqv))

(define (reader started)
  ;; running on an OS thread of the pool: from here on, this thread waits only in the system's waits (see the
  ;; queue), and does not need the scheduler of the place
  (semaphore-post started)
  (let loop ([views (hasheqv)] [idle 0])
    ;; mail first: (vector 'drop h ack) asks to let the view of khana h go (a close; it also posts the system
    ;; semaphore once for each reader, to wake them)
    (define mail (thread-try-receive))
    (define got? (and (not mail) (wait-item (if (zero? (hash-count views)) #f tick))))
    (cond
      [mail
       (define views2 (drop-view! views (vector-ref mail 1)))
       (semaphore-post (vector-ref mail 2))
       (loop views2 idle)]
      [(not got?) (if (>= (add1 idle) idle-ticks) (loop (drop-all views) 0) (loop (drop-stale views) (add1 idle)))]
      [(take!) => (lambda (m) (loop (answer-one! views m) 0))]
      [else (loop views idle)])))   ; a wake-up from a close, or another reader was first

(define (answer-one! views m)
  (let ()
       (define where (vector-ref m 0))
       (define h (vector-ref where 0))
       (define head (vector-ref where 3))
       (define inflight (vector-ref where 4))
       (define v2
         (cond
           [(fx= (fxvector-ref head 1) 1) (exn:fail (format "khana ~a is closed" h) (current-continuation-marks))]
           [else
            (with-handlers ([exn:fail? values])
              (define vh (hash-ref views h #f))
              (if vh (db-view-newest (car vh) (fxvector-ref head 0))
                  (db-view (vector-ref where 1) (vector-ref where 2))))]))
       (define views2 (if (exn? v2) views (hash-set views h (cons v2 head))))
       (define bytes
         (if (exn? v2)
             (failure (exn-message v2))
             (with-handlers ([exn:fail? (lambda (e) (failure (exn-message e)))])
               (define job (vector-ref m 1))
               (case (vector-ref job 0)
                 [(q) (ask v2 (vector-ref job 1) (vector-ref job 2))]
                 [(op) (answer (hosi-out (hosi-read v2 (hosi-in (string->edn (vector-ref job 1))))))]))))
       (deliver/always (vector-ref m 2) (vector-ref m 3) bytes)
       ;; answered: the close may go on when this was the last
       (let dec () (define n (unbox inflight)) (unless (box-cas! inflight n (sub1 n)) (dec)))
       (drop-stale views2)))

;; (experiment) KHANA_TRIP=bytes: how much is allocated between collections, and KHANA_GC_LOG=1: count them
(require ffi/unsafe/vm)
(let ([t (string->number (or (getenv "KHANA_TRIP") ""))]) (when t (vm-eval `(collect-trip-bytes ,(string->number t)))))
(when (getenv "KHANA_GC_LOG")
  (define r (make-log-receiver (current-logger) 'debug 'GC))
  (define n (box 0)) (define ms (box 0.0)) (define worst (box 0.0))
  (void (thread (lambda () (let loop ()
                             (define v (sync r))
                             (define d (vector-ref v 2))
                             (when (gc-info? d)
                               (define t (- (gc-info-end-time d) (gc-info-start-time d)))
                               (set-box! n (add1 (unbox n))) (set-box! ms (+ (unbox ms) t)) (set-box! worst (max (unbox worst) t)))
                             (loop)))))
  (void (plumber-add-flush! (current-plumber)
                            (lambda (_) (eprintf "GC: ~a collections, ~a ms, the longest ~a ms\n" (unbox n) (unbox ms) (unbox worst))))))
(struct gc-info (mode pre-amount pre-admin-amount code-amount post-amount post-admin-amount
                      start-process-time end-process-time start-time end-time) #:prefab)

(define (start-thread-readers! n)
  (call-with-semaphore readers-lock
    (lambda ()
      (unless pool (set! pool (make-parallel-thread-pool n)))
      ;; A new parallel thread is put on an OS thread of the pool by the place's scheduler, which runs only while
      ;; the main thread runs Racket.  In a C host that is during a call, not between calls: so wait here, in the
      ;; call, until every new reader runs (seen otherwise: the readers never start, and nothing is answered).
      (define started (make-semaphore 0))
      (define k (- n (length readers)))
      (for ([_ (in-range k)])
        (set! readers (cons (thread (lambda () (reader started)) #:pool pool) readers)))
      (for ([_ (in-range k)]) (semaphore-wait started)))))

;; where: (vector handle store-address path head inflight); inflight: a box counting what is not answered yet
(define (thread-readers-send! where job reply tag)
  (define inflight (vector-ref where 4))
  (let inc () (define n (unbox inflight)) (unless (box-cas! inflight n (add1 n)) (inc)))
  (push! (vector where job reply tag)))

;; Every request of khana h sent before this is answered, then each reader lets its view of h go.  Called after
;; the handle is out of the table, so nothing more is sent for it.
(define (thread-readers-close! h head inflight)
  (let wait () (unless (zero? (unbox inflight)) (sleep 0.0005) (wait)))
  (fxvector-set! head 1 1)
  (define ack (make-semaphore 0))
  (define rs (call-with-semaphore readers-lock (lambda () readers)))
  (for ([r (in-list rs)]) (thread-send r (vector 'drop h ack)) (sem-post items))
  (for ([_ (in-list rs)]) (semaphore-wait ack)))
