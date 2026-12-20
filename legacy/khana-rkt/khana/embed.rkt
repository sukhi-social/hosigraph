#lang racket/base
;; The door for a host that embeds Racket (C, or Haskell through its FFI):
;; bytes in, bytes out, UTF-8 EDN both ways.  A khana is a small number, a
;; handle; it holds the newest db value.
;;
;;   (khana-open #"{:ap/id {:db/unique :db.unique/identity}}" #"uuidv7") -> handle   ; in memory
;;   (khana-open-file #"/var/lib/khana/now.redb" #"activitypub" #"" 4)    -> handle   ; on disk, 4 readers
;;   (khana-transact h #"[{:ap/id \"https://…\"}]")  -> #"[:ok {\"tempid\" #uuid \"…\"}]"
;;   (khana-query h #"[:find ?e :in $ ?iri :where …]" #"[\"https://…\"]") -> #"[:ok #{[…]}]"
;;   (khana-query-async h query args reply tag)      -> #"[:ok tag]"; the answer comes later
;;   (khana-op-async h request reply tag)            -> #"[:ok tag]"; a read of khana-op, by a reader
;;   (khana-close h)
;;
;; Every answer is [:ok value] or [:error "message"]; nothing is raised across
;; the door.
;;
;; Threads.  Racket is called from the one OS thread that booted it.  Writes
;; and khana-query run there: writes one at a time for each handle, and a query
;; reads the newest db value without waiting for a write.  Khanas on disk can
;; also be read by reader places, each on its own OS thread: khana-query-async
;; (a query) and khana-op-async (a read of khana-op) give them the request and
;; return at once, and they read side by side, and beside the writes, each
;; from the newest commit of that khana when it starts.
;;
;; The readers are one pool for the process, shared by every khana (a place
;; is some 60 MB and a fraction of a second to start, too much for each
;; khana).  khana-open-file's last argument is how many readers that khana
;; wants: 0 for none (no async reads), or n, and the pool grows to the most
;; any khana has wanted.  The places are started at the first async request
;; that needs them, not at the open: a process that never reads that way
;; starts none.  Each reader keeps a view of every khana it has read, and
;; lets it go when the khana is closed.
;;
;; The answer goes to reply: a C function
;;   void reply(int64_t tag, const uint8_t *bytes, size_t len)
;; called on the reader's thread with the tag (the bytes live only during the
;; call: copy them, and return soon), given as its address (a number).  The
;; readers call it from their own threads, several at the same time, so it is
;; safe to call from any thread at once; and it does not call into Racket (its
;; thread is not the one that booted it).
;;
;; A host that calls khana-query-async or khana-op-async must let the readers
;; collect garbage: between its calls into Racket, the booting thread is
;; deactivated (Sdeactivate_thread(), and Sactivate_thread() before the next
;; call; see embed/embed-demo.c and embed/khana_host.c).  An active thread that
;; is not running Racket stops every other place at its next collection.
(require racket/place racket/fixnum racket/runtime-path ffi/unsafe ffi/unsafe/vm
         "main.rkt" "embed-wire.rkt" "hosi.rkt")

(provide khana-door khana-open khana-open-file khana-transact khana-query khana-query-async khana-op-async khana-close khana-op
         ;; for Racket hosts and the tests: the answer is put on a place channel as (cons tag bytes)
         khana-query-async/channel)

(define-runtime-path reader-module "embed-reader.rkt")
(define-runtime-path threads-module "embed-threads.rkt")

;; An experiment (issue #58): KHANA_READERS=threads makes the readers parallel threads of this place (Racket 9),
;; sharing its heap, instead of reader places (khana/embed-threads.rkt).  Loaded only then.
(define reader-threads? (equal? (getenv "KHANA_READERS") "threads"))
(define-values (start-thread-readers! thread-readers-send! thread-readers-close!)
  (if reader-threads?
      (values (dynamic-require threads-module 'start-thread-readers!)
              (dynamic-require threads-module 'thread-readers-send!)
              (dynamic-require threads-module 'thread-readers-close!))
      (values #f #f #f)))

;; db: a box holding the newest db value; write: one transact at a time;
;; wanted: how many readers this khana wants (0 for a khana in memory); head:
;; shared with the readers, slot 0 the newest max-tx, slot 1 set to 1 when it
;; is closed (#f in memory); where: what a reader needs to read it, (vector
;; handle store-address path head); read-async?: a request of it has been
;; given to the readers (only then has the pool anything of it to let go)
(struct handle (db write wanted head where [read-async? #:mutable]
                [reading #:mutable] [left #:mutable]))

(define handles (make-hash))       ; integer -> handle
(define next-handle 0)
(define table-lock (make-semaphore 1))

;; the pool of reader places, and the one channel they all take requests from
(define-values (pool-requests pool-their-end) (place-channel))
(define pool '())
(define pool-lock (make-semaphore 1))

;; A new reader says 'ready once its modules are loaded; only then is it
;; given the shared request channel and counted in the pool, both at once, so
;; a reader that does not start has taken no request and is not waited for
;; at a close.  One that dies first, or is not ready in a minute, is killed
;; and the growth fails (the readers started before it stay).  Then what every
;; place holds is settled (see settle-heap!).
(define ready-seconds 60)
(define (grow-pool! n)
  (call-with-semaphore pool-lock
    (lambda ()
      (define added
        (for/sum ([_ (in-range (- n (length pool)))])
          (define p (dynamic-place reader-module 'main))
          (define r (sync/timeout ready-seconds p (wrap-evt (place-dead-evt p) (lambda (_) 'dead))))
          (unless (eq? r 'ready)
            (place-kill p)
            (error 'khana "a reader place did not start (~a)" (if (eq? r 'dead) "it died" "not ready in time")))
          (place-channel-put p pool-their-end)
          (set! pool (cons p pool))
          1))
      (when (positive? added) (settle-heap!)))))

;; Racket CS collects every place at once: a collection stops them all, and a
;; major one goes over the heap of each, mostly code and module instances
;; (some 60 MB for the opener and 12 MB for each reader) that live as long as
;; the process.  Moved into Chez Scheme's static generation, they are not
;; gone over again: a major collection of the opener and four readers drops
;; from some 45 ms to a few, and so does the longest wait of a read (in a C
;; host, 120,000 reads through four readers: 25-65 ms before, 8-19 after).
;; What else is alive at that moment is moved there too and is never freed,
;; so it is done only when the pool grows (a few times in a process at most).
;; The collection runs with every place stopped, as any does, under the
;; collect-request handler Racket set, which is put back first.
(define (settle-heap!)
  (when (eq? (system-type 'vm) 'chez-scheme)
    (vm-eval '(let ([racket-handler (collect-request-handler)])
                (collect-request-handler
                 (lambda ()
                   (collect-request-handler racket-handler)
                   (collect (collect-maximum-generation) 'static 'static)))
                (collect-rendezvous)))))

(define-syntax-rule (guarded body ...)
  (with-handlers ([exn:fail? (lambda (e) (failure (exn-message e)))])
    body ...))

(define (the-handle h)
  (or (call-with-semaphore table-lock (lambda () (hash-ref handles h #f)))
      (error 'khana "no khana with handle ~a" h)))

;; make: the handle's number -> the handle
(define (add-handle! make)
  (call-with-semaphore table-lock
    (lambda ()
      (set! next-handle (add1 next-handle))
      (hash-set! handles next-handle (make next-handle))
      next-handle)))

(define (khana-open schema ids)
  (guarded
   (define d (empty-db (schema-of (text schema)) #:ids (string->symbol (text ids))))
   (answer (add-handle! (lambda (_) (handle (box d) (make-semaphore 1) 0 #f #f #f 0 '()))))))

;; path: the file (made when there is none).  schema: as for khana-open, or
;; empty for the one the file keeps.  ids: "uuidv7", "long", or empty for the
;; kind the file keeps (uuidv7 for a new file).  readers: how many readers of
;; the pool this khana wants (0: no async reads).
(define (khana-open-file path schema ids readers)
  (guarded
   (define s (text schema))
   (define i (text ids))
   (unless (exact-nonnegative-integer? readers)
     (raise-argument-error 'khana-open-file "a count of readers (0 or more)" readers))
   (define d (open-db (text path) (if (equal? s "") (hash) (schema-of s))
                      #:ids (if (equal? i "") #f (string->symbol i))))
   (define head (make-shared-fxvector 2 0))
   (fxvector-set! head 0 (db-max-tx d))
   (answer (add-handle! (lambda (h) (handle (box d) (make-semaphore 1) readers head
                                            (vector h (db-store-address d) (text path) head (box 0)) #f 0 '()))))))

;; A write leaves the db value before it behind, holding a snapshot that keeps the file from using
;; freed pages again (db-release!). It is let go at once, or, while a query on this place is still
;; reading it, by the last one to finish.
(define reading-lock (make-semaphore 1))

(define (release-left! hd)
  (when (zero? (handle-reading hd))
    (define d (unbox (handle-db hd)))
    (for ([old (in-list (handle-left hd))]) (db-release! old d))
    (set-handle-left! hd '())))

(define (advance! hd d2)
  (call-with-semaphore reading-lock
    (lambda ()
      (define old (unbox (handle-db hd)))
      (set-box! (handle-db hd) d2)
      (set-handle-left! hd (cons old (handle-left hd)))
      (release-left! hd))))

;; f is given the newest db, which is not let go before f returns
(define (with-newest hd f)
  (define d (call-with-semaphore reading-lock
              (lambda ()
                (set-handle-reading! hd (add1 (handle-reading hd)))
                (unbox (handle-db hd)))))
  (dynamic-wind
   void
   (lambda () (f d))
   (lambda ()
     (call-with-semaphore reading-lock
       (lambda ()
         (set-handle-reading! hd (sub1 (handle-reading hd)))
         (release-left! hd))))))

(define (khana-transact h tx)
  (guarded
   (define hd (the-handle h))
   (call-with-semaphore (handle-write hd)
     (lambda ()
       (define r (transact (unbox (handle-db hd)) (let ([v (string->edn (text tx))]) (if (vector? v) (vector->list v) v))))
       (define d2 (tx-report-db-after r))
       (advance! hd d2)
       ;; after the commit: a reader that starts a query from here on reads it
       (when (handle-head hd) (fxvector-set! (handle-head hd) 0 (db-max-tx d2)))
       (answer (tx-report-tempids r))))))

(define (khana-query h query args)
  (with-handlers ([exn:fail? (lambda (e) (failure (exn-message e)))])
    (with-newest (the-handle h) (lambda (d) (ask d query args)))))

;; One of hosigraph's operations (khana/hosi.rkt): an EDN map with :op.  A
;; write (:transact, :retract-ranges, :copy-to) takes the handle's write lock;
;; a read reads the newest db value.
(define (khana-op h request)
  (guarded
   (define hd (the-handle h))
   (define m (hosi-in (string->edn (text request))))
   (unless (hash? m) (error 'khana-op "a request is a map with :op"))
   (cond
     [(hosi-write-op? m)
      (call-with-semaphore (handle-write hd)
        (lambda ()
          (define-values (d2 ans) (hosi-write (unbox (handle-db hd)) m))
          (advance! hd d2)
          (when (handle-head hd) (fxvector-set! (handle-head hd) 0 (db-max-tx d2)))
          (answer (hosi-out ans))))]
     [else (answer (with-newest hd (lambda (d) (hosi-out (hosi-read d m)))))])))

;; job: (vector 'q query args) or (vector 'op request), as text
(define (send-to-readers who h job reply tag)
  (guarded
   (define hd (the-handle h))
   (unless (positive? (handle-wanted hd))
     (error who "khana ~a has no readers: open it with khana-open-file and a count of readers" h))
   (unless (exact-integer? tag) (raise-argument-error who "an integer tag" tag))
   (set-handle-read-async?! hd #t)
   (cond
     [reader-threads?
      (start-thread-readers! (handle-wanted hd))
      (thread-readers-send! (handle-where hd) job reply tag)]
     [else
      (grow-pool! (handle-wanted hd))
      (place-channel-put pool-requests (vector (handle-where hd) job reply tag))])
   (answer tag)))

;; reply: the address of a C function (see the top)
(define (khana-query-async h query args reply tag)
  (if (exact-integer? reply)
      (send-to-readers 'khana-query-async h (vector 'q (text query) (text args)) reply tag)
      (failure "khana-query-async: reply is the address of a C function")))

(define (khana-query-async/channel h query args ch tag)
  (send-to-readers 'khana-query-async/channel h (vector 'q (text query) (text args)) ch tag))

;; A read of khana-op (not a write: those are khana-op's, on this thread),
;; answered by a reader as khana-op would answer it, from the newest commit.
;; reply: the address of a C function, as for khana-query-async (or, for
;; Racket hosts and the tests, a place channel).
(define (khana-op-async h request reply tag)
  (guarded
   (define m (hosi-in (string->edn (text request))))
   (unless (hash? m) (error 'khana-op-async "a request is a map with :op"))
   (when (hosi-write-op? m) (error 'khana-op-async "~a is a write: it is khana-op's" (hash-ref m (kw "op") #f)))
   (if (or (exact-integer? reply) (place-channel? reply))
       (send-to-readers 'khana-op-async h (vector 'op (text request)) reply tag)
       (failure "khana-op-async: reply is the address of a C function"))))

;; Every request sent before the close is answered first: one flush for each
;; reader goes on the shared channel behind them, and a reader that takes one
;; holds on until all are taken (see embed-reader.rkt), so when every flush is
;; acknowledged, every earlier request has been answered.  Then it is marked
;; closed (a request that slipped in after is refused), every reader lets its
;; view of it go and says so, and the file is closed.  The pool does not grow
;; meanwhile: a new reader could take a flush meant for another.  The flushes
;; wait behind every earlier request, of any khana: a close waits for those
;; too.  A khana never read through the readers skips all this.
(define (khana-close h)
  (guarded
   (define hd (the-handle h))
   (call-with-semaphore table-lock (lambda () (hash-remove! handles h)))
   (cond
     [(and reader-threads? (handle-read-async? hd))
      (define where (handle-where hd))
      (thread-readers-close! h (handle-head hd) (vector-ref where 4))]
     [(handle-read-async? hd)
      (call-with-semaphore pool-lock
        (lambda ()
          (define-values (acks their-acks) (place-channel))
          (for ([_ (in-list pool)]) (place-channel-put pool-requests (vector 'flush h their-acks)))
          (for ([_ (in-list pool)]) (place-channel-get acks))
          (fxvector-set! (handle-head hd) 1 1)
          (for ([p (in-list pool)]) (place-channel-put p (vector 'drop h their-acks)))
          (for ([_ (in-list pool)]) (place-channel-get acks))))]
     ;; never given to the readers: they have nothing of it, and are not waited for
     [(handle-head hd) (fxvector-set! (handle-head hd) 1 1)])
   (call-with-semaphore (handle-write hd) (lambda () (close-db (unbox (handle-db hd)))))
   (answer #t)))

;; (An experiment: khana_host.c with KHANA_SERVE_IN_RACKET=1.)  The host's loop, run by Racket: wait in C for the
;; next call (a blocking callout: this thread is deactivated meanwhile, so the readers can collect), run it here,
;; hand the answer back.  The arguments are the addresses of khana_host.c's serve_* functions.  Never returns.
(define (khana-serve wait fn nargs arg-int? arg-int arg-ptr arg-len done)
  (define c-wait (cast wait _intptr (_fun #:blocking? #t -> _pointer)))
  (define c-fn (cast fn _intptr (_fun _pointer -> _bytes)))
  (define c-nargs (cast nargs _intptr (_fun _pointer -> _int)))
  (define c-arg-int? (cast arg-int? _intptr (_fun _pointer _int -> _bool)))
  (define c-arg-int (cast arg-int _intptr (_fun _pointer _int -> _int64)))
  (define c-arg-ptr (cast arg-ptr _intptr (_fun _pointer _int -> _pointer)))
  (define c-arg-len (cast arg-len _intptr (_fun _pointer _int -> _size)))
  (define c-done (cast done _intptr (_fun _pointer _bytes _size _int -> _void)))
  (let loop ()
    (define c (c-wait))
    (define proc (khana-door (string->symbol (bytes->string/utf-8 (c-fn c) #\?))))
    (define args (for/list ([i (in-range (c-nargs c))])
                   (if (c-arg-int? c i)
                       (c-arg-int c i)
                       (let* ([n (c-arg-len c i)] [b (make-bytes n)])
                         (when (> n 0) (memcpy b (c-arg-ptr c i) n))
                         b))))
    (define out (and proc (with-handlers ([(lambda (_) #t) (lambda (e) #f)]) (apply proc args))))
    (if (bytes? out) (c-done c out (bytes-length out) 0) (c-done c #"" 0 -2))
    (loop)))

;; a door function by its name, or #f: how a C host (embed/khana_host.c) finds
;; them without raising for a name that is not there
(define (khana-door name)
  (hash-ref (hasheq 'khana-open khana-open 'khana-open-file khana-open-file 'khana-transact khana-transact
                    'khana-query khana-query 'khana-query-async khana-query-async 'khana-op khana-op
                    'khana-op-async khana-op-async 'khana-close khana-close 'khana-serve khana-serve)
            name #f))
