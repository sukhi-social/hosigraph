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
;;   (khana-close h)
;;
;; Every answer is [:ok value] or [:error "message"]; nothing is raised across
;; the door.
;;
;; Threads.  Racket is called from the one OS thread that booted it.  Writes
;; and khana-query run there: writes one at a time for each handle, and a query
;; reads the newest db value without waiting for a write.  A khana on disk can
;; also have reader places (khana-open-file's last argument), each on its own
;; OS thread: khana-query-async gives them the query and returns at once, and
;; they read side by side, and beside the writes, each from the newest commit
;; when it starts.  The answer goes to reply: a C function
;;   void reply(int64_t tag, const uint8_t *bytes, size_t len)
;; called on the reader's thread with the tag (the bytes live only during the
;; call: copy them, and return soon), given as its address (a number).  The
;; readers call it from their own threads, several at the same time, so it is
;; safe to call from any thread at once; and it does not call into Racket (its
;; thread is not the one that booted it).
;;
;; A host that calls khana-query-async must let the readers collect garbage:
;; between its calls into Racket, the booting thread is deactivated
;; (Sdeactivate_thread(), and Sactivate_thread() before the next call; see
;; embed/embed-demo.c).  An active thread that is not running Racket stops
;; every other place at its next collection.
(require racket/place racket/fixnum racket/runtime-path
         "main.rkt" "embed-wire.rkt" "hosi.rkt")

(provide khana-door khana-open khana-open-file khana-transact khana-query khana-query-async khana-close khana-op
         ;; for Racket hosts and the tests: the answer is put on a place channel as (cons tag bytes)
         khana-query-async/channel)

(define-runtime-path reader-module "embed-reader.rkt")

;; db: a box holding the newest db value; write: one transact at a time;
;; readers: the reader places (none for a khana in memory); requests: where
;; they take requests from; head: slot 0, the newest max-tx (shared with them)
(struct handle (db write readers requests head))

(define handles (make-hash))       ; integer -> handle
(define next-handle 0)
(define table-lock (make-semaphore 1))

(define-syntax-rule (guarded body ...)
  (with-handlers ([exn:fail? (lambda (e) (failure (exn-message e)))])
    body ...))

(define (the-handle h)
  (or (call-with-semaphore table-lock (lambda () (hash-ref handles h #f)))
      (error 'khana "no khana with handle ~a" h)))

(define (add-handle! hd)
  (call-with-semaphore table-lock
    (lambda ()
      (set! next-handle (add1 next-handle))
      (hash-set! handles next-handle hd)
      next-handle)))

(define (khana-open schema ids)
  (guarded
   (define d (empty-db (schema-of (text schema)) #:ids (string->symbol (text ids))))
   (answer (add-handle! (handle (box d) (make-semaphore 1) '() #f #f)))))

;; path: the file (made when there is none).  schema: as for khana-open, or
;; empty for the one the file keeps.  ids: "uuidv7", "long", or empty for the
;; kind the file keeps (uuidv7 for a new file).  readers: how many reader
;; places (0: no khana-query-async).
(define (khana-open-file path schema ids readers)
  (guarded
   (define s (text schema))
   (define i (text ids))
   (unless (exact-nonnegative-integer? readers)
     (raise-argument-error 'khana-open-file "a count of readers (0 or more)" readers))
   (define d (open-db (text path) (if (equal? s "") (hash) (schema-of s))
                      #:ids (if (equal? i "") #f (string->symbol i))))
   (define head (make-shared-fxvector 1 (db-max-tx d)))
   (define-values (requests their-end) (place-channel))
   (define ps
     (with-handlers ([(lambda (e) #t) (lambda (e) (close-db d) (raise e))])
       (for/list ([_ (in-range readers)])
         (define p (dynamic-place reader-module 'main))
         (place-channel-put p (vector (db-store-address d) (text path) head their-end))
         p)))
   (answer (add-handle! (handle (box d) (make-semaphore 1) ps requests head)))))

(define (khana-transact h tx)
  (guarded
   (define hd (the-handle h))
   (call-with-semaphore (handle-write hd)
     (lambda ()
       (define b (handle-db hd))
       (define r (transact (unbox b) (let ([v (string->edn (text tx))]) (if (vector? v) (vector->list v) v))))
       (define d2 (tx-report-db-after r))
       (set-box! b d2)
       ;; after the commit: a reader that starts a query from here on reads it
       (when (handle-head hd) (fxvector-set! (handle-head hd) 0 (db-max-tx d2)))
       (answer (tx-report-tempids r))))))

(define (khana-query h query args)
  (with-handlers ([exn:fail? (lambda (e) (failure (exn-message e)))])
    (ask (unbox (handle-db (the-handle h))) query args)))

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
          (define b (handle-db hd))
          (define-values (d2 ans) (hosi-write (unbox b) m))
          (set-box! b d2)
          (when (handle-head hd) (fxvector-set! (handle-head hd) 0 (db-max-tx d2)))
          (answer (hosi-out ans))))]
     [else (answer (hosi-out (hosi-read (unbox (handle-db hd)) m)))])))

(define (send-to-readers who h query args reply tag)
  (guarded
   (define hd (the-handle h))
   (when (null? (handle-readers hd))
     (error who "khana ~a has no readers: open it with khana-open-file and a count of readers" h))
   (unless (exact-integer? tag) (raise-argument-error who "an integer tag" tag))
   (place-channel-put (handle-requests hd) (vector (text query) (text args) reply tag))
   (answer tag)))

;; reply: the address of a C function (see the top)
(define (khana-query-async h query args reply tag)
  (if (exact-integer? reply)
      (send-to-readers 'khana-query-async h query args reply tag)
      (failure "khana-query-async: reply is the address of a C function")))

(define (khana-query-async/channel h query args ch tag)
  (send-to-readers 'khana-query-async/channel h query args ch tag))

;; a khana on disk: the readers answer what they were given, and stop; then
;; the file is closed
(define (khana-close h)
  (guarded
   (define hd (the-handle h))
   (call-with-semaphore table-lock (lambda () (hash-remove! handles h)))
   (for ([_ (in-list (handle-readers hd))]) (place-channel-put (handle-requests hd) 'stop))
   (for-each place-wait (handle-readers hd))
   (call-with-semaphore (handle-write hd) (lambda () (close-db (unbox (handle-db hd)))))
   (answer #t)))

;; a door function by its name, or #f: how a C host (embed/khana_host.c) finds
;; them without raising for a name that is not there
(define (khana-door name)
  (hash-ref (hasheq 'khana-open khana-open 'khana-open-file khana-open-file 'khana-transact khana-transact
                    'khana-query khana-query 'khana-query-async khana-query-async 'khana-op khana-op
                    'khana-close khana-close)
            name #f))
