#lang racket/base
;; The door for a host that embeds Racket (C, or Haskell through its FFI):
;; bytes in, bytes out, UTF-8 EDN both ways.  A khana is a small number, a
;; handle; it holds the newest db value.
;;
;;   (khana-open #"{:ap/id {:db/unique :db.unique/identity}}" #"uuidv7") -> handle
;;   (khana-transact h #"[{:ap/id \"https://…\"}]")  -> #"[:ok {\"tempid\" #uuid \"…\"}]"
;;   (khana-query h #"[:find ?e :in $ ?iri :where …]" #"[\"https://…\"]") -> #"[:ok #{[…]}]"
;;   (khana-close h)
;;
;; Every answer is [:ok value] or [:error "message"]; nothing is raised across
;; the door.  Calls on one handle are taken one at a time.
(require racket/string "main.rkt"
         (only-in "vocab/activitypub.rkt" ap-schema ap-rules)
         (only-in "vocab/matrix.rkt" matrix-schema matrix-rules))

(provide khana-open khana-transact khana-query khana-close)

(define handles (make-hash))       ; integer -> (box db)
(define next-handle 0)
(define lock (make-semaphore 1))

(define (text b) (if (bytes? b) (bytes->string/utf-8 b) b))
(define (answer v) (string->bytes/utf-8 (edn->string (edn-vector (kw "ok") v))))
(define (failure msg) (string->bytes/utf-8 (edn->string (edn-vector (kw "error") msg))))
(define-syntax-rule (guarded body ...)
  (with-handlers ([exn:fail? (lambda (e) (failure (exn-message e)))])
    (call-with-semaphore lock (lambda () body ...))))

(define (the-db h)
  (hash-ref handles h (lambda () (error 'khana "no khana with handle ~a" h))))

;; schema: EDN text, or "activitypub" / "matrix" for those vocabularies
(define (khana-open schema ids)
  (guarded
   (define s (text schema))
   (define sch (case s
                 [("activitypub") ap-schema]
                 [("matrix") matrix-schema]
                 [else (string->edn s)]))
   (set! next-handle (add1 next-handle))
   (hash-set! handles next-handle (box (empty-db sch #:ids (string->symbol (text ids)))))
   (answer next-handle)))

(define (khana-transact h tx)
  (guarded
   (define b (the-db h))
   (define r (transact (unbox b) (let ([v (string->edn (text tx))]) (if (vector? v) (vector->list v) v))))
   (set-box! b (tx-report-db-after r))
   (answer (tx-report-tempids r))))

;; args: an EDN vector of the inputs after $; the word %activitypub or
;; %matrix in it stands for those rules
(define (khana-query h query args)
  (guarded
   (define d (unbox (the-db h)))
   (define as (for/list ([a (string->edn (text args))])
                (case a
                  [(%activitypub) ap-rules]
                  [(%matrix) matrix-rules]
                  [else a])))
   (answer (apply q (text query) d as))))

(define (khana-close h)
  (guarded
   (hash-remove! handles h)
   (answer #t)))
