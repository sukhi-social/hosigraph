#lang racket/base
;; What khana/embed.rkt and its reader places (embed-reader.rkt) both say:
;; bytes in, bytes out, UTF-8 EDN both ways, and every answer [:ok value] or
;; [:error "message"].
(require "main.rkt"
         (only-in "vocab/activitypub.rkt" ap-schema ap-rules)
         (only-in "vocab/matrix.rkt" matrix-schema matrix-rules))

(provide text answer failure schema-of ask)

(define (text b) (if (bytes? b) (bytes->string/utf-8 b) b))
(define (answer v) (string->bytes/utf-8 (edn->string (edn-vector (kw "ok") v))))
(define (failure msg) (string->bytes/utf-8 (edn->string (edn-vector (kw "error") msg))))

;; EDN text, or "activitypub" / "matrix" for those vocabularies
(define (schema-of s)
  (case s
    [("activitypub") ap-schema]
    [("matrix") matrix-schema]
    [else (string->edn s)]))

;; args: an EDN vector of the inputs after $; the word %activitypub or
;; %matrix in it stands for those rules.  The answer, as bytes; a failure is
;; an answer too.
(define (ask d query args)
  (with-handlers ([exn:fail? (lambda (e) (failure (exn-message e)))])
    (define as (for/list ([a (string->edn (text args))])
                 (case a
                   [(%activitypub) ap-rules]
                   [(%matrix) matrix-rules]
                   [else a])))
    (answer (apply q (text query) d as))))
