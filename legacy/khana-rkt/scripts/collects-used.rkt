#lang racket/base
;; SPDX-License-Identifier: BlueOak-1.0.0
;; Which of Racket's collects khana-rkt loads: the modules each given file requires, at every phase, and
;; theirs in turn, found by loading the files into a namespace of their own (nothing attached to it, so
;; racket/base is loaded again too) and noting every file that is loaded.  bundle-racket.sh keeps only
;; these in a bundle.
;;
;;   racket collects-used.rkt COLLECTS-DIR FILE.rkt ...
;;
;; Prints one path a line, relative to COLLECTS-DIR, of the source each loaded module has (whether or not
;; that source is there: its compiled form is compiled/NAME_EXT.zo beside it).
(require racket/list racket/path)

(define argv (current-command-line-arguments))
(define collects (simple-form-path (vector-ref argv 0)))
(define files (map simple-form-path (cdr (vector->list argv))))

(define seen (make-hash))
(define ns (make-empty-namespace))
;; the primitive modules (#%kernel and the like) are part of Racket itself, not files
(for ([m '(#%kernel #%paramz #%unsafe #%flfxnum #%extfl #%network #%place #%futures #%foreign
           #%linklet-primitive #%boot #%runtime #%core #%linklet #%terminal #%thread #%expobs #%builtin)]
      #:when (module-declared? `(quote ,m) #f))
  (namespace-attach-module (current-namespace) `(quote ,m) ns))
(define load/use-compiled (current-load/use-compiled))
(parameterize ([current-namespace ns]
               [current-load/use-compiled
                (lambda (p name) (hash-set! seen (simple-form-path p) #t) (load/use-compiled p name))])
  (for ([f files])
    ;; declared at every phase (requiring declares all a module needs), then instantiated, which runs
    ;; what it does when loaded (a lazy-require is not followed: none is used)
    (namespace-require `(file ,(path->string f)))))

(for ([p (sort (hash-keys seen) string<? #:key path->string)])
  (define r (find-relative-path collects p))
  (unless (or (equal? r p) (member 'up (explode-path r)))
    (displayln (path->string r))))
