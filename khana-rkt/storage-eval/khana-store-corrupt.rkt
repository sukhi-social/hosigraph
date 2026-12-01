#lang racket/base
;; The corruption test of ../storage-eval, on khana's own store (redb with the
;; checks of ../store).  30 copies of a 200,000-record file, each with 32 random
;; bytes written at a random place; each copy read in a fresh process:
;;
;;   reads    every record by range reads (the checks of each read)
;;   verify   store-verify first (redb's check_integrity, every record, the
;;            digests), then every record by range reads
;;
;; and sorted into: detected (an exn:khana-store), crash (the process died),
;; harmless (the same records came back), SILENT (other records, no error).
;;
;;   racket storage-eval/khana-store-corrupt.rkt
(require racket/file racket/list racket/system racket/port racket/string racket/runtime-path
         file/sha1 "../khana/redb.rkt")

(define-runtime-path here ".")
(define N 200000)
(define table "ave")

(define (key i)
  ;; [attribute u32][value u64][entity u64], as khana's AVE would be
  (define r (* 2654435761 (add1 i)))
  (bytes-append (integer->integer-bytes (add1 (modulo i 8)) 4 #f #t)
                (integer->integer-bytes (modulo r (expt 2 63)) 8 #f #t)
                (integer->integer-bytes i 8 #f #t)))

(define (build path)
  (when (file-exists? path) (delete-file path))
  (define st (store-open path))
  (for ([chunk (in-range 0 N 10000)])
    (store-write! st (for/list ([i (in-range chunk (min N (+ chunk 10000)))])
                       (list 'put table (key i) (integer->integer-bytes i 8 #f #t)))))
  (store-write! st '() #:durable? #t)
  (store-close st))

;; every record, in order, by range reads of 10,000; their digest
(define (read-all st)
  (define out (open-output-bytes))
  (let loop ([lo #f] [n 0])
    (define rows (store-range st table lo #f #:limit 10000))
    (for ([r rows]) (write-bytes (car r) out) (write-bytes (cdr r) out))
    (if (< (length rows) 10000)
        (values (+ n (length rows)) (sha1 (open-input-bytes (get-output-bytes out))))
        (loop (bytes-append (car (last rows)) #"\0") (+ n (length rows))))))

(define (probe path mode)
  (with-handlers ([exn:khana-store? (lambda (e) (printf "detected ~a: ~a\n" (exn:khana-store-kind e) (exn-message e)))]
                  [exn:fail? (lambda (e) (printf "other error: ~a\n" (exn-message e)))])
    (define st (store-open path))
    (when (equal? mode "verify") (store-verify st))
    (define-values (n digest) (read-all st))
    (printf "read ~a ~a\n" n digest)
    (store-close st)))

(define (racket-exe) (find-executable-path (find-system-path 'exec-file)))

(define (run-probe path mode)
  (define-values (sp out in err)
    (subprocess #f #f #f (racket-exe) (path->string (build-path here "khana-store-corrupt.rkt")) "probe" path mode))
  (close-output-port in)
  (define o (port->string out))
  (void (port->string err))
  (subprocess-wait sp)
  (values (subprocess-status sp) (string-trim o)))

(define (main)
  (define dir (make-temporary-directory "khana-store-corrupt-~a"))
  (define base (path->string (build-path dir "base.redb")))
  (build base)
  (define-values (_s good) (run-probe base "reads"))
  (printf "undamaged: ~a\n" good)
  (define size (file-size base))
  (define pages (quotient size 4096))
  (define tally (make-hash))
  (for ([i 30])
    (define copy (path->string (build-path dir (format "c~a.redb" i))))
    (copy-file base copy #t)
    (define page (+ 1 (random (- pages 2))))
    (define at (+ (* page 4096) (if (even? i) 2000 4040)))
    (call-with-output-file copy #:exists 'update
      (lambda (o) (file-position o at) (write-bytes (list->bytes (for/list ([_ 32]) (random 256))) o)))
    (for ([mode '("reads" "verify")])
      (define-values (status out) (run-probe copy mode))
      (define outcome
        (cond [(not (zero? status)) 'crash]
              [(string-prefix? out "detected") 'detected]
              [(equal? out good) 'harmless]
              [(string-prefix? out "read") 'SILENT]
              [else 'other]))
      (hash-update! tally (cons mode outcome) add1 0)
      (when (memq outcome '(SILENT other crash))
        (printf "  ~a, ~a at byte ~a: ~a ~a\n" mode outcome at (if (zero? status) "" (format "(exit ~a)" status)) out))))
  (for ([mode '("reads" "verify")])
    (printf "~a: detected ~a, crash ~a, harmless ~a, SILENT ~a, other ~a\n" mode
            (hash-ref tally (cons mode 'detected) 0) (hash-ref tally (cons mode 'crash) 0)
            (hash-ref tally (cons mode 'harmless) 0) (hash-ref tally (cons mode 'SILENT) 0)
            (hash-ref tally (cons mode 'other) 0)))
  (delete-directory/files dir))

(module+ main
  (define args (current-command-line-arguments))
  (if (and (>= (vector-length args) 3) (equal? (vector-ref args 0) "probe"))
      (probe (vector-ref args 1) (vector-ref args 2))
      (main)))
