#lang racket/base
;; khana's index on disk: redb, through ../store (a small Rust layer with a C ABI).
;;
;; redb does not check its checksums when it reads (redb issue #1334); the Rust
;; layer does it for us: every record carries its own checksum, range reads
;; check order and bounds, every table keeps a count and a sum, and a panic in
;; redb becomes an error.  What it cannot read correctly comes back as
;; exn:khana-store with kind 'corrupted (or 'panic): the khana is then rebuilt
;; from the events.
;;
;;   (define st (store-open "/path/khana.redb"))
;;   (store-write! st (list (list 'put "ave" key value) (list 'del "ave" key2)))   ; not fsynced
;;   (store-write! st '() #:durable? #t)                                            ; fsync now
;;   (store-get st "ave" key)                         -> bytes or #f
;;   (store-range st "ave" lo hi #:reverse? #t #:limit 20)  -> list of (cons key value)
;;   (store-verify st)                                -> how many records were read
;;   (store-close st)
(require ffi/unsafe racket/runtime-path)

(provide store-open store-close store-write! store-get store-range store-verify store-repaired?
         store-available?
         (struct-out exn:khana-store))

(define-runtime-path lib-dir "../store/target/release")

(struct exn:khana-store exn:fail (kind) #:transparent)

(define lib
  (with-handlers ([exn:fail? (lambda (e) #f)])
    (ffi-lib (build-path lib-dir "libkhana_store"))))
(define (store-available?) (and lib #t))

(define (fn name type)
  (if lib
      (get-ffi-obj name lib type)
      (lambda args (error 'khana-store "libkhana_store is not built (cargo build --release in store/)"))))

(define OPEN (- (expt 2 64) 1))         ; a bound of this length is open

(define c-open (fn "khs_open" (_fun _path (o : (_ptr o _pointer)) (rep : (_ptr o _int)) _bytes _size
                                    -> (r : _int) -> (values r o rep))))
(define c-close (fn "khs_close" (_fun _pointer -> _void)))
(define c-last-error (fn "khs_last_error" (_fun _pointer -> _bytes)))
(define c-free (fn "khs_free" (_fun _pointer _size -> _void)))
(define c-write (fn "khs_write" (_fun _pointer _bytes _size _int -> _int)))
(define c-get (fn "khs_get" (_fun _pointer _bytes _size _bytes _size (o : (_ptr o _pointer)) (n : (_ptr o _size))
                                  -> (r : _int) -> (values r o n))))
(define c-range (fn "khs_range" (_fun _pointer _bytes _size _bytes _size _bytes _size _int _uint32
                                      (o : (_ptr o _pointer)) (n : (_ptr o _size))
                                      -> (r : _int) -> (values r o n))))
(define c-verify (fn "khs_verify" (_fun _pointer (n : (_ptr o _uint64)) -> (r : _int) -> (values r n))))

(struct store ([ptr #:mutable] repaired?))

(define (kind-of code) (case code [(2) 'corrupted] [(3) 'panic] [(5) 'bad-arg] [else 'error]))

(define (fail who st code)
  (define msg (let ([b (and st (store-ptr st) (c-last-error (store-ptr st)))])
                (if b (bytes->string/utf-8 b #\?) "")))
  (raise (exn:khana-store (format "~a: ~a (~a)" who msg (kind-of code))
                          (current-continuation-marks) (kind-of code))))

(define (live st who)
  (or (store-ptr st) (raise (exn:khana-store (format "~a: the store is closed" who)
                                             (current-continuation-marks) 'error))))

(define (take-buffer p n)
  (define b (make-bytes n))
  (when (> n 0) (memcpy b p n))
  (c-free p n)
  b)

(define (store-open path)
  (define err (make-bytes 512 0))
  (define-values (r p rep) (c-open (if (path? path) path (string->path path)) err 512))
  (unless (zero? r)
    (define msg (let ([i (for/first ([b err] [i (in-naturals)] #:when (zero? b)) i)]) (subbytes err 0 (or i 512))))
    (raise (exn:khana-store (format "store-open: ~a (~a)" (bytes->string/utf-8 msg #\?) (kind-of r))
                            (current-continuation-marks) (kind-of r))))
  (store p (= rep 1)))

(define (store-close st)
  (when (store-ptr st)
    (c-close (store-ptr st))
    (set-store-ptr! st #f)))

(define (u16 n) (integer->integer-bytes n 2 #f #f))
(define (u32 n) (integer->integer-bytes n 4 #f #f))

;; ops: (list 'put table key value) / (list 'del table key); table a string,
;; key and value bytes.  All in one transaction.
(define (store-write! st ops #:durable? [durable? #f])
  (define out (open-output-bytes))
  (for ([o ops])
    (define t (string->bytes/utf-8 (cadr o)))
    (define k (caddr o))
    (case (car o)
      [(put) (write-bytes (bytes 1) out) (write-bytes (u16 (bytes-length t)) out) (write-bytes t out)
             (write-bytes (u32 (bytes-length k)) out) (write-bytes k out)
             (define v (cadddr o))
             (write-bytes (u32 (bytes-length v)) out) (write-bytes v out)]
      [(del) (write-bytes (bytes 2) out) (write-bytes (u16 (bytes-length t)) out) (write-bytes t out)
             (write-bytes (u32 (bytes-length k)) out) (write-bytes k out)]
      [else (raise-argument-error 'store-write! "(list 'put t k v) or (list 'del t k)" o)]))
  (define b (get-output-bytes out))
  (define r (c-write (live st 'store-write!) b (bytes-length b) (if durable? 1 0)))
  (unless (zero? r) (fail 'store-write! st r)))

(define (store-get st table key)
  (define t (string->bytes/utf-8 table))
  (define-values (r p n) (c-get (live st 'store-get) t (bytes-length t) key (bytes-length key)))
  (case r
    [(0) (take-buffer p n)]
    [(1) #f]
    [else (fail 'store-get st r)]))

;; lo <= key < hi; #f is open
(define (store-range st table lo hi #:reverse? [reverse? #f] #:limit [limit 1000])
  (define t (string->bytes/utf-8 table))
  (define-values (r p n)
    (c-range (live st 'store-range) t (bytes-length t)
             lo (if lo (bytes-length lo) OPEN) hi (if hi (bytes-length hi) OPEN)
             (if reverse? 1 0) limit))
  (unless (zero? r) (fail 'store-range st r))
  (define b (take-buffer p n))
  (let loop ([i 0] [acc '()])
    (if (>= i (bytes-length b))
        (reverse acc)
        (let* ([kl (integer-bytes->integer b #f #f i (+ i 4))]
               [k (subbytes b (+ i 4) (+ i 4 kl))]
               [j (+ i 4 kl)]
               [vl (integer-bytes->integer b #f #f j (+ j 4))]
               [v (subbytes b (+ j 4) (+ j 4 vl))])
          (loop (+ j 4 vl) (cons (cons k v) acc))))))

(define (store-verify st)
  (define-values (r n) (c-verify (live st 'store-verify)))
  (unless (zero? r) (fail 'store-verify st r))
  n)
