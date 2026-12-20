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
;;   (store-verified-whole? st)                       -> did redb's check_integrity run too
;;   (store-close st)
;;   (store-address st) / (store-attach n)       ; read it from another place too
;;
;; Other processes may read the file while this one writes (redb's SingleWriter mode):
;;
;;   (store-open path #:sharing 'shared-writer)   ; writes, and every write is fsynced (a write
;;                                                ; that is not lives only in this process's memory)
;;   (store-open path #:sharing 'reader)          ; in another process: reads each newest commit;
;;                                                ; a write is exn:khana-store with kind 'read-only
;;   (store-replaced? st)                         ; another file at the path now (a khana made again):
;;                                                ; close it and open the path afresh
;;   (store-sharing st)                           ; 'exclusive, 'shared-writer or 'reader
;;
;; An open that another process's open rules out (exclusive beside a reader, a reader beside an
;; exclusive writer, a second writer) is exn:khana-store with kind 'busy.
;;
;; A snapshot reads what was committed when it was taken, however long it is
;; kept (a redb read transaction); it is freed with snap-close, or when it is
;; garbage.
;;
;;   (define s (store-snapshot st))
;;   (snap-get s "eav" key)  (snap-range s "ave" lo hi)  (snap-count s "ave" lo hi 10000)
;;   (snap-range-each s "ave" lo hi #:reverse? #f #:limit 512 proc)
;;       proc gets (buffer key-start key-end value-start value-end) for each record
(require ffi/unsafe racket/runtime-path)

(provide store-open store-close store-address store-attach store-write! store-get store-range store-verify store-verified-whole? store-repaired?
         store-sharing store-replaced?
         store-available?
         store-snapshot snap-close snap-get snap-range snap-range-each snap-count snap-exists
         (struct-out exn:khana-store))

(define-runtime-path lib-dir "../store/target/release")

(struct exn:khana-store exn:fail (kind) #:transparent)

(define load-error #f)                  ; why the library did not load
(define lib
  (with-handlers ([exn:fail? (lambda (e) (set! load-error (exn-message e)) #f)])
    ;; cargo names it libkhana_store.so on Linux, libkhana_store.dylib on macOS, khana_store.dll on Windows
    ;; (ffi-lib adds the suffix)
    (ffi-lib (build-path lib-dir (if (eq? (system-type) 'windows) "khana_store" "libkhana_store")))))
(define (store-available?) (and lib #t))

(define (fn name type)
  (if lib
      (get-ffi-obj name lib type)
      (lambda args (error 'khana-store "libkhana_store is not built (cargo build --release in store/), or did not load: ~a"
                          load-error))))

(define OPEN (- (expt 2 64) 1))         ; a bound of this length is open

(define c-open (fn "khs_open" (_fun _path (o : (_ptr o _pointer)) (rep : (_ptr o _int)) _bytes _size
                                    -> (r : _int) -> (values r o rep))))
(define c-open-shared (fn "khs_open_shared" (_fun _path _int (o : (_ptr o _pointer)) (rep : (_ptr o _int)) _bytes _size
                                                  -> (r : _int) -> (values r o rep))))
(define c-sharing (fn "khs_sharing" (_fun _pointer -> _int)))
(define c-replaced (fn "khs_replaced" (_fun _pointer -> _int)))
(define c-close (fn "khs_close" (_fun _pointer -> _void)))
(define c-last-error-into (fn "khs_last_error_into" (_fun _pointer _bytes _size -> _size)))
(define c-free (fn "khs_free" (_fun _pointer _size -> _void)))
(define c-write (fn "khs_write" (_fun _pointer _bytes _size _int -> _int)))
(define c-get (fn "khs_get" (_fun _pointer _bytes _size _bytes _size (o : (_ptr o _pointer)) (n : (_ptr o _size))
                                  -> (r : _int) -> (values r o n))))
(define c-range (fn "khs_range" (_fun _pointer _bytes _size _bytes _size _bytes _size _int _uint32
                                      (o : (_ptr o _pointer)) (n : (_ptr o _size))
                                      -> (r : _int) -> (values r o n))))
(define c-verify (fn "khs_verify2" (_fun _pointer (n : (_ptr o _uint64)) (w : (_ptr o _int)) -> (r : _int) -> (values r n w))))

(struct store ([ptr #:mutable] repaired? [whole? #:mutable #:auto] [snaps #:auto #:mutable]) #:auto-value #f)

;; the error text, copied while the store (or snapshot) holds it locked: other
;; places may be calling on the same store while this one reads its error
(define (error-text into p)
  (let loop ([cap 512])
    (define buf (make-bytes cap))
    (define n (into p buf cap))
    ;; longer than the buffer: ask again with room for all of it (it may have
    ;; changed meanwhile; then this is the newer text, or part of it)
    (if (and (> n cap) (= cap 512))
        (loop n)
        (bytes->string/utf-8 (subbytes buf 0 (min n cap)) #\?))))

(define (kind-of code) (case code [(2) 'corrupted] [(3) 'panic] [(5) 'bad-arg] [(6) 'busy] [(7) 'read-only] [else 'error]))

(define (fail who st code)
  (define msg (if (and st (store-ptr st)) (error-text c-last-error-into (store-ptr st)) ""))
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

(define (store-open path #:sharing [sharing 'exclusive])
  (define err (make-bytes 512 0))
  (define file (if (path? path) path (string->path path)))
  (define-values (r p rep)
    (case sharing
      [(exclusive) (c-open file err 512)]
      [(shared-writer) (c-open-shared file 1 err 512)]
      [(reader) (c-open-shared file 2 err 512)]
      [else (raise-argument-error 'store-open "(or/c 'exclusive 'shared-writer 'reader)" sharing)]))
  (unless (zero? r)
    (define msg (let ([i (for/first ([b err] [i (in-naturals)] #:when (zero? b)) i)]) (subbytes err 0 (or i 512))))
    (raise (exn:khana-store (format "store-open: ~a (~a)" (bytes->string/utf-8 msg #\?) (kind-of r))
                            (current-continuation-marks) (kind-of r))))
  (define st (store p (= rep 1)))
  (set-store-snaps! st (make-weak-hasheq))
  st)

(define (store-sharing st)
  (case (c-sharing (live st 'store-sharing)) [(1) 'shared-writer] [(2) 'reader] [else 'exclusive]))

;; Is the file at the store's path no longer the one it opened?  (Always #f where the system cannot replace an
;; open file, Windows.)
(define (store-replaced? st)
  (= 1 (c-replaced (live st 'store-replaced?))))

;; Another place may read through a store this place opened: it is given the
;; store's address (a number can cross between places) and attaches to it.
;; Only the place that opened it closes it, after every attached place has
;; stopped using it (see the Safety section of ../store).
(define (store-address st) (cast (live st 'store-address) _pointer _intptr))
(define (store-attach addr) (store (cast addr _intptr _pointer) #f))

(define (store-close st)
  (when (store-ptr st)
    ;; the snapshots still held go first: each keeps the file open (redb keeps the database for its read
    ;; transaction), and Windows does not move or delete a file that is open
    (when (store-snaps st)
      (for ([s (in-list (hash-keys (store-snaps st)))]) (snap-close s)))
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
  (define-values (r n w) (c-verify (live st 'store-verify)))
  (unless (zero? r) (fail 'store-verify st r))
  (set-store-whole?! st (= w 1))
  n)

;; did the last store-verify run redb's own check too (no snapshot was open)?
(define (store-verified-whole? st) (store-whole? st))

;; ---------------------------------------------------------------- snapshots

(define c-snapshot (fn "khs_snapshot" (_fun _pointer (o : (_ptr o _pointer)) -> (r : _int) -> (values r o))))
(define c-snapshot-close (fn "khs_snapshot_close" (_fun _pointer -> _void)))
(define c-snap-error-into (fn "khs_snapshot_last_error_into" (_fun _pointer _bytes _size -> _size)))
(define c-snap-get (fn "khs_snap_get" (_fun _pointer _bytes _size _bytes _size (o : (_ptr o _pointer)) (n : (_ptr o _size))
                                           -> (r : _int) -> (values r o n))))
(define c-snap-range (fn "khs_snap_range" (_fun _pointer _bytes _size _bytes _size _bytes _size _int _uint32
                                               (o : (_ptr o _pointer)) (n : (_ptr o _size))
                                               -> (r : _int) -> (values r o n))))
(define c-snap-count (fn "khs_snap_count" (_fun _pointer _bytes _size _bytes _size _bytes _size _uint64
                                               (n : (_ptr o _uint64)) -> (r : _int) -> (values r n))))

(struct snap ([ptr #:mutable] store))

(define (store-snapshot st)
  (define-values (r p) (c-snapshot (live st 'store-snapshot)))
  (unless (zero? r) (fail 'store-snapshot st r))
  (define s (snap p st))
  (register-finalizer s snap-close)
  (when (store-snaps st) (hash-set! (store-snaps st) s #t))
  s)

(define (snap-close s)
  (define p (snap-ptr s))
  (when p
    (set-snap-ptr! s #f)
    ;; the snapshot owns its read transaction (and redb keeps what it needs
    ;; alive for it), so it is freed even after the store is closed
    (c-snapshot-close p)))

(define (snap-live s who)
  (or (and (store-ptr (snap-store s)) (snap-ptr s))
      (raise (exn:khana-store (format "~a: the snapshot (or its store) is closed" who)
                              (current-continuation-marks) 'error))))

(define (snap-fail who s code)
  (define msg (if (snap-ptr s) (error-text c-snap-error-into (snap-ptr s)) ""))
  (raise (exn:khana-store (format "~a: ~a (~a)" who msg (kind-of code))
                          (current-continuation-marks) (kind-of code))))

;; a table's name as bytes, made once.  An immutable hash in a box, read with no lock (as the parse cache in
;; engine.rkt): a mutable table takes a lock on every read, which parallel threads queue on.  The tables are a few.
(define table-names (box (hash)))
(define (tname t)
  (or (hash-ref (unbox table-names) t #f)
      (let ([b (string->bytes/utf-8 t)])
        (let retry ()
          (define old (unbox table-names))
          (unless (box-cas! table-names old (hash-set (if (> (hash-count old) 256) (hash) old) t b)) (retry)))
        b)))

(define (snap-get s table key)
  (define t (tname table))
  (define-values (r p n) (c-snap-get (snap-live s 'snap-get) t (bytes-length t) key (bytes-length key)))
  (case r
    [(0) (take-buffer p n)]
    [(1) #f]
    [else (snap-fail 'snap-get s r)]))

;; lo <= key < hi (#f open).  Calls (proc buf ks ke vs ve) for each record,
;; and returns how many there were.
(define (snap-range-each s table lo hi proc #:reverse? [reverse? #f] #:limit [limit 512])
  (define t (tname table))
  (define-values (r p n)
    (c-snap-range (snap-live s 'snap-range) t (bytes-length t)
                  lo (if lo (bytes-length lo) OPEN) hi (if hi (bytes-length hi) OPEN)
                  (if reverse? 1 0) limit))
  (unless (zero? r) (snap-fail 'snap-range s r))
  (define b (take-buffer p n))
  (let loop ([i 0] [k 0])
    (if (>= i (bytes-length b))
        k
        (let* ([kl (integer-bytes->integer b #f #f i (+ i 4))]
               [ks (+ i 4)]
               [j (+ ks kl)]
               [vl (integer-bytes->integer b #f #f j (+ j 4))]
               [vs (+ j 4)])
          (proc b ks j vs (+ vs vl))
          (loop (+ vs vl) (add1 k))))))

(define (snap-range s table lo hi #:reverse? [reverse? #f] #:limit [limit 1000])
  (define acc '())
  (snap-range-each s table lo hi #:reverse? reverse? #:limit limit
                   (lambda (b ks ke vs ve) (set! acc (cons (cons (subbytes b ks ke) (subbytes b vs ve)) acc))))
  (reverse acc))

(define (snap-count s table lo hi cap)
  (define t (tname table))
  (define-values (r n)
    (c-snap-count (snap-live s 'snap-count) t (bytes-length t)
                  lo (if lo (bytes-length lo) OPEN) hi (if hi (bytes-length hi) OPEN) cap))
  (unless (zero? r) (snap-fail 'snap-count s r))
  n)

(define c-snap-exists (fn "khs_snap_exists" (_fun _pointer _bytes _size _bytes _size _bytes _size -> _int)))

;; prefixes: a list of bytes -> a list of booleans, is there a key that starts with each
(define (snap-exists s table prefixes)
  (define t (tname table))
  (define out (open-output-bytes))
  (for ([p (in-list prefixes)]) (write-bytes (u32 (bytes-length p)) out) (write-bytes p out))
  (define b (get-output-bytes out))
  (define n (length prefixes))
  (define found (make-bytes (max 1 n) 0))
  (define r (c-snap-exists (snap-live s 'snap-exists) t (bytes-length t) b (bytes-length b) found n))
  (unless (zero? r) (snap-fail 'snap-exists s r))
  (for/list ([i n]) (= 1 (bytes-ref found i))))
