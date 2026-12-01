#lang racket/base
;; A sorted AVE for one attribute: every [v e] in value order, then by e.
;;
;; The base is two flat arrays side by side (values, and entity ids), so a range is two binary searches and a walk over contiguous
;; memory.  Writes do not touch the arrays: they go into a small delta (adds,
;; and removes of base entries), which a read folds back into new arrays once
;; it has grown past an eighth of the base.  Old arrays are never changed, so a
;; db value keeps seeing what it saw.
(require racket/list "edn.rkt" "id.rkt")

(provide view-from-pairs view-add view-remove view-size view-needs-compact? view-compact in-range?
         view-for-range view-count-range)

(struct view (vs es adds dels))
;; vs: vector of values; es: vector of entity ids; adds / dels: immutable hash (cons v e) -> #t

(define (pair<? a b)
  (define c (value-compare (car a) (car b)))
  (or (< c 0) (and (= c 0) (eid<? (cdr a) (cdr b)))))

(define (pairs->view pairs)
  (define sorted (list->vector (sort pairs pair<?)))
  (define n (vector-length sorted))
  (define vs (make-vector n))
  (define es (make-vector n))
  (for ([p (in-vector sorted)] [i (in-naturals)])
    (vector-set! vs i (car p))
    (vector-set! es i (cdr p)))
  (view vs es #hash() #hash()))

(define (view-from-pairs pairs) (pairs->view pairs))

(define (view-add w v e)
  (define k (cons v e))
  (if (hash-ref (view-dels w) k #f)
      (struct-copy view w [dels (hash-remove (view-dels w) k)])
      (struct-copy view w [adds (hash-set (view-adds w) k #t)])))

(define (view-remove w v e)
  (define k (cons v e))
  (if (hash-ref (view-adds w) k #f)
      (struct-copy view w [adds (hash-remove (view-adds w) k)])
      (struct-copy view w [dels (hash-set (view-dels w) k #t)])))

(define (view-size w)
  (+ (vector-length (view-vs w)) (hash-count (view-adds w)) (- (hash-count (view-dels w)))))

(define (view-needs-compact? w)
  (> (+ (hash-count (view-adds w)) (hash-count (view-dels w)))
     (max 64 (quotient (vector-length (view-vs w)) 8))))

(define (view-compact w)
  (define dels (view-dels w))
  (define base
    (for/list ([v (in-vector (view-vs w))] [e (in-vector (view-es w))]
               #:unless (and (positive? (hash-count dels)) (hash-ref dels (cons v e) #f)))
      (cons v e)))
  ;; the base is sorted already; sorting again is cheap next to a rebuild by hand
  (pairs->view (append base (hash-keys (view-adds w)))))

;; ---------------------------------------------------------------- ranges
;; lo / hi: #f (open), or (cons value inclusive?)

(define (lower-index vs lo)
  ;; first i whose value is inside lo
  (cond
    [(not lo) 0]
    [else
     (define x (car lo))
     (define incl (cdr lo))
     (let loop ([a 0] [b (vector-length vs)])
       (if (>= a b) a
           (let* ([m (quotient (+ a b) 2)]
                  [c (value-compare (vector-ref vs m) x)])
             (if (if incl (< c 0) (<= c 0)) (loop (add1 m) b) (loop a m)))))]))

(define (upper-index vs hi)
  ;; first i past hi
  (cond
    [(not hi) (vector-length vs)]
    [else
     (define x (car hi))
     (define incl (cdr hi))
     (let loop ([a 0] [b (vector-length vs)])
       (if (>= a b) a
           (let* ([m (quotient (+ a b) 2)]
                  [c (value-compare (vector-ref vs m) x)])
             (if (if incl (<= c 0) (< c 0)) (loop (add1 m) b) (loop a m)))))]))

(define (in-range? v lo hi)
  (and (or (not lo) (let ([c (value-compare v (car lo))]) (if (cdr lo) (>= c 0) (> c 0))))
       (or (not hi) (let ([c (value-compare v (car hi))]) (if (cdr hi) (<= c 0) (< c 0))))))

(define (view-count-range w lo hi)
  (define vs (view-vs w))
  (max 0 (+ (- (upper-index vs hi) (lower-index vs lo))
            (for/sum ([k (in-hash-keys (view-adds w))]) (if (in-range? (car k) lo hi) 1 0))
            (- (for/sum ([k (in-hash-keys (view-dels w))]) (if (in-range? (car k) lo hi) 1 0))))))

;; Call (proc v e) for each [v e] in the range, in order (or reverse order);
;; stop as soon as proc gives #f.
(define (view-for-range w lo hi desc? proc)
  (define vs (view-vs w))
  (define es (view-es w))
  (define dels (view-dels w))
  (define check-dels? (positive? (hash-count dels)))
  (define i0 (lower-index vs lo))
  (define i1 (upper-index vs hi))
  (define adds
    (let ([xs (sort (for/list ([k (in-hash-keys (view-adds w))] #:when (in-range? (car k) lo hi)) k)
                    pair<?)])
      (list->vector (if desc? (reverse xs) xs))))
  (define na (vector-length adds))
  (define (base-before-add? i j)
    ;; does base entry i come before add j in the walk order?
    (define b (cons (vector-ref vs i) (vector-ref es i)))
    (define a (vector-ref adds j))
    (if desc? (pair<? a b) (pair<? b a)))
  (let loop ([i (if desc? (sub1 i1) i0)] [j 0])
    (define base-left? (if desc? (>= i i0) (< i i1)))
    (cond
      [(and (not base-left?) (>= j na)) (void)]
      [(and base-left? (or (>= j na) (base-before-add? i j)))
       (define v (vector-ref vs i))
       (define e (vector-ref es i))
       (define next (if desc? (sub1 i) (add1 i)))
       (if (and check-dels? (hash-ref dels (cons v e) #f))
           (loop next j)
           (when (proc v e) (loop next j)))]
      [else
       (define a (vector-ref adds j))
       (when (proc (car a) (cdr a)) (loop i (add1 j)))])))
