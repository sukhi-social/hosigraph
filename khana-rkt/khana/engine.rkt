#lang racket/base
;; The query engine.
;;
;; Data first: a relation is one list of variables and rows that are flat
;; vectors, column i holding variable i.  A clause is compiled once against the
;; columns it reads (a getter per term), then run over the rows; a row is never
;; a map from names.  not, or and rule calls run once on the distinct join keys
;; of all rows (not once per row) and are joined back by a hash on those keys.
;;
;; :where clauses are not run in the order written: a small cost-based planner
;; picks the next clause each time, from what is bound so far and what the
;; indexes say (see `pick`).  A comparison with a constant on the value of a
;; pattern becomes a range over the sorted index of that attribute.  Rules are
;; evaluated top-down with tables (memoised per call pattern) and iterated to a
;; fixed point, so recursive rules end; negation is safe when it is stratified.
(require racket/list racket/set racket/match racket/math racket/string racket/vector
         "edn.rkt" "store.rkt" "parse.rkt" "builtins.rkt" "pull.rkt"
         (only-in "sorted.rkt" in-range?))

(provide q prepare explain-plan current-query-functions)

;; user functions and aggregates, by symbol: (hasheq 'my-fn procedure ...)
(define current-query-functions (make-parameter (hasheq)))

;; ---------------------------------------------------------------- relations

(struct rel (vars rows n))             ; vars: list; rows: list of vectors; n: (length rows)
(define (make-rel vars rows) (rel vars rows (length rows)))
(define unit-rel (rel '() (list (vector)) 1))
(define (rel-empty? r) (zero? (rel-n r)))
(define (pos-of vars) (for/hasheq ([v vars] [i (in-naturals)]) (values v i)))

;; The time limit, looked at every few thousand rows in the loops that can run
;; long (not only between clauses): #f, or the deadline in ms.
(define current-deadline (make-parameter #f))
(define ticks 0)
(define (tick!)
  (set! ticks (add1 ticks))
  (when (and (zero? (bitwise-and ticks 4095))
             (current-deadline)
             (> (current-inexact-milliseconds) (current-deadline)))
    (raise (exn:fail "Query and/or pull expression took too long to run." (current-continuation-marks)))))

(define (dedupe rows)
  (define seen (make-hash))
  (for/list ([x rows] #:unless (begin (tick!) (hash-ref seen x #f)))
    (hash-set! seen x #t)
    x))

;; Rows of r with only `vars`, in that order (all of them must be in r).
(define (project-rows r vars)
  (define pos (pos-of (rel-vars r)))
  (define is (for/list ([v vars]) (hash-ref pos v)))
  (for/list ([row (rel-rows r)])
    (tick!)
    (for/vector #:length (length is) ([i is]) (vector-ref row i))))

(define (distinct-project r vars) (make-rel vars (dedupe (project-rows r vars))))

;; Drop the columns nobody wants any more; equal rows become one.
(define (narrow r live)
  (define keep (filter (lambda (v) (set-member? live v)) (rel-vars r)))
  (if (= (length keep) (length (rel-vars r)))
      r
      (distinct-project r keep)))

;; ---------------------------------------------------------------- context

(struct ctx (sources       ; hasheq '$ -> db or tuple collection
             rules         ; hasheq name -> (listof rule)
             deadline      ; ms or #f
             tables        ; hash key -> (mutable hash answer -> #t)
             complete      ; mutable set of keys
             trace         ; box of (listof string) or #f
             consts)       ; hasheq: :in variables with one value for the whole query
  #:transparent)

;; #f, or (vector visited grew-box touched on-stack cycle-box)
(define fixpoint (make-parameter #f))

(define (check-time c)
  (when (and (ctx-deadline c) (> (current-inexact-milliseconds) (ctx-deadline c)))
    (raise (exn:fail "Query and/or pull expression took too long to run."
                     (current-continuation-marks)))))

(define (trace! c fmt . args)
  (when (ctx-trace c) (set-box! (ctx-trace c) (cons (apply format fmt args) (unbox (ctx-trace c))))))

(define (source c s)
  (hash-ref (ctx-sources c) s (lambda () (query-error "There is no source ~a in :in" s))))

;; ---------------------------------------------------------------- terms

;; A term compiled against the columns `pos`: row -> value, ANY when free.
(define (getter c pos t)
  (cond
    [(var? t) (define i (hash-ref pos t #f))
              (if i (lambda (row) (vector-ref row i)) (lambda (row) ANY))]
    [(blank? t) (lambda (row) ANY)]
    [(src-sym? t) (define s (source c t)) (lambda (row) s)]
    [(and (vector? t) (has-var? t))
     ;; variables inside a vector argument take their values
     (define gs (for/list ([x t]) (getter c pos x)))
     (define xs (vector->list t))
     (lambda (row)
       (apply edn-vector (for/list ([g gs] [x xs]) (let ([v (g row)]) (if (and (ANY? v) (var? x)) x v)))))]
    [else (lambda (row) t)]))

(define (has-var? t)
  (for/or ([x t]) (or (var? x) (and (vector? x) (has-var? x)))))

;; Bind `t` to `v` in a small env (hasheq); #f when they disagree.
(define (unify env t v)
  (cond [(blank? t) env]
        [(var? t) (define old (hash-ref env t ANY))
                  (cond [(ANY? old) (hash-set env t v)]
                        [(equal? old v) env]
                        [else #f])]
        [else (and (equal? t v) env)]))

;; Bind a binding form to a value: a list of envs (only the binding's variables).
(define (bind-value env b v)
  (cond
    [(blank? b) (list env)]
    [(var? b) (if (nil? v) '() (let ([e (unify env b v)]) (if e (list e) '())))]
    [(b-tuple? b)
     (define xs (seq-of v))
     (when (< (length xs) (length (b-tuple-items b)))
       (query-error "Not enough elements in a collection ~a to bind tuple ~a"
                    (edn->string v) (binding->string b)))
     (for/fold ([envs (list env)]) ([item (b-tuple-items b)] [x xs])
       (append-map (lambda (e) (bind-value e item x)) envs))]
    [(b-coll? b)
     (unless (or (list? v) (vector? v) (set? v))
       (query-error "Cannot bind value ~a to collection ~a" (edn->string v) (binding->string b)))
     (append-map (lambda (x) (bind-value env (b-coll-item b) x)) (seq-of v))]
    [else (query-error "Bad binding ~a" b)]))

(define (binding->string b)
  (cond [(b-tuple? b) (format "[~a]" (string-join (map binding->string (b-tuple-items b)) " "))]
        [(b-coll? b) (format "[~a ...]" (binding->string (b-coll-item b)))]
        [else (format "~a" b)]))

(define (seq-of v)
  (cond [(list? v) v] [(vector? v) (vector->list v)] [(set? v) (set->list v)]
        [(nil? v) '()]
        [else (query-error "Cannot bind ~a as a collection" (edn->string v))]))

;; Extend every row of r by binding b to (value-of row): the new columns are
;; the binding's variables that r does not have yet.
(define (row+1 row v)
  (tick!)
  (define n (vector-length row))
  (define out (make-vector (add1 n) v))
  (vector-copy! out 0 row)
  out)

(define (extend-by-binding r b value-of)
  (define pos (pos-of (rel-vars r)))
  (cond
    ;; the common case, a plain variable: no env, one new column
    [(var? b)
     (define i (hash-ref pos b #f))
     (if i
         (make-rel (rel-vars r)
                   (for*/list ([row (rel-rows r)]
                               [v (in-value (value-of row))]
                               #:when (and (not (nil? v)) (equal? v (vector-ref row i))))
                     row))
         (make-rel (append (rel-vars r) (list b))
                   (for*/list ([row (rel-rows r)]
                               [v (in-value (value-of row))]
                               #:unless (nil? v))
                     (row+1 row v))))]
    [else (extend-by-binding* r b value-of pos)]))

(define (extend-by-binding* r b value-of pos)
  (define bvars (remove-duplicates (binding-vars b)))
  (define new (filter (lambda (v) (not (hash-ref pos v #f))) bvars))
  (define old (filter (lambda (v) (hash-ref pos v #f)) bvars))
  (define rows
    (for*/list ([row (rel-rows r)]
                [env (bind-value (hasheq) b (value-of row))]
                #:when (for/and ([v old]) (equal? (hash-ref env v) (vector-ref row (hash-ref pos v)))))
      (if (null? new)
          row
          (vector-append row (for/vector #:length (length new) ([v new]) (hash-ref env v))))))
  ;; a collection may hold a value twice: rows stay a set
  (make-rel (append (rel-vars r) new) (dedupe rows)))

;; ---------------------------------------------------------------- planner

;; Which variables a clause needs bound before it can run.
(define (clause-needs c cl pending bound)
  (match cl
    [(c-pred f args) (term-vars (cons f args))]
    [(c-fn f args _) (term-vars (cons f args))]
    [(c-not _ join cs)
     (if join
         join
         ;; a plain not needs those of its variables that something else binds
         (let ([others (append (set->list bound) (append-map clause-vars (remq cl pending)))])
           (filter (lambda (v) (memq v others)) (append-map clause-vars cs))))]
    [(c-or _ join req _) req]
    [(c-rule _ name args)
     (define rs (hash-ref (ctx-rules c) name '()))
     (define req (if (null? rs) '() (rule-required (car rs))))
     (for/list ([a args] [h (if (null? rs) args (rule-head (car rs)))]
                #:when (and (memq h req) (var? a)))
       a)]
    [_ '()]))

(define (ready? c cl pending bound)
  (for/and ([v (clause-needs c cl pending bound)]) (set-member? bound v)))

;; A comparison of the pattern's (still free) value with constants becomes a
;; range on the sorted index: (values lo hi used-preds), or (values #f #f '()).
(define CMP '(< > <= >=))
(define PREFIX '(starts-with? clojure.string/starts-with?))

;; The first string after every string that starts with p, or #f.
(define (prefix-end p)
  (let loop ([cs (reverse (string->list p))])
    (cond [(null? cs) #f]
          [(< (char->integer (car cs)) #x10FFFF)
           (define n (add1 (char->integer (car cs))))
           ;; skip the surrogate gap, which has no chars
           (define n* (if (<= #xD800 n #xDFFF) #xE000 n))
           (list->string (reverse (cons (integer->char n*) (cdr cs))))]
          [else (loop (cdr cs))])))
(define (pattern-range c cl pending bound)
  (match-define (c-pattern src terms) cl)
  (define s (hash-ref (ctx-sources c) src #f))
  (define v (and (= (length terms) 3) (list-ref terms 2)))
  (cond
    [(not (and (db? s) (keyword? (list-ref terms 1)) (var? v) (not (set-member? bound v))
               (not (memq v (take terms 2)))))
     (values #f #f '())]
    [else
     (define (const-of x)
       (cond [(var? x) (if (hash-has-key? (ctx-consts c) x) (box (hash-ref (ctx-consts c) x)) #f)]
             [(symbol? x) #f]
             [else (box x)]))
     ;; one comparison -> list of (cons 'lo|'hi (cons value inclusive?)), or #f
     (define (bounds-of f args)
       (define incl (and (memq f '(<= >=)) #t))
       (define up? (and (memq f '(< <=)) #t))   ; args ascend
       (match args
         [(list (== v) k) (let ([b (const-of k)]) (and b (list (cons (if up? 'hi 'lo) (cons (unbox b) incl)))))]
         [(list k (== v)) (let ([b (const-of k)]) (and b (list (cons (if up? 'lo 'hi) (cons (unbox b) incl)))))]
         [(list k1 (== v) k2)
          (let ([b1 (const-of k1)] [b2 (const-of k2)])
            (and b1 b2 (list (cons (if up? 'lo 'hi) (cons (unbox b1) incl))
                             (cons (if up? 'hi 'lo) (cons (unbox b2) incl)))))]
         [_ #f]))
     (define (prefix-bounds args)
       (match args
         [(list (== v) k)
          (define b (const-of k))
          (and b (string? (unbox b)) (> (string-length (unbox b)) 0)
               (let ([end (prefix-end (unbox b))])
                 (cons (cons 'lo (cons (unbox b) #t))
                       (if end (list (cons 'hi (cons end #f))) '()))))]
         [_ #f]))
     (define found
       (for*/list ([p pending]
                   #:when (and (c-pred? p) (or (memq (c-pred-fn p) CMP) (memq (c-pred-fn p) PREFIX))
                               (memq v (c-pred-args p))
                               (= 1 (count (lambda (x) (eq? x v)) (c-pred-args p)))))
         (cons p (if (memq (c-pred-fn p) PREFIX)
                     (prefix-bounds (c-pred-args p))
                     (bounds-of (c-pred-fn p) (c-pred-args p))))))
     (define usable (filter cdr found))
     (define (tighter which a b)
       ;; the narrower of two bounds of the same side
       (cond [(not a) b] [(not b) a]
             [else (define cmp (value-compare (car a) (car b)))
                   (define cmp* (if (eq? which 'lo) cmp (- cmp)))
                   (cond [(> cmp* 0) a] [(< cmp* 0) b] [(cdr a) b] [else a])]))
     (define-values (lo hi)
       (for*/fold ([lo #f] [hi #f]) ([u usable] [bd (cdr u)])
         (if (eq? (car bd) 'lo) (values (tighter 'lo lo (cdr bd)) hi) (values lo (tighter 'hi hi (cdr bd))))))
     (values lo hi (map car usable))]))

(define (pattern-cost c cl rows bound range)
  (match-define (c-pattern src terms) cl)
  (define s (source c src))
  (define n (max 1 rows))
  (define (part i)
    (if (< i (length terms))
        (let ([t (list-ref terms i)])
          (cond [(blank? t) ANY]
                [(var? t) (if (set-member? bound t) 'bound ANY)]
                [else t]))
        ANY))
  (cond
    [(db? s)
     (define e (part 0))
     (define e* (if (or (ANY? e) (eq? e 'bound)) e (or (resolve-eid s e) -1)))
     (define est (db-estimate s e* (part 1) (part 2)))
     (cond
       [(and range (keyword? (part 1)))
        (define all (max 1 (db-attr-count s (part 1))))
        (define in (db-range-count s (part 1) (car range) (cdr range)))
        (* n (if (ANY? e*) in (* est (/ in all))))]
       [else (* n est)])]
    [else (* n (length (seq-of s)))]))

(define (cost c cl rows bound pending)
  (define n (max 1 rows))
  (define bound-any? (for/or ([v (clause-vars cl)]) (set-member? bound v)))
  (match cl
    [(? c-pattern?)
     (define-values (lo hi used) (pattern-range c cl pending bound))
     (pattern-cost c cl rows bound (and (pair? used) (cons lo hi)))]
    [(? c-rule?) (* n (if bound-any? 50 5000))]
    [(? c-or?) (* n (if bound-any? 40 4000))]
    [_ +inf.0]))

;; The next clause: filters as soon as they can run, then the cheapest join.
(define (pick c pending rows bound)
  (define runnable (filter (lambda (cl) (ready? c cl pending bound)) pending))
  (or (findf (lambda (cl) (or (c-pred? cl) (c-not? cl))) runnable)
      (findf c-fn? runnable)
      (let ([joins (filter (lambda (cl) (or (c-pattern? cl) (c-rule? cl) (c-or? cl))) runnable)])
        (and (pair? joins)
             (argmin (lambda (cl) (cost c cl rows bound pending)) joins)))
      (let* ([cl (car pending)]
             [missing (filter (lambda (v) (not (set-member? bound v)))
                              (clause-needs c cl pending bound))])
        (query-error "Insufficient bindings: none of ~a is bound in ~a" missing (clause->string cl)))))

(define (clause->string cl)
  (match cl
    [(c-pattern src ts) (edn->string (apply edn-vector ts))]
    [(c-pred f args) (edn->string (edn-vector (cons f args)))]
    [(c-fn f args b) (format "[~a ~a]" (edn->string (cons f args)) (binding->string b))]
    [(c-rule _ n args) (edn->string (cons n args))]
    [(c-not _ j cs) (format "(not~a ...)" (if j "-join" ""))]
    [(c-or _ j _ bs) (format "(or~a ...)" (if j "-join" ""))]))

;; keep: the variables wanted after these clauses.  After each clause the rows
;; drop every variable that neither `keep` nor a pending clause mentions, and
;; equal rows become one: a variable that is only there to exist then costs
;; nothing, in place of a product with everything else.
(define (eval-clauses c clauses r keep #:as-group? [as-group? #f])
  ;; as-group?: these clauses are a semi-join's group; on the first step they
  ;; must not be taken as an existential group again (that is what they are)
  (let loop ([pending clauses] [r r] [first? #t])
    (cond
      [(null? pending) r]
      [(rel-empty? r) r]
      [(and (pair? (cdr pending))
            (existential-group pending (list->seteq (rel-vars r)) keep (not (and as-group? first?))))
       => (lambda (group)
            (check-time c)
            (define have (list->seteq (rel-vars r)))
            (define j (filter (lambda (v) (set-member? have v)) (remove-duplicates (append-map clause-vars group))))
            (define label (format "(exists ~a)" (string-join (map clause->string group) " ")))
            (trace! c "  running ~a on ~a rows" label (rel-n r))
            (define out (semi-join c group r j #t))
            (trace! c "~a  rows ~a -> ~a" label (rel-n r) (rel-n out))
            (loop (filter (lambda (p) (not (memq p group))) pending) out #f))]
      [else
       (check-time c)
       (define bound (list->seteq (rel-vars r)))
       (define cl (pick c pending (rel-n r) bound))
       (define-values (lo hi used)
         (if (c-pattern? cl) (pattern-range c cl pending bound) (values #f #f '())))
       (define rest (for/list ([p pending] #:unless (or (eq? p cl) (memq p used))) p))
       (define live (set-union keep (list->seteq (append-map clause-vars rest))))
       (trace! c "  running ~a on ~a rows" (string-join (map clause->string (cons cl used)) " ") (rel-n r))
       (define out
         (if (c-pattern? cl)
             (eval-pattern c (blank-dead cl bound live) r (and (pair? used) (cons lo hi)))
             (eval-clause c cl r)))
       (define out* (narrow out live))
       (trace! c "~a  rows ~a -> ~a" (string-join (map clause->string (cons cl used)) " ")
               (rel-n r) (rel-n out*))
       (loop rest out* #f)])))

;; ---------------------------------------------------------------- clauses

;; A variable a pattern would bind but nobody wants afterwards is a blank.
(define (blank-dead cl bound live)
  (match-define (c-pattern src terms) cl)
  (c-pattern src (for/list ([t terms])
                   (if (and (var? t) (not (set-member? bound t)) (not (set-member? live t))
                            (= 1 (count (lambda (x) (eq? x t)) terms)))
                       '_
                       t))))

(define (eval-clause c cl r)
  (match cl
    [(c-pred f args)
     (define call (compile-call c (pos-of (rel-vars r)) f args))
     (make-rel (rel-vars r) (filter (lambda (row) (truthy? (call row))) (rel-rows r)))]
    [(c-fn f args b)
     (define call (compile-call c (pos-of (rel-vars r)) f args))
     (extend-by-binding r b call)]
    [(? c-rule?) (eval-rule-call c cl r)]
    [(c-not src join cs)
     (define have (list->seteq (rel-vars r)))
     (define j (filter (lambda (v) (set-member? have v))
                       (remove-duplicates (or join (append-map clause-vars cs)))))
     ;; rules under not get their own fixed point
     (parameterize ([fixpoint #f]) (semi-join c cs r j #f))]
    [(c-or src join _ branches)
     (define w (remove-duplicates (or join (clause-vars cl))))
     (define have (list->seteq (rel-vars r)))
     (define j (filter (lambda (v) (set-member? have v)) w))
     (define start (distinct-project r j))
     (define found
       (dedupe
        (append*
         (for/list ([b branches])
           (define res (eval-clauses c b start (list->seteq w)))
           (cond
             [(rel-empty? res) '()]
             [else
              (define missing (filter (lambda (v) (not (memq v (rel-vars res)))) w))
              (unless (null? missing)
                (query-error "Insufficient bindings: ~a not bound in a branch of ~a" missing (clause->string cl)))
              (project-rows res w)])))))
     (hash-join r j (make-rel w found))]))

;; The rows of r for which `clauses`, started from their values of j, find
;; something (keep? #t: exists) or nothing (keep? #f: not).  The clauses run
;; once for each distinct value of j, not once for each row.
(define (semi-join c clauses r j keep?)
  (define start (distinct-project r j))
  (define res (eval-clauses c clauses start (list->seteq j) #:as-group? #t))
  (define hit (make-hash))
  (unless (rel-empty? res)
    (for ([k (project-rows res j)]) (hash-set! hit k #t)))
  (define pos (pos-of (rel-vars r)))
  (define is (for/list ([v j]) (hash-ref pos v)))
  (make-rel (rel-vars r)
            (for/list ([row (rel-rows r)]
                       #:when (eq? keep? (hash-ref hit (for/vector #:length (length is) ([i is]) (vector-ref row i)) #f)))
              row)))

;; Clauses whose free variables nobody else asks for: given the values bound
;; so far, they only say whether something exists.  Running them inline would
;; multiply the rows by every way they can be satisfied (and by every other
;; such group); as a semi-join they only keep or drop rows.  Groups are the
;; clauses tied together by variables not bound yet; a group qualifies when
;; none of its free variables is wanted (`keep`) and it has a clause that joins.
(define (existential-group pending bound keep whole-ok?)
  (define groups '())                   ; list of (cons free-vars clauses)
  (for ([cl pending])
    (define fv (filter (lambda (v) (not (set-member? bound v))) (clause-vars cl)))
    (define-values (touching apart)
      (partition (lambda (g) (for/or ([v fv]) (memq v (car g)))) groups))
    (set! groups (cons (cons (remove-duplicates (append fv (append-map car touching)))
                             (cons cl (append-map cdr touching)))
                       apart)))
  (for/first ([g groups]
              ;; a group that is all that is left is the rest of the query: only
              ;; when it is not the very group a semi-join was asked to run
              #:when (and (or whole-ok? (< (length (cdr g)) (length pending)))
                          (pair? (car g))
                          (not (for/or ([v (car g)]) (set-member? keep v)))
                          (for/or ([cl (cdr g)]) (or (c-pattern? cl) (c-rule? cl) (c-or? cl) (c-fn? cl)))))
    ;; in the order they were written
    (filter (lambda (cl) (memq cl (cdr g))) pending)))

;; Rows of r joined with rows of s on the variables js (in both); the new
;; columns are those of s that r does not have.
(define (hash-join r js s)
  (define rpos (pos-of (rel-vars r)))
  (define spos (pos-of (rel-vars s)))
  (define new (filter (lambda (v) (not (hash-ref rpos v #f))) (rel-vars s)))
  (define sj (for/list ([v js]) (hash-ref spos v)))
  (define rj (for/list ([v js]) (hash-ref rpos v)))
  (define sn (for/list ([v new]) (hash-ref spos v)))
  (define index (make-hash))
  (for ([row (rel-rows s)])
    (hash-update! index (for/vector #:length (length sj) ([i sj]) (vector-ref row i))
                  (lambda (l) (cons row l)) '()))
  (make-rel (append (rel-vars r) new)
            (for*/list ([row (rel-rows r)]
                        [m (hash-ref index (for/vector #:length (length rj) ([i rj]) (vector-ref row i)) '())])
              (tick!)
              (if (null? sn)
                  row
                  (vector-append row (for/vector #:length (length sn) ([i sn]) (vector-ref m i)))))))

;; ---------------------------------------------------------------- patterns

(define (eval-pattern c cl r range)
  (match-define (c-pattern src terms) cl)
  (define s (source c src))
  (when (and (db? s) (> (length terms) 3))
    (query-error "a datom here has no transaction id: ~a has ~a parts" (clause->string cl) (length terms)))
  (define pos (pos-of (rel-vars r)))
  (define n (if (db? s) 3 (max 3 (length terms))))
  (define (t i) (if (< i (length terms)) (list-ref terms i) '_))
  ;; what each position does: (cons 'get getter) | 'blank | (cons 'new k) | (cons 'same k)
  (define-values (slots new-vars)
    (for/fold ([slots '()] [new '()] #:result (values (reverse slots) (reverse new)))
              ([i (in-range n)])
      (define x (t i))
      (cond
        [(blank? x) (values (cons 'blank slots) new)]
        [(and (var? x) (not (hash-ref pos x #f)))
         (define k (index-of new x))
         (if k
             (values (cons (cons 'same (- (length new) 1 k)) slots) new)
             (values (cons (cons 'new (length new)) slots) (cons x new)))]
        [else (values (cons (cons 'get (getter c pos x)) slots) new)])))
  (define k (length new-vars))
  (define (key-part slot row) (if (and (pair? slot) (eq? (car slot) 'get)) ((cdr slot) row) ANY))
  ;; the new values for one lookup: list of vectors of length k.
  ;; want: the n wanted values, ANY where free
  (define (matches want)
    (define e (car want))
    (define a (cadr want))
    (define v (caddr want))
    (define out '())
    (define (take! vals)                 ; vals: the n values of one datom / tuple
      (tick!)
      (define nv (make-vector k #f))
      (when (for/and ([slot slots] [x vals])
              (cond [(and (pair? slot) (eq? (car slot) 'new)) (vector-set! nv (cdr slot) x) #t]
                    [(and (pair? slot) (eq? (car slot) 'same)) (equal? (vector-ref nv (cdr slot)) x)]
                    [else #t]))
        (set! out (cons nv out))))
    (cond
      [(db? s)
       (cond
         [(and range (ANY? e) (keyword? a))
          (db-range-for-each s a (car range) (cdr range) #f
                             (lambda (e v) (take! (list e a v)) #t))]
         [range
          (db-for-each-match s e a ANY
                             (lambda (e a v) (when (in-range? v (car range) (cdr range)) (take! (list e a v)))))]
         [else (db-for-each-match s e a v (lambda (e a v) (take! (list e a v))))])]
      [else
       (for ([tup (seq-of s)])
         (define xs (seq-of tup))
         (when (and (>= (length xs) (length terms))
                    (for/and ([x xs] [w want]) (or (ANY? w) (equal? w x))))
           ;; a tuple shorter than 3 still fills 3 slots; the missing ones are blanks
           (take! (if (>= (length xs) n)
                      (take xs n)
                      (append xs (make-list (- n (length xs)) ANY))))))])
    out)
  (define memo (make-hash))
  (define ticks 0)
  (define rows
    (for*/list ([row (rel-rows r)]
                [_ (in-value (begin (set! ticks (add1 ticks))
                                    (when (zero? (modulo ticks 1024)) (check-time c))))]
                [e0 (in-value (key-part (list-ref slots 0) row))]
                [a (in-value (key-part (list-ref slots 1) row))]
                [e (in-value (if (and (db? s) (not (ANY? e0)) (not (eid? e0)))
                                 (or (resolve-eid s e0) -1)
                                 e0))]
                [v0 (in-value (key-part (list-ref slots 2) row))]
                [v (in-value (if (and (db? s) (keyword? a) (not (ANY? v0)) (not (eid? v0)) (attr-ref? s a))
                                 (or (resolve-eid s v0) v0)
                                 v0))]
                [want (in-value (list* e a v (for/list ([slot (drop slots 3)]) (key-part slot row))))]
                [found (in-value (hash-ref! memo want (lambda () (matches want))))]
                #:when (pair? found)
                [nv (if (zero? k) (list (vector)) found)])
      (if (zero? k) row (vector-append row nv))))
  ;; a blank drops what told two datoms apart: equal rows can come out
  (define has-blank? (and (> k 0) (memq 'blank slots)))
  (make-rel (append (rel-vars r) new-vars) (if has-blank? (dedupe rows) rows)))

;; ---------------------------------------------------------------- functions

(define (static-fn c f)
  (cond
    [(hash-ref (current-query-functions) f #f)]
    [(eq? f 'fulltext) (lambda args (fulltext args))]
    [(hash-ref builtins f #f)]
    [else (query-error "Unknown function '~a" f)]))

;; (f args...) compiled against columns: row -> result
(define (compile-call c pos f args)
  (define fg
    (if (var? f)
        (let ([g (getter c pos f)])
          (lambda (row)
            (define p (g row))
            (unless (procedure? p) (query-error "~a is not a function" f))
            p))
        (let ([p (static-fn c f)]) (lambda (row) p))))
  (define gs (for/list ([a args]) (getter c pos a)))
  (define (arg g a row)
    (define v (g row))
    (when (ANY? v) (query-error "Insufficient bindings: ~a is not bound in (~a ...)" a f))
    v)
  ;; one, two or three arguments: no list for each row
  (match* (gs args)
    [((list g1) (list a1)) (lambda (row) ((fg row) (arg g1 a1 row)))]
    [((list g1 g2) (list a1 a2)) (lambda (row) ((fg row) (arg g1 a1 row) (arg g2 a2 row)))]
    [((list g1 g2 g3) (list a1 a2 a3)) (lambda (row) ((fg row) (arg g1 a1 row) (arg g2 a2 row) (arg g3 a3 row)))]
    [(_ _) (lambda (row)
             (apply (fg row) (for/list ([g gs] [a args]) (arg g a row))))]))

;; (fulltext $ :attr query opts?) or (fulltext $ query opts?)
(define (fulltext args)
  (match args
    [(list (? db? d) (? keyword? a) (? string? s) opts ...) (ft d a s (if (null? opts) #hash() (car opts)))]
    [(list (? db? d) (? string? s) opts ...) (ft d #f s (if (null? opts) #hash() (car opts)))]
    [_ (query-error "fulltext takes a source, an optional attribute, a query and options")]))
(define (ft d a s opts)
  (when (and a (not (attr-auto-domain? d a)))
    (query-error ":db.fulltext/autoDomain is not true for ~a" (edn->string a)))
  (define top (hash-ref opts (kw "top") 10))
  (fulltext-search d s #:attr a #:top (if (exact-positive-integer? top) top 10)))

;; ---------------------------------------------------------------- rules

(define (eval-rule-call c cl r)
  (match-define (c-rule src name args) cl)
  (define defs (hash-ref (ctx-rules c) name
                         (lambda () (query-error "Unknown rule '~a" name))))
  (define pos (pos-of (rel-vars r)))
  (define gs (for/list ([a args]) (getter c pos a)))
  ;; the arguments the call binds: first place of each free variable
  (define-values (slots new-vars)
    (for/fold ([slots '()] [new '()] #:result (values (reverse slots) (reverse new)))
              ([a args])
      (cond
        [(and (var? a) (not (hash-ref pos a #f)))
         (define k (index-of new a))
         (if k
             (values (cons (cons 'same (- (length new) 1 k)) slots) new)
             (values (cons (cons 'new (length new)) slots) (cons a new)))]
        [else (values (cons #f slots) new)])))
  (define k (length new-vars))
  (define groups (make-hash))
  (define order '())
  (for ([row (rel-rows r)])
    (define key (cons name (for/list ([g gs]) (g row))))
    (unless (hash-has-key? groups key) (set! order (cons key order)))
    (hash-update! groups key (lambda (l) (cons row l)) '()))
  (define rows
    (append*
     (for/list ([key (reverse order)])
       (define answers
         (for*/list ([ans (call-rule c key defs)]
                     [nv (in-value (let ([nv (make-vector k #f)])
                                     (and (for/and ([slot slots] [x ans])
                                            (cond [(not slot) #t]
                                                  [(eq? (car slot) 'new) (vector-set! nv (cdr slot) x) #t]
                                                  [else (equal? (vector-ref nv (cdr slot)) x)]))
                                          nv)))]
                     #:when nv)
           nv))
       (for*/list ([row (reverse (hash-ref groups key))]
                   [nv (if (zero? k) (if (null? answers) '() (list (vector))) answers)])
         (if (zero? k) row (vector-append row nv))))))
  ;; an argument written _ drops a column of the answers: equal rows can come out
  (make-rel (append (rel-vars r) new-vars) (if (and (> k 0) (memq '_ args)) (dedupe rows) rows)))

(define (table c key) (hash-ref! (ctx-tables c) key (lambda () (make-hash))))
(define (answers-of c key) (hash-keys (table c key)))

(define (call-rule c key defs)
  (cond
    [(set-member? (ctx-complete c) key) (answers-of c key)]
    [(fixpoint) (eval-key c key defs)]
    [else
     (define fp (vector (make-hash) (box #f) (mutable-set) (make-hash) (box #f)))
     (parameterize ([fixpoint fp])
       (let loop ()
         (set-box! (vector-ref fp 1) #f)
         (set-box! (vector-ref fp 4) #f)
         (hash-clear! (vector-ref fp 0))
         (check-time c)
         (eval-key c key defs)
         ;; another round only when a call met itself and the tables grew;
         ;; with no cycle, every table was finished before it was read
         (when (and (unbox (vector-ref fp 1)) (unbox (vector-ref fp 4))) (loop))))
     (for ([k (vector-ref fp 2)]) (set-add! (ctx-complete c) k))
     (answers-of c key)]))

(define (eval-key c key defs)
  (define fp (fixpoint))
  (define visited (vector-ref fp 0))
  (set-add! (vector-ref fp 2) key)
  (cond
    [(set-member? (ctx-complete c) key) (answers-of c key)]
    [(hash-has-key? visited key)
     (when (hash-ref (vector-ref fp 3) key #f) (set-box! (vector-ref fp 4) #t))
     (answers-of c key)]
    [else
     (hash-set! visited key #t)
     (hash-set! (vector-ref fp 3) key #t)
     (define tbl (table c key))
     (define vals (cdr key))
     (for ([r defs] #:when (= (length (rule-head r)) (length vals)))
       (define start
         (for/fold ([env (hasheq)]) ([h (rule-head r)] [v vals])
           (and env (if (ANY? v) env (unify env h v)))))
       (when start
         (for ([req (rule-required r)])
           (unless (hash-has-key? start req)
             (query-error "Insufficient bindings: ~a is required in rule (~a ...)" req (rule-name r))))
         (define svars (hash-keys start))
         (define start-rel (rel svars (list (for/vector ([v svars]) (hash-ref start v))) 1))
         (define res (eval-clauses c (rule-body r) start-rel (list->seteq (rule-head r))))
         (unless (rel-empty? res)
           (for ([h (rule-head r)])
             (unless (memq h (rel-vars res))
               (query-error "Insufficient bindings: ~a in the head of rule ~a is not bound by its body"
                            h (rule-name r))))
           (for ([row (project-rows res (rule-head r))])
             (define ans (vector->list row))
             (unless (hash-has-key? tbl ans)
               (hash-set! tbl ans #t)
               (set-box! (vector-ref fp 1) #t))))))
     (hash-remove! (vector-ref fp 3) key)
     (hash-keys tbl)]))

;; ---------------------------------------------------------------- :find

(define (agg-fn c name)
  (case name
    [(count) length]
    [(count-distinct) (lambda (xs) (length (remove-duplicates xs)))]
    [(sum) (lambda (xs) (apply + xs))]
    [(avg) (lambda (xs) (if (null? xs) nil (let ([s (/ (apply + xs) (length xs))])
                                             (if (exact? s) (exact->inexact s) s))))]
    [(median) (lambda (xs) (median xs))]
    [(variance) variance]
    [(stddev) (lambda (xs) (sqrt (variance xs)))]
    [(min) (lambda (xs . n) (extreme xs value<? n))]
    [(max) (lambda (xs . n) (extreme xs (lambda (a b) (value<? b a)) n))]
    [(distinct) (lambda (xs) (list->set xs))]
    [(rand) (lambda (xs . n) (if (null? n) (list-ref xs (random (length xs)))
                                 (for/list ([_ (car n)]) (list-ref xs (random (length xs))))))]
    [(sample) (lambda (xs . n) (take (shuffle (remove-duplicates xs)) (min (car n) (length (remove-duplicates xs)))))]
    [else
     (define f (hash-ref (current-query-functions) name #f))
     (unless f (query-error "Unknown aggregate '~a" name))
     f]))

(define (extreme xs less? n)
  (define sorted (sort xs less?))
  (if (null? n)
      (car sorted)
      (apply edn-vector (sort-values (take sorted (min (car n) (length sorted)))))))
(define (median xs)
  (define s (sort xs <))
  (define n (length s))
  (if (odd? n) (list-ref s (quotient n 2))
      (/ (+ (list-ref s (sub1 (quotient n 2))) (list-ref s (quotient n 2))) 2)))
(define (variance xs)
  (define n (length xs))
  (define m (/ (apply + xs) n))
  (exact->inexact (/ (for/sum ([x xs]) (sqr (- x m))) n)))

(define (find-element-vars e)
  (match e
    [(fvar v) (list v)]
    [(fagg _ args) (filter var? args)]
    [(fpull v p) (if (var? p) (list v p) (list v))]))

;; the relation -> list of result rows (lists), before shaping.
;; Every relation is a set of rows (each clause keeps it so), so when the
;; columns asked for are all the relation has, there is nothing to make unique.
(define (run-find c qy r)
  (define elems (query-find qy))
  (define cols (remove-duplicates (append (append-map find-element-vars elems) (query-with qy))))
  (define tuples
    (cond [(rel-empty? r) '()]
          [else
           (for ([v cols]) (unless (memq v (rel-vars r)) (query-error "~a is not bound" v)))
           (if (= (length cols) (length (rel-vars r)))
               (project-rows r cols)
               (dedupe (project-rows r cols)))]))
  (define cpos (pos-of cols))
  (define (ix v) (hash-ref cpos v))
  (define (value-of e tuple)
    (match e
      [(fvar v) (vector-ref tuple (ix v))]
      [(fpull v p)
       (define pat (if (var? p) (vector-ref tuple (ix p)) p))
       (or (pull (source c '$) pat (vector-ref tuple (ix v))) nil)]))
  (cond
    [(not (ormap fagg? elems))
     (define rows (for/list ([t tuples]) (for/list ([e elems]) (value-of e t))))
     ;; the find elements are fewer than the columns only when :with or a pull pattern adds some
     (if (= (length elems) (length cols)) rows (dedupe rows))]
    [else
     (define group-ixs (for*/list ([e elems] #:unless (fagg? e) [v (find-element-vars e)]) (ix v)))
     (define key-of
       (match group-ixs
         ['() (lambda (t) #t)]
         [(list i) (lambda (t) (vector-ref t i))]
         [is (lambda (t) (for/list ([i is]) (vector-ref t i)))]))
     (define groups (make-hash))
     (define order '())
     (for ([t tuples])
       (define k (key-of t))
       (define old (hash-ref groups k #f))
       (if old
           (hash-set! groups k (cons t old))
           (begin (set! order (cons k order)) (hash-set! groups k (list t)))))
     (for/list ([k (reverse order)])
       (define ts (reverse (hash-ref groups k)))
       (define rep (car ts))
       (for/list ([e elems])
         (match e
           [(fagg 'aggregate (list f-var x))
            (define f (vector-ref rep (ix f-var)))
            (define i (ix x))
            (f (map (lambda (t) (vector-ref t i)) ts))]
           [(fagg (and name (or 'argmax 'argmin)) (list (? var? key) (? var? x)))
            ;; the greatest (smallest) key wins; on a tie, the greatest (smallest) x
            (define ki (ix key))
            (define xi (ix x))
            (define (better? p q)
              (define c (value-compare (vector-ref p ki) (vector-ref q ki)))
              (define c* (if (zero? c) (value-compare (vector-ref p xi) (vector-ref q xi)) c))
              (if (eq? name 'argmax) (> c* 0) (< c* 0)))
            (vector-ref (for/fold ([best rep]) ([t (cdr ts)]) (if (better? t best) t best)) xi)]
           [(fagg 'count (list (? var?))) (length ts)]
           [(fagg name args)
            (define i (ix (last args)))
            (define extra (for/list ([a (drop-right args 1)])
                            (if (var? a)
                                (hash-ref (ctx-consts c) a (lambda () (query-error "~a is not an input" a)))
                                a)))
            (apply (agg-fn c name) (map (lambda (t) (vector-ref t i)) ts) extra)]
           [_ (value-of e rep)])))]))

(define (shape qy rows)
  (define elems (query-find qy))
  (define find-vars (for/list ([e elems]) (and (fvar? e) (fvar-var e))))
  (define ordered
    (if (null? (query-order-by qy))
        rows
        (sort rows (lambda (a b)
                     (let loop ([os (query-order-by qy)])
                       (cond [(null? os) #f]
                             [else
                              (define i (index-of find-vars (car (car os))))
                              (define cmp (value-compare (list-ref a i) (list-ref b i)))
                              (define cmp* (if (eq? (cdr (car os)) 'desc) (- cmp) cmp))
                              (cond [(< cmp* 0) #t] [(> cmp* 0) #f] [else (loop (cdr os))])]))))))
  (define offset (or (query-offset qy) 0))
  (define limit (query-limit qy))
  (define windowed
    (let* ([xs (if (> offset 0) (if (> offset (length ordered)) '() (drop ordered offset)) ordered)]
           [xs (if (and limit (>= limit 0) (< limit (length xs))) (take xs limit) xs)])
      xs))
  (define (row->out r)
    (define ks (query-keys qy))
    (cond
      [(not ks) (apply edn-vector r)]
      [else (for/hash ([k (cdr ks)] [v r])
              (values (case (car ks)
                        [(keys) (kw (format "~a" k))]
                        [(syms) k]
                        [(strs) (format "~a" k)])
                      v))]))
  (case (query-find-spec qy)
    [(scalar) (if (null? windowed) nil (car (car windowed)))]
    [(coll) (map car windowed)]
    [(tuple) (if (null? windowed) nil (apply edn-vector (car windowed)))]
    [else
     (if (or (pair? (query-order-by qy)) limit (> offset 0) (ormap fpull? elems))
         (map row->out windowed)
         (list->set (map row->out windowed)))]))

;; ---------------------------------------------------------------- ordered reads
;; A timeline: [:find … :where [?e :a ?v] … :order-by [?v :desc …] :limit n].
;; Read the sorted index of :a in the order asked, run the other clauses on
;; the entities met, a chunk at a time, and stop as soon as offset + limit rows
;; are sure: when the order value has moved past the one at which there were
;; enough.  If the schema has a tuple [:k :a] and ?e's :k is given by :in, the
;; tuple's index is read for each key instead (a room's events, an actor's
;; notes).  When the other clauses are rare and the read goes on too long, it
;; gives up and the query runs the ordinary way.

(define DRIVE-BUDGET 20000)            ; index entries to read before giving up
(struct top-marker ())                 ; greater than every value (ranks last)
(define TOP (top-marker))

(define (ordered-read c qy start keep)
  (define order (query-order-by qy))
  (define where (query-where qy))
  (define d (hash-ref (ctx-sources c) '$ #f))
  (define want (+ (or (query-offset qy) 0) (or (query-limit qy) 0)))
  (and (query-limit qy) (db? d) (pair? order)
       (eq? (query-find-spec qy) 'rel)
       (not (ormap fagg? (query-find qy)))
       (let* ([v (car (car order))]
              [desc? (eq? (cdr (car order)) 'desc)]
              [pat (findf (lambda (cl) (match cl
                                         [(c-pattern '$ (list (? var? e) (? keyword?) (== v))) (not (eq? e v))]
                                         [_ #f]))
                          where)])
         (and pat
              (let ()
                (match-define (c-pattern _ (list e a _)) pat)
                (define-values (lo hi used) (pattern-range c pat where (list->seteq (rel-vars start))))
                (define keyed (tuple-route c d where e a start))
                (define rest (for/list ([cl where] #:unless (or (eq? cl pat) (memq cl used)
                                                                (and keyed (eq? cl (vector-ref keyed 3)))))
                               cl))
                (define keep-vars (set->list keep))
                (cond
                  [keyed
                   ;; one walk for each key, over the tuple [key v]
                   (match-define (vector t kvar keys _) keyed)
                   (define base (rel-remove-var start kvar))
                   (and base
                        (let loop ([keys keys] [acc '()])
                          (cond
                            [(null? keys)
                             (trace! c "~a by the sorted index of ~a, ~a, ~a keys"
                                     (string-join (map clause->string (list* pat (vector-ref keyed 3) used)) " ")
                                     (edn->string t) (if desc? 'desc 'asc) (length (vector-ref keyed 2)))
                             (make-rel keep-vars (dedupe acc))]
                            [else
                             (define k (car keys))
                             (define (scan proc)
                               (db-range-for-each d t
                                                  (cons (vector k (if lo (car lo) nil)) (if lo (cdr lo) #t))
                                                  (cons (vector k (if hi (car hi) TOP)) (if hi (cdr hi) #t))
                                                  desc?
                                                  (lambda (ev tv) (proc ev (vector-ref tv 1)))))
                             (define got (drive c scan rest base e v (list (cons kvar k)) keep-vars want))
                             (and got (loop (cdr keys) (append got acc)))])))]
                  [(not (= 1 (rel-n start))) #f]
                  ;; reading a whole attribute in order: only when the query keeps many of its entries
                  ;; (a tuple read above covers only its keys' own entries, so it needs no such check)
                  [(not (worth-reading-in-order? c d where start a want))
                   (trace! c "~a: the ordinary plan is smaller than reading ~a in order"
                           (clause->string pat) (edn->string a))
                   #f]
                  [else
                   (define got (drive c (lambda (proc) (db-range-for-each d a lo hi desc? proc))
                                      rest start e v '() keep-vars want))
                   (trace! c "~a by the sorted index of ~a, ~a"
                           (string-join (map clause->string (cons pat used)) " ") (edn->string a)
                           (if desc? 'desc 'asc))
                   (and got (make-rel keep-vars got))]))))))

;; Reading in order needs about want × total / G entries, where G is what the
;; whole query gives and total what the attribute holds; the ordinary plan
;; costs about G.  G comes from the planner's own estimates, played through
;; without running anything.  (The budget in `drive` still catches a wrong guess.)
(define (worth-reading-in-order? c d where start a want)
  (define total (max 1 (db-attr-count d a)))
  (define g
    (let loop ([pending (filter (lambda (cl) (or (c-pattern? cl) (c-rule? cl) (c-or? cl))) where)]
               [rows (max 1 (rel-n start))]
               [bound (list->seteq (rel-vars start))])
      (cond
        [(null? pending) rows]
        [else
         (define cl (argmin (lambda (cl) (cost c cl rows bound where)) pending))
         (loop (remq cl pending)
               (max 1 (cost c cl rows bound where))
               (set-union bound (list->seteq (clause-vars cl))))])))
  (> (* g g) (* (max 1 want) total)))

;; The rows (over keep-vars) of the first entries of scan that pass `rest`,
;; enough for `want` and every row tied with the last; #f when over budget.
(define (drive c scan rest base e v extra keep-vars want)
  (define brow (car (rel-rows base)))
  (define vars (append (rel-vars base) (list e v) (map car extra)))
  (define seen (make-hash))
  (define out '())
  (define buf '())
  (define nbuf 0)
  (define chunk 32)
  (define read 0)
  (define boundary #f)                  ; the order value at which there were enough
  (define over? #f)
  (define (flush!)
    (unless (null? buf)
      (define seed (make-rel vars (for/list ([p (reverse buf)])
                                    (vector-append brow (vector (car p) (cdr p))
                                                   (for/vector ([x extra]) (cdr x))))))
      (define res (eval-clauses c rest seed (list->seteq keep-vars)))
      (unless (rel-empty? res)
        (for ([row (project-rows res keep-vars)] #:unless (hash-ref seen row #f))
          (hash-set! seen row #t)
          (set! out (cons row out))))
      (set! buf '())
      (set! nbuf 0)
      ;; the next chunk: what the rows still missing need, at the rate seen so far
      (define got (hash-count seen))
      (set! chunk (if (zero? got)
                      (min 2048 (* 2 chunk))
                      (max 16 (min 2048 (ceiling (* 1.3 (max 1 (- want got)) (/ read got)))))))))
  (when (> want 0)
    (scan (lambda (ev vv)
            (set! read (add1 read))
            (cond
              [(and boundary (not (zero? (value-compare vv boundary)))) (flush!) #f]
              [(> read DRIVE-BUDGET) (set! over? #t) #f]
              [else
               (set! buf (cons (cons ev vv) buf))
               (set! nbuf (add1 nbuf))
               (when (>= nbuf chunk)
                 (flush!)
                 (when (and (not boundary) (>= (hash-count seen) want)) (set! boundary vv)))
               #t])))
    (flush!))
  (and (not over?) out))

(define (rel-remove-var r v)
  ;; r without the column v, when that leaves one row (or r had no such column)
  (cond
    [(not (memq v (rel-vars r))) (and (= 1 (rel-n r)) r)]
    [else
     (define rest (remq v (rel-vars r)))
     (define p (distinct-project r rest))
     (and (= 1 (rel-n p)) p)]))

;; A tuple attribute [k a] whose key the query gives: (vector tuple-attr kvar keys key-pattern), or #f.
(define (tuple-route c d where e a start)
  (for*/or ([(t _) (db-schema d)]
            [parts (in-value (attr-tuple-attrs d t))]
            #:when (and parts (= 2 (length parts)) (eq? (cadr parts) a)))
    (define k (car parts))
    (for/or ([cl where])
      (match cl
        [(c-pattern '$ (list (== e) (== k) (? var? kv)))
         (and (memq kv (rel-vars start))
              (vector t kv (remove-duplicates (for/list ([row (project-rows start (list kv))]) (vector-ref row 0)))
                      cl))]
        [(c-pattern '$ (list (== e) (== k) kv))
         #:when (not (or (var? kv) (blank? kv)))
         (vector t (string->uninterned-symbol "?key") (list kv) cl)]
        [_ #f]))))

;; ---------------------------------------------------------------- entry

;; SNS queries come in a few fixed shapes, asked again and again with other
;; inputs.  The parsed form of a query (and of a rules vector) is kept, so the
;; same text is read once; `prepare` does it up front and hands back a function.
;;
;; The cache is an immutable hash in a box: read with no lock, and replaced whole with box-cas!.  A mutable hash
;; table takes a lock on every use, and Racket 9's parallel threads (thread #:pool), which share it, queued on
;; that lock: short queries from 4 threads on 4 cores took 90 µs each instead of 12.  A lost race only parses a
;; query twice.
(define parsed-cache (box (hash)))
(define rules-cache (make-weak-hasheq))

(define (parsed qf)
  (cond
    [(query? qf) qf]
    [(hash-ref (unbox parsed-cache) qf #f)]
    [else
     (define qy (parse-query qf))
     (let retry ()
       (define old (unbox parsed-cache))
       (define new (hash-set (if (> (hash-count old) 1024) (hash) old) qf qy))
       (unless (box-cas! parsed-cache old new) (retry)))
     qy]))

(define (q query-form . args) (run query-form args #f))

;; (define timeline (prepare "[:find ... :in $ ?me :where ...]"))
;; (timeline db me) is (q "[:find ...]" db me), with the parsing done once.
(define (prepare query-form)
  (define qy (parse-query query-form))
  (procedure-rename (lambda args (run qy args #f)) 'prepared-query))

;; The order the planner ran the clauses in, with row counts.
(define (explain-plan query-form . args)
  (define tr (box '()))
  ;; a query that fails or runs out of time still shows how far it got
  (with-handlers ([exn:fail? (lambda (e)
                               (set-box! tr (cons (format "stopped: ~a" (exn-message e)) (unbox tr))))])
    (run query-form args tr))
  (reverse (unbox tr)))

(define (run query-form args trace)
  (define qy (parsed query-form))
  (define ins (query-in qy))
  (unless (= (length ins) (length args))
    (query-error "Wrong number of arguments for bindings ~a, ~a required, ~a provided"
                 (map binding->string ins) (length ins) (length args)))
  (define sources (for/hasheq ([b ins] [a args] #:when (src-sym? b)) (values b a)))
  (define rules
    (for/fold ([h (hasheq)]) ([b ins] [a args] #:when (rules-sym? b))
      (for/fold ([h h]) ([r (if (or (string? a) (not (or (vector? a) (pair? a))))
                                (parse-rules a)
                                (hash-ref! rules-cache a (lambda () (parse-rules a))))])
        (hash-update h (rule-name r) (lambda (l) (append l (list r))) '()))))
  (define start
    (for/fold ([r unit-rel]) ([b ins] [a args] #:unless (or (src-sym? b) (rules-sym? b)))
      (extend-by-binding r b (lambda (row) a))))
  ;; inputs with one value for the whole query (scalars, or anything bound once)
  (define consts
    (if (= 1 (rel-n start))
        (for/hasheq ([v (rel-vars start)] [x (car (rel-rows start))]) (values v x))
        (hasheq)))
  (define c (ctx sources rules
                 (and (query-timeout qy) (+ (current-inexact-milliseconds) (query-timeout qy)))
                 (make-hash) (mutable-set) trace consts))
  (define keep (list->seteq (append (append-map find-element-vars (query-find qy))
                                    (query-with qy))))
  (parameterize ([current-deadline (ctx-deadline c)])
    (define r (or (ordered-read c qy start keep)
                  (eval-clauses c (query-where qy) start keep)))
    (shape qy (run-find c qy r))))
