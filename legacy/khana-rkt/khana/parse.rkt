#lang racket/base
;; From EDN to the shape of a query.
(require racket/list racket/string racket/set racket/match "edn.rkt")

(provide (struct-out query) (struct-out fvar) (struct-out fagg) (struct-out fpull)
         (struct-out c-pattern) (struct-out c-pred) (struct-out c-fn) (struct-out c-rule)
         (struct-out c-not) (struct-out c-or)
         (struct-out b-tuple) (struct-out b-coll)
         (struct-out rule)
         parse-query parse-rules
         var? blank? src-sym? rules-sym? term-vars binding-vars clause-vars
         query-error)

(struct query (find-spec find keys with in where order-by limit offset timeout) #:transparent)
;; find elements
(struct fvar (var) #:transparent)
(struct fagg (name args) #:transparent)            ; args: terms, the last one is the variable
(struct fpull (var pattern) #:transparent)         ; pattern: a value or a variable
;; where clauses
(struct c-pattern (src terms) #:transparent)       ; [$? e a v tx?]
(struct c-pred (fn args) #:transparent)            ; [(f ?x ...)]
(struct c-fn (fn args binding) #:transparent)      ; [(f ?x ...) binding]
(struct c-rule (src name args) #:transparent)      ; (name ?x ...)
(struct c-not (src join clauses) #:transparent)    ; join: #f for not, a list for not-join
(struct c-or (src join required branches) #:transparent) ; join: #f for or; branches: lists of clauses
;; bindings: a symbol, or one of these
(struct b-tuple (items) #:transparent)             ; [?a ?b]
(struct b-coll (item) #:transparent)               ; [?a ...]
;; rules
(struct rule (name head required body) #:transparent) ; head: all vars; required: the [?x] ones

(define (query-error fmt . args)
  (raise (exn:fail (string-append "Query: " (apply format fmt args)) (current-continuation-marks))))

(define (sym-prefix? x p) (and (symbol? x) (string-prefix? (symbol->string x) p)))
(define (var? x) (sym-prefix? x "?"))
(define (blank? x) (eq? x '_))
(define (src-sym? x) (sym-prefix? x "$"))
(define (rules-sym? x) (eq? x '%))
(define DOTS '...)

(define (seq->list v) (cond [(vector? v) (vector->list v)] [(list? v) v] [else #f]))

;; ---------------------------------------------------------------- top

(define find-kws (map kw '("find" "keys" "syms" "strs" "with" "in" "where"
                            "order-by" "limit" "offset" "timeout")))

;; [:find ... :where ...] -> {:find [...] :where [...]}
(define (vector->query-map xs)
  (let loop ([xs xs] [cur #f] [m (hash)])
    (cond
      [(null? xs) m]
      [(and (keyword? (car xs)) (memq (car xs) find-kws))
       (when (hash-has-key? m (car xs)) (query-error "~a given twice" (edn->string (car xs))))
       (loop (cdr xs) (car xs) (hash-set m (car xs) '()))]
      [(keyword? (car xs)) (query-error "Unknown query clause ~a" (edn->string (car xs)))]
      [(not cur) (query-error "Query should start with a keyword, got ~a" (edn->string (car xs)))]
      [else (loop (cdr xs) cur (hash-update m cur (lambda (l) (append l (list (car xs))))))])))

(define (parse-query q)
  (define m
    (cond [(string? q) (parse-query* (string->edn q))]
          [else (parse-query* q)]))
  m)

(define (parse-query* q)
  (define m
    (cond [(vector? q) (vector->query-map (vector->list q))]
          [(list? q) (vector->query-map q)]
          [(hash? q) (for/hash ([(k v) q])
                       (values k (if (memq k (map kw '("limit" "offset" "timeout")))
                                     (list v)
                                     (or (seq->list v) (list v)))))]
          [else (query-error "Query should be a vector or a map, got ~a" (edn->string q))]))
  (define (get k) (hash-ref m (kw k) #f))
  (define find-raw (or (get "find") (query-error ":find is missing")))
  (define-values (spec elems) (parse-find find-raw))
  (define keys
    (for/or ([k '("keys" "syms" "strs")])
      (define v (get k))
      (and v (cons (string->symbol k) v))))
  (when (and keys (not (= (length (cdr keys)) (length elems))))
    (query-error "Count of :~a must match count of :find" (car keys)))
  (define with (or (get "with") '()))
  (for ([w with]) (unless (var? w) (query-error ":with takes variables, got ~a" (edn->string w))))
  (define in (map parse-binding (or (get "in") (list '$))))
  (define where (map parse-clause (or (get "where") '())))
  (define order (parse-order-by (get "order-by")))
  (define (one k) (define v (get k)) (and v (pair? v) (car v)))
  (define q* (query spec elems keys with in where order (one "limit") (one "offset") (one "timeout")))
  (check-query q*)
  q*)

;; ---------------------------------------------------------------- :find

(define (parse-find xs)
  (cond
    [(and (= (length xs) 2) (eq? (cadr xs) '|.|))
     (values 'scalar (list (parse-find-elem (car xs))))]
    [(and (= (length xs) 1) (vector? (car xs)))
     (define inner (vector->list (car xs)))
     (cond
       [(and (= (length inner) 2) (eq? (cadr inner) DOTS))
        (values 'coll (list (parse-find-elem (car inner))))]
       [else (values 'tuple (map parse-find-elem inner))])]
    [(null? xs) (query-error ":find is empty")]
    [else (values 'rel (map parse-find-elem xs))]))

(define (parse-find-elem x)
  (cond
    [(var? x) (fvar x)]
    [(and (list? x) (pair? x) (eq? (car x) 'pull))
     (match x
       [(list 'pull (? var? v) pat) (fpull v pat)]
       [(list 'pull (? src-sym?) (? var? v) pat) (fpull v pat)]
       [_ (query-error "Bad pull ~a" (edn->string x))])]
    [(and (list? x) (pair? x) (symbol? (car x)))
     (define args (cdr x))
     (unless (and (pair? args) (var? (last args)))
       (query-error "Aggregate ~a should end with a variable" (edn->string x)))
     (fagg (car x) args)]
    [else (query-error "Bad :find element ~a" (edn->string x))]))

(define (parse-order-by xs)
  (cond
    [(not xs) '()]
    [else
     (define items (if (and (= (length xs) 1) (vector? (car xs))) (vector->list (car xs)) xs))
     (let loop ([items items] [acc '()])
       (cond
         [(null? items) (reverse acc)]
         [(var? (car items))
          (define dir (and (pair? (cdr items)) (keyword? (cadr items)) (cadr items)))
          (define d (cond [(not dir) 'asc]
                          [(eq? dir (kw "asc")) 'asc]
                          [(eq? dir (kw "desc")) 'desc]
                          [else (query-error "Bad :order-by direction ~a" (edn->string dir))]))
          (loop (if dir (cddr items) (cdr items)) (cons (cons (car items) d) acc))]
         [else (query-error "Bad :order-by ~a" (edn->string (car items)))]))]))

;; ---------------------------------------------------------------- bindings

(define (parse-binding x)
  (cond
    [(or (var? x) (blank? x) (src-sym? x) (rules-sym? x)) x]
    [(vector? x)
     (define xs (vector->list x))
     (cond
       [(and (= (length xs) 2) (eq? (cadr xs) DOTS)) (b-coll (parse-binding (car xs)))]
       [(and (= (length xs) 1) (vector? (car xs))) (b-coll (parse-binding (car xs)))]
       [(null? xs) (query-error "Empty binding")]
       [else (b-tuple (map parse-binding xs))])]
    [else (query-error "Bad binding ~a" (edn->string x))]))

(define (binding-vars b)
  (cond [(var? b) (list b)]
        [(b-tuple? b) (append-map binding-vars (b-tuple-items b))]
        [(b-coll? b) (binding-vars (b-coll-item b))]
        [else '()]))

;; ---------------------------------------------------------------- :where

(define (term-vars ts)
  (append-map (lambda (t) (cond [(var? t) (list t)]
                                [(vector? t) (term-vars (vector->list t))]
                                [else '()]))
              ts))

(define (parse-clause c)
  (cond
    [(vector? c)
     (define xs (vector->list c))
     (cond
       [(null? xs) (query-error "Empty clause")]
       [(list? (car xs))
        ;; [(f args) binding?]
        (define call (car xs))
        (when (null? call) (query-error "Empty call in ~a" (edn->string c)))
        (define fn (car call))
        (case (length xs)
          [(1) (c-pred fn (cdr call))]
          [(2) (c-fn fn (cdr call) (parse-binding (cadr xs)))]
          [else (query-error "Bad clause ~a" (edn->string c))])]
       [else
        (define-values (src terms) (if (src-sym? (car xs)) (values (car xs) (cdr xs)) (values '$ xs)))
        (when (or (null? terms) (> (length terms) 4))
          (query-error "Bad pattern ~a" (edn->string c)))
        (c-pattern src terms)])]
    [(and (list? c) (pair? c))
     (define-values (src xs) (if (src-sym? (car c)) (values (car c) (cdr c)) (values #f c)))
     (define head (car xs))
     (case head
       [(not) (c-not src #f (map parse-clause (cdr xs)))]
       [(not-join)
        (define vars (seq->list (cadr xs)))
        (unless (and vars (andmap var? vars)) (query-error "Bad not-join vars in ~a" (edn->string c)))
        (c-not src vars (map parse-clause (cddr xs)))]
       [(or) (c-or src #f '() (map parse-branch (cdr xs)))]
       [(or-join)
        (define spec (seq->list (cadr xs)))
        (define-values (req free)
          (if (and (pair? spec) (vector? (car spec)))
              (values (vector->list (car spec)) (cdr spec))
              (values '() spec)))
        (c-or src (append req free) req (map parse-branch (cddr xs)))]
       [(and) (query-error "and is only allowed inside or")]
       [else
        (unless (symbol? head) (query-error "Bad clause ~a" (edn->string c)))
        (c-rule (or src '$) head (cdr xs))])]
    [else (query-error "Bad clause ~a" (edn->string c))]))

(define (parse-branch b)
  (if (and (list? b) (pair? b) (eq? (car b) 'and))
      (map parse-clause (cdr b))
      (list (parse-clause b))))

;; Variables a clause mentions (what it can bind, or must be given).
(define (clause-vars c)
  (remove-duplicates
   (match c
     [(c-pattern _ ts) (term-vars ts)]
     [(c-pred f args) (term-vars (cons f args))]
     [(c-fn f args b) (append (term-vars (cons f args)) (binding-vars b))]
     [(c-rule _ _ args) (term-vars args)]
     [(c-not _ join cs) (or join (append-map clause-vars cs))]
     [(c-or _ join _ bs) (or join (append-map (lambda (b) (append-map clause-vars b)) bs))])))

;; ---------------------------------------------------------------- rules

(define (parse-rules v)
  (define defs (or (seq->list (if (string? v) (string->edn v) v))
                   (query-error "Rules should be a vector")))
  (for/list ([d defs])
    (define xs (or (seq->list d) (query-error "Bad rule ~a" (edn->string d))))
    (when (null? xs) (query-error "Empty rule"))
    (define head (car xs))
    (unless (and (list? head) (pair? head) (symbol? (car head)))
      (query-error "Bad rule head ~a" (edn->string head)))
    (define args (cdr head))
    (define-values (req free)
      (if (and (pair? args) (vector? (car args)))
          (values (vector->list (car args)) (cdr args))
          (values '() args)))
    (define vars (append req free))
    (unless (andmap var? vars) (query-error "Rule head takes variables: ~a" (edn->string head)))
    (rule (car head) vars req (map parse-clause (cdr xs)))))

;; ---------------------------------------------------------------- checks

(define (check-query q)
  (define where-vars (append-map clause-vars (query-where q)))
  (define in-vars (append-map binding-vars (query-in q)))
  (define known (list->seteq (append where-vars in-vars)))
  (define (need v where)
    (unless (set-member? known v)
      (query-error "~a variable ~a is not bound in :in or :where" where v)))
  (for ([e (query-find q)])
    (match e
      [(fvar v) (need v ":find")]
      [(fagg _ args) (for ([a args] #:when (var? a)) (unless (set-member? known a)
                                                       (need a ":find")))]
      [(fpull v pat) (need v ":find") (when (var? pat) (need pat ":find"))]))
  (for ([w (query-with q)]) (need w ":with"))
  (define find-vars (for/list ([e (query-find q)] #:when (fvar? e)) (fvar-var e)))
  (for ([o (query-order-by q)])
    (unless (memq (car o) find-vars)
      (query-error ":order-by variable ~a should be in :find" (car o))))
  (for ([c (query-where q)]) (check-clause c)))

(define (check-clause c)
  (match c
    [(c-or _ join _ branches)
     (unless join
       (define vss (for/list ([b branches]) (list->seteq (append-map clause-vars b))))
       (unless (or (null? vss) (andmap (lambda (s) (equal? s (car vss))) vss))
         (query-error "All clauses in 'or' must use the same set of free vars")))
     (for* ([b branches] [x b]) (check-clause x))]
    [(c-not _ _ cs) (for ([x cs]) (check-clause x))]
    [_ (void)]))
