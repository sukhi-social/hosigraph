#lang racket/base
;; ActivityPub: a schema, rules for the questions every server asks, and a way
;; from ActivityStreams JSON (as a server receives it) to a transaction.
;;
;; The khana holds "now", so an activity changes what is there: Create and
;; Update put the object in, Delete takes it out, Undo takes the undone
;; activity out, Accept of a Follow marks the follow accepted.
;;
;;   (require khana/vocab/activitypub)
;;   (define db (db-with (empty-db ap-schema) (ap->tx db0 json)))
;;   (q "[:find ?n :in $ % ?me :where (follows ?me ?a) [?n :ap/attributedTo ?a]]" db ap-rules me)
;;
;; Attributes are the ActivityStreams names under :ap/ (:ap/attributedTo,
;; :ap/inReplyTo, …).  Every object with an id is one entity, found again by
;; its IRI (:ap/id is unique); an IRI that is only named gets an entity with
;; just its :ap/id, so refs to it work before it arrives.  Times are numbers:
;; Unix milliseconds.
(require racket/list racket/string racket/match racket/date
         "../edn.rkt" "../store.rkt")

(provide ap-schema ap-rules ap->tx ap-public rfc3339->ms)

(define ap-public "https://www.w3.org/ns/activitystreams#Public")

(define ap-schema
  (string->edn #<<EDN
{:ap/id             {:db/valueType :db.type/string :db/unique :db.unique/identity}
 :ap/type           {:db/valueType :db.type/string :db/cardinality :db.cardinality/many}
 :ap/attributedTo   {:db/valueType :db.type/ref}
 :ap/actor          {:db/valueType :db.type/ref}
 :ap/object         {:db/valueType :db.type/ref}
 :ap/target         {:db/valueType :db.type/ref}
 :ap/inReplyTo      {:db/valueType :db.type/ref}
 :ap/to             {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}
 :ap/cc             {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}
 :ap/audience       {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}
 :ap/tag            {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}
 :ap/attachment     {:db/valueType :db.type/ref :db/cardinality :db.cardinality/many}
 :ap/followers      {:db/valueType :db.type/ref}
 :ap/following      {:db/valueType :db.type/ref}
 :ap/inbox          {:db/valueType :db.type/ref}
 :ap/outbox         {:db/valueType :db.type/ref}
 :ap/content        {:db/valueType :db.type/string :db/fulltext true :db.fulltext/autoDomain true}
 :ap/summary        {:db/valueType :db.type/string}
 :ap/name           {:db/valueType :db.type/string}
 :ap/preferredUsername {:db/valueType :db.type/string}
 :ap/href           {:db/valueType :db.type/string}
 :ap/url            {:db/valueType :db.type/string}
 :ap/mediaType      {:db/valueType :db.type/string}
 :ap/sensitive      {:db/valueType :db.type/boolean}
 :ap/published      {:db/valueType :db.type/long}
 :ap/updated        {:db/valueType :db.type/long}
 :ap/accepted       {:db/valueType :db.type/boolean}
 :ap/attributedTo+published {:db/valueType :db.type/tuple :db/tupleAttrs [:ap/attributedTo :ap/published]}
 :ap/inReplyTo+published    {:db/valueType :db.type/tuple :db/tupleAttrs [:ap/inReplyTo :ap/published]}}
EDN
               ))

(define ap-rules
  (string->edn #<<EDN
[;; addressed to everyone
 [(public ?o) [?o :ap/to ?p] [?p :ap/id "https://www.w3.org/ns/activitystreams#Public"]]
 [(public ?o) [?o :ap/cc ?p] [?p :ap/id "https://www.w3.org/ns/activitystreams#Public"]]

 ;; ?a follows ?b: a Follow that was accepted (an Undo takes it out)
 [(follows ?a ?b) [?f :ap/type "Follow"] [?f :ap/actor ?a] [?f :ap/object ?b] [?f :ap/accepted true]]
 [(follow-requested ?a ?b) [?f :ap/type "Follow"] [?f :ap/actor ?a] [?f :ap/object ?b]
                           (not [?f :ap/accepted true])]

 ;; ?viewer may see ?o: it is public, or ?viewer wrote it, or it is addressed
 ;; to ?viewer, or to the followers of its author and ?viewer is one of them
 [(visible [?o ?viewer]) (public ?o)]
 [(visible [?o ?viewer]) [?o :ap/attributedTo ?viewer]]
 [(visible [?o ?viewer]) [?o :ap/to ?viewer]]
 [(visible [?o ?viewer]) [?o :ap/cc ?viewer]]
 [(visible [?o ?viewer]) [?o :ap/attributedTo ?author] [?author :ap/followers ?c]
                         (or [?o :ap/to ?c] [?o :ap/cc ?c]) (follows ?viewer ?author)]

 ;; replies: direct, and anywhere below ?root
 [(reply-to ?r ?p) [?r :ap/inReplyTo ?p]]
 [(in-thread ?root ?x) [?x :ap/inReplyTo ?root]]
 [(in-thread ?root ?x) [?x :ap/inReplyTo ?m] (in-thread ?root ?m)]

 ;; who liked or boosted ?o
 [(liked ?o ?actor) [?l :ap/type "Like"] [?l :ap/object ?o] [?l :ap/actor ?actor]]
 [(boosted ?o ?actor) [?b :ap/type "Announce"] [?b :ap/object ?o] [?b :ap/actor ?actor]]

 ;; mentions of ?actor in ?o
 [(mentions ?o ?actor) [?o :ap/tag ?t] [?t :ap/type "Mention"] [?t :ap/href ?iri] [?actor :ap/id ?iri]]]
EDN
               ))

;; ---------------------------------------------------------------- JSON -> transaction

;; Properties whose values are other objects (by IRI or embedded).
(define ref-props
  (hasheq 'attributedTo 'one 'actor 'one 'object 'one 'target 'one 'inReplyTo 'one
          'followers 'one 'following 'one 'inbox 'one 'outbox 'one
          'to 'many 'cc 'many 'audience 'many 'tag 'many 'attachment 'many))
(define string-props '(content summary name preferredUsername href mediaType))
(define time-props '(published updated))

(define (K s) (string->keyword (string-append "ap/" (symbol->string s))))

(define (as-list v) (cond [(list? v) v] [(eq? v 'null) '()] [else (list v)]))
(define (public-iri s) (if (member s '("as:Public" "Public")) ap-public s))

;; "2026-12-01T09:30:00.123+09:00" -> Unix milliseconds
(define (rfc3339->ms s)
  (define m (regexp-match
             #px"^(\\d{4})-(\\d{2})-(\\d{2})[Tt ](\\d{2}):(\\d{2}):(\\d{2})(?:\\.(\\d+))?(Z|z|[+-]\\d{2}:?\\d{2})$" s))
  (unless m (error 'ap->tx "not an RFC 3339 time: ~s" s))
  (match-define (list _ y mo d h mi se frac zone) m)
  (define (n x) (string->number x))
  (define secs (find-seconds (n se) (n mi) (n h) (n d) (n mo) (n y) #f))
  (define ms (if frac (n (substring (string-append frac "00") 0 3)) 0))
  (define offset
    (if (member zone '("Z" "z")) 0
        (let* ([sign (if (char=? (string-ref zone 0) #\-) -1 1)]
               [digits (regexp-replace #rx":" (substring zone 1) "")])
          (* sign (+ (* 3600 (n (substring digits 0 2))) (* 60 (n (substring digits 2 4))))))))
  (+ (* 1000 (- secs offset)) ms))

;; One JSON object -> the entity map (and the maps of what it names, in `out`).
(define (object->entity obj out)
  (define id (hash-ref obj 'id #f))
  (define m
    (for/fold ([m (if (string? id) (hash (kw "db/id") id (kw "ap/id") id) (hash))])
              ([(k v) obj] #:unless (memq k '(id @context)))
      (cond
        [(eq? k 'type) (hash-set m (kw "ap/type") (as-list v))]
        [(hash-ref ref-props k #f)
         => (lambda (card)
              (define vals (for/list ([x (as-list v)]) (ref-value x out)))
              (cond [(null? vals) m]
                    [(eq? card 'one) (hash-set m (K k) (car vals))]
                    [else (hash-set m (K k) vals)]))]
        [(memq k time-props) (if (string? v) (hash-set m (K k) (rfc3339->ms v)) m)]
        [(memq k string-props) (if (string? v) (hash-set m (K k) v) m)]
        [(eq? k 'url) (cond [(string? v) (hash-set m (K k) v)]
                            [(and (hash? v) (string? (hash-ref v 'href #f))) (hash-set m (K k) (hash-ref v 'href))]
                            [else m])]
        [(eq? k 'sensitive) (if (boolean? v) (hash-set m (K k) v) m)]
        [else m])))
  m)

;; A value of a ref property: an IRI names an entity (made if it is new), an
;; object is an entity of its own.
(define (ref-value x out)
  (cond
    [(string? x)
     (define iri (public-iri x))
     (set-box! out (cons (hash (kw "db/id") iri (kw "ap/id") iri) (unbox out)))
     iri]
    [(hash? x) (object->entity x out)]
    [else (error 'ap->tx "a reference should be an IRI or an object: ~s" x)]))

(define (iri-of x) (cond [(string? x) x] [(hash? x) (hash-ref x 'id #f)] [else #f]))
(define (types-of x) (if (hash? x) (as-list (hash-ref x 'type '())) '()))

;; The transaction for one received object or activity, as parsed JSON
;; (`string->jsexpr`): a list for db-with.  `db` is the db it will go into,
;; asked for what Undo, Delete and Accept point at.
(define (ap->tx db json)
  (define type (types-of json))
  (define obj (hash-ref json 'object #f))
  (define (existing iri)
    (and iri (resolve-eid db (edn-vector (kw "ap/id") iri))))
  (define (retract-all iri)
    (define e (existing iri))
    (if e (list (list (kw "db/retractEntity") e)) '()))
  (cond
    [(member "Delete" type) (retract-all (iri-of obj))]
    [(member "Undo" type) (retract-all (iri-of obj))]
    [(and (member "Accept" type) (member "Follow" (types-of obj)))
     ;; the Follow may come embedded, or only as its IRI
     (define e (existing (iri-of obj)))
     (cond [e (list (list (kw "db/add") e (kw "ap/accepted") #t))]
           [else (ap->tx db (hash-set obj 'accepted #t))])]
    [(member "Accept" type)
     (define e (existing (iri-of obj)))
     (if e (list (list (kw "db/add") e (kw "ap/accepted") #t)) '())]
    [else
     (define out (box '()))
     (define m (object->entity json out))
     (define m* (if (eq? (hash-ref json 'accepted #f) #t) (hash-set m (kw "ap/accepted") #t) m))
     (append (reverse (unbox out)) (list m*))]))
