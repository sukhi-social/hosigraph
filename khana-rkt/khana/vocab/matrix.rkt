#lang racket/base
;; Matrix: a schema, rules for rooms (state, membership, reactions, threads),
;; and a way from client-server event JSON to a transaction.
;;
;;   (require khana/vocab/matrix)
;;   (define db (db-with (empty-db matrix-schema) (matrix->tx db0 event-json)))
;;   (q "[:find ?u :in $ % ?room :where (joined ?room ?u)]" db matrix-rules room)
;;
;; Every event is an entity, found again by its event id (:m/event-id).  A room
;; is an entity with :m/room-id, a user one with :m/user-id.  :m/room+ts is the
;; pair the khana keeps for each event, so "the newest 50 of this room" reads
;; one index backwards and stops.
;;
;; The current state is the newest state event of each (type, state key), by
;; origin_server_ts and then by entity id.  That is what a single server that
;; saw the events in order would show; it is not Matrix's state resolution
;; across servers, which needs the event graph.
(require racket/list racket/string
         "../edn.rkt" "../store.rkt")

(provide matrix-schema matrix-rules matrix->tx)

(define matrix-schema
  (string->edn #<<EDN
{:m/event-id    {:db/valueType :db.type/string :db/unique :db.unique/identity}
 :m/room-id     {:db/valueType :db.type/string :db/unique :db.unique/identity}
 :m/user-id     {:db/valueType :db.type/string :db/unique :db.unique/identity}
 :m/room        {:db/valueType :db.type/ref}
 :m/sender      {:db/valueType :db.type/ref}
 :m/type        {:db/valueType :db.type/string}
 :m/ts          {:db/valueType :db.type/long}
 :m/state-key   {:db/valueType :db.type/string}
 :m/room+ts     {:db/valueType :db.type/tuple :db/tupleAttrs [:m/room :m/ts]}
 :m/body        {:db/valueType :db.type/string :db/fulltext true :db.fulltext/autoDomain true}
 :m/msgtype     {:db/valueType :db.type/string}
 :m/membership  {:db/valueType :db.type/string}
 :m/displayname {:db/valueType :db.type/string}
 :m/name        {:db/valueType :db.type/string}
 :m/topic       {:db/valueType :db.type/string}
 :m/relates-to  {:db/valueType :db.type/ref}
 :m/rel-type    {:db/valueType :db.type/string}
 :m/key         {:db/valueType :db.type/string}
 :m/in-reply-to {:db/valueType :db.type/ref}
 :m/redacted    {:db/valueType :db.type/boolean}}
EDN
               ))

(define matrix-rules
  (string->edn #<<EDN
[;; ?ev is the current state event of (?type, ?key) in ?room
 [(state [?room] ?type ?key ?ev)
  [?ev :m/room ?room] [?ev :m/state-key ?key] [?ev :m/type ?type] [?ev :m/ts ?ts]
  (not-join [?room ?type ?key ?ts ?ev]
    [?ev2 :m/room ?room] [?ev2 :m/state-key ?key] [?ev2 :m/type ?type] [?ev2 :m/ts ?ts2]
    [(> [?ts2 ?ev2] [?ts ?ev])])]

 ;; membership now: "join", "invite", "leave", "ban", "knock"
 [(member [?room] ?user ?membership)
  (state ?room "m.room.member" ?uid ?ev) [?ev :m/membership ?membership] [?user :m/user-id ?uid]]
 [(joined [?room] ?user) (member ?room ?user "join")]

 [(room-name [?room] ?name) (state ?room "m.room.name" "" ?ev) [?ev :m/name ?name]]
 [(room-topic [?room] ?topic) (state ?room "m.room.topic" "" ?ev) [?ev :m/topic ?topic]]

 ;; the timeline: what is not state
 [(message [?room] ?ev) [?ev :m/room ?room] [?ev :m/type "m.room.message"]]

 ;; reactions (m.annotation), threads (m.thread), replies
 [(reaction ?target ?key ?sender)
  [?r :m/rel-type "m.annotation"] [?r :m/relates-to ?target] [?r :m/key ?key] [?r :m/sender ?sender]]
 [(in-thread ?root ?ev) [?ev :m/rel-type "m.thread"] [?ev :m/relates-to ?root]]
 [(reply-to ?ev ?parent) [?ev :m/in-reply-to ?parent]]]
EDN
               ))

;; ---------------------------------------------------------------- JSON -> transaction

(define (S k) (kw (string-append "m/" k)))
(define (str-or-null v) (and (string? v) v))

;; The transaction for one event, as parsed JSON (`string->jsexpr`).  `db` is
;; the db it will go into, asked for what a redaction points at.
(define (matrix->tx db ev)
  (define id (hash-ref ev 'event_id))
  (define room (hash-ref ev 'room_id))
  (define sender (hash-ref ev 'sender))
  (define type (hash-ref ev 'type))
  (define content (let ([c (hash-ref ev 'content (hash))]) (if (hash? c) c (hash))))
  (define rel (let ([r (hash-ref content 'm.relates_to #f)]) (and (hash? r) r)))
  (define (event-ref eid) (list (hash (kw "db/id") eid (S "event-id") eid)))
  (define base
    (for/fold ([m (hash (kw "db/id") id
                        (S "event-id") id
                        (S "room") room
                        (S "sender") sender
                        (S "type") type)])
              ([(k a) (in-hash (hasheq 'origin_server_ts "ts" 'state_key "state-key"))])
      (define v (hash-ref ev k #f))
      (if (or (string? v) (exact-integer? v)) (hash-set m (S a) v) m)))
  (define with-content
    (for/fold ([m base])
              ([(k a) (in-hash (hasheq 'body "body" 'msgtype "msgtype" 'membership "membership"
                                       'displayname "displayname" 'name "name" 'topic "topic"))])
      (define v (str-or-null (hash-ref content k #f)))
      (if v (hash-set m (S a) v) m)))
  (define-values (m extra)
    (cond
      [(not rel) (values with-content '())]
      [else
       (define target (str-or-null (hash-ref rel 'event_id #f)))
       (define reply (let ([r (hash-ref rel 'm.in_reply_to #f)])
                       (and (hash? r) (str-or-null (hash-ref r 'event_id #f)))))
       (define rel-type (str-or-null (hash-ref rel 'rel_type #f)))
       (define key (str-or-null (hash-ref rel 'key #f)))
       (values
        (let* ([m with-content]
               [m (if target (hash-set m (S "relates-to") target) m)]
               [m (if rel-type (hash-set m (S "rel-type") rel-type) m)]
               [m (if key (hash-set m (S "key") key) m)]
               [m (if reply (hash-set m (S "in-reply-to") reply) m)])
          m)
        (append (if target (event-ref target) '()) (if reply (event-ref reply) '())))]))
  (define named
    (list (hash (kw "db/id") room (S "room-id") room)
          (hash (kw "db/id") sender (S "user-id") sender)))
  ;; a redaction takes the content of what it redacts out of "now"
  (define redaction
    (cond
      [(and (equal? type "m.room.redaction") (str-or-null (or (hash-ref ev 'redacts #f) (hash-ref content 'redacts #f))))
       => (lambda (target)
            (define e (resolve-eid db (edn-vector (S "event-id") target)))
            (if e
                (append
                 (for*/list ([a (map S '("body" "msgtype" "displayname" "name" "topic" "key"))]
                             [v (db-values db e a)])
                   (list (kw "db/retract") e a v))
                 (list (list (kw "db/add") e (S "redacted") #t)))
                '()))]
      [else '()]))
  (append named extra (list m) redaction))
