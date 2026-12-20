#lang racket/base
;; ActivityPub and Matrix, as a server would use them: JSON in, everyday questions out.
(require rackunit racket/list racket/set racket/string json
         "../khana/main.rkt" "../khana/vocab/activitypub.rkt" "../khana/vocab/matrix.rkt")

(define (feed db0 ->tx jsons)
  (for/fold ([db db0]) ([j jsons]) (db-with db (->tx db j))))
(define (Q qs db . args) (apply q qs db args))

;; ================================================================ ActivityPub

(define L "https://khana.example/users/")   ; this server
(define R "https://remote.example/users/")
(define S "https://spam.example/users/")
(define (actor iri name)
  (hasheq 'id iri 'type "Person" 'preferredUsername name
          'followers (string-append iri "/followers")
          'inbox (string-append iri "/inbox")))
(define (follow id from to) (hasheq 'id id 'type "Follow" 'actor from 'object to))
(define (accept follow-id) (hasheq 'type "Accept" 'object follow-id))
(define (note id by at text #:to [to (list "https://www.w3.org/ns/activitystreams#Public")]
              #:cc [cc '()] #:reply [reply #f] #:tag [tag '()])
  (define n (hasheq 'id id 'type "Note" 'attributedTo by
                    'published (format "2026-12-01T09:~a:00Z" (if (< at 10) (format "0~a" at) at))
                    'content text 'to to 'cc cc 'tag tag))
  (hasheq 'id (string-append id "/activity") 'type "Create" 'actor by
          'object (if reply (hash-set n 'inReplyTo reply) n)))

(define alice (string-append L "alice"))
(define bob (string-append L "bob"))
(define carol (string-append R "carol"))
(define dave (string-append S "dave"))

(define ap-db
  (feed (empty-db ap-schema) ap->tx
        (list (actor alice "alice") (actor bob "bob") (actor carol "carol") (actor dave "dave")
              (follow "f1" alice bob) (accept "f1")
              (follow "f2" alice carol) (accept "f2")
              (follow "f3" alice dave) (accept "f3")
              (follow "f4" bob alice)                       ; not accepted yet
              (note (string-append bob "/n1") bob 1 "Good morning from bob")
              (note (string-append carol "/n2") carol 2 "Datalog on a small server")
              (note (string-append dave "/n3") dave 3 "Buy cheap things")
              (note (string-append carol "/n4") carol 4 "Only for my followers"
                    #:to (list (string-append carol "/followers")))
              (note (string-append alice "/n5") alice 5 "Yes, Datalog fits a timeline"
                    #:reply (string-append carol "/n2")
                    #:tag (list (hasheq 'type "Mention" 'href carol 'name "@carol@remote.example")))
              (note (string-append carol "/n6") carol 6 "And rules read well"
                    #:reply (string-append alice "/n5"))
              (note (string-append bob "/n7") bob 7 "Lunch")
              (hasheq 'id "l1" 'type "Like" 'actor bob 'object (string-append carol "/n2"))
              (hasheq 'id "l2" 'type "Like" 'actor alice 'object (string-append carol "/n2"))
              (hasheq 'id "l3" 'type "Like" 'actor alice 'object (string-append bob "/n7"))
              (hasheq 'id "a1" 'type "Announce" 'actor alice 'object (string-append carol "/n6")))))

(define (eid-of db attr v) (Q (format "[:find ?e . :where [?e ~a ~s]]" attr v) db))
(define me (eid-of ap-db ":ap/id" alice))
(define (content-of db es) (for/list ([e es]) (Q "[:find ?c . :in $ ?e :where [?e :ap/content ?c]]" db e)))

(test-case "ids are UUIDv7, made when the entities came in"
  (check-true (uuidv7? me))
  (check-true (< (abs (- (uuid-ms me) (current-milliseconds))) 60000)))

(test-case "an object by its IRI"
  (check-equal? (Q "[:find (pull ?n [:ap/content {:ap/attributedTo [:ap/preferredUsername]}]) .
                     :in $ ?iri :where [?n :ap/id ?iri]]" ap-db (string-append carol "/n2"))
                (hash (kw "ap/content") "Datalog on a small server"
                      (kw "ap/attributedTo") (hash (kw "ap/preferredUsername") "carol"))))

(define home
  (prepare "[:find ?n ?at :in $ % ?me
             :where (follows ?me ?a) [?n :ap/attributedTo ?a] [?n :ap/published ?at]
                    (visible ?n ?me)
             :order-by [?at :desc ?n :desc] :limit 3]"))

(test-case "the home timeline: followed people, what I may see, newest first"
  (define page (home ap-db ap-rules me))
  (check-equal? (content-of ap-db (map (lambda (r) (vector-ref r 0)) page))
                (list "Lunch" "And rules read well" "Only for my followers"))
  (check-true (for/or ([l (explain-plan "[:find ?n ?at :in $ % ?me
             :where (follows ?me ?a) [?n :ap/attributedTo ?a] [?n :ap/published ?at]
                    (visible ?n ?me)
             :order-by [?at :desc ?n :desc] :limit 3]" ap-db ap-rules me)])
                (string-contains? l "by the sorted index of :ap/published"))
              "it reads the published index from the newest and stops"))

(test-case "the next page: a cursor is a comparison, read as a range"
  (define cursor (vector-ref (last (home ap-db ap-rules me)) 1))
  (check-equal? (content-of ap-db (map (lambda (r) (vector-ref r 0))
                                       (Q "[:find ?n ?at :in $ % ?me ?before
                                            :where (follows ?me ?a) [?n :ap/attributedTo ?a] [?n :ap/published ?at]
                                                   [(< ?at ?before)] (visible ?n ?me)
                                            :order-by [?at :desc ?n :desc] :limit 3]"
                                          ap-db ap-rules me cursor)))
                (list "Buy cheap things" "Datalog on a small server" "Good morning from bob")))

(test-case "a followers-only note is not seen by who does not follow"
  (define bob-e (eid-of ap-db ":ap/id" bob))
  (check-equal? (Q "[:find ?c :in $ % ?v :where [?n :ap/content ?c] [?n :ap/attributedTo ?a]
                     [?a :ap/preferredUsername \"carol\"] (visible ?n ?v)]" ap-db ap-rules bob-e)
                (set (vector "Datalog on a small server") (vector "And rules read well"))))

(test-case "an actor's notes, newest first, from the [author published] tuple"
  (define carol-e (eid-of ap-db ":ap/id" carol))
  (define qs "[:find ?n ?at :in $ ?a :where [?n :ap/attributedTo ?a] [?n :ap/published ?at]
               :order-by [?at :desc] :limit 2]")
  (check-equal? (content-of ap-db (map (lambda (r) (vector-ref r 0)) (Q qs ap-db carol-e)))
                (list "And rules read well" "Only for my followers"))
  (check-true (for/or ([l (explain-plan qs ap-db carol-e)])
                (string-contains? l "by the sorted index of :ap/attributedTo+published"))))

(test-case "the local timeline: authors whose IRI starts with this server's"
  (define qs "[:find ?c :where [?a :ap/id ?iri] [(starts-with? ?iri \"https://khana.example/\")]
               [?n :ap/attributedTo ?a] [?n :ap/content ?c] (public ?n)]")
  (define rules ap-rules)
  (check-equal? (q (string-replace qs ":where" ":in $ % :where") ap-db rules)
                (set (vector "Good morning from bob") (vector "Lunch") (vector "Yes, Datalog fits a timeline")))
  (check-true (for/or ([l (explain-plan (string-replace qs ":where" ":in $ % :where") ap-db rules)])
                (string-contains? l "[?a :ap/id ?iri] [(starts-with? ?iri \"https://khana.example/\")]"))
              "the prefix is a range on :ap/id"))

(test-case "a domain block, by the host of the author"
  (check-equal? (Q "[:find ?c :in $ % ?me [?blocked ...]
                     :where (follows ?me ?a) [?n :ap/attributedTo ?a] [?n :ap/content ?c] (public ?n)
                            (not-join [?a ?blocked] [?a :ap/id ?iri] [(iri-host ?iri) ?blocked])]"
                   ap-db ap-rules me (list "spam.example"))
                (set (vector "Good morning from bob") (vector "Lunch") (vector "Datalog on a small server")
                     (vector "And rules read well"))))

(test-case "a thread, how many liked what, a mention"
  (define root (eid-of ap-db ":ap/id" (string-append carol "/n2")))
  (check-equal? (list->set (content-of ap-db (Q "[:find [?x ...] :in $ % ?root :where (in-thread ?root ?x)]"
                                                ap-db ap-rules root)))
                (set "Yes, Datalog fits a timeline" "And rules read well"))
  (check-equal? (Q "[:find ?c (count ?who) :in $ % :where (liked ?n ?who) [?n :ap/content ?c]]" ap-db ap-rules)
                (set (vector "Datalog on a small server" 2) (vector "Lunch" 1)))
  (check-equal? (Q "[:find ?c . :in $ % ?iri :where [?p :ap/id ?iri] (mentions ?n ?p) [?n :ap/content ?c]]"
                   ap-db ap-rules carol)
                "Yes, Datalog fits a timeline"))

(test-case "Undo and Delete change now"
  (define d2 (feed ap-db ap->tx (list (hasheq 'type "Undo" 'actor alice 'object "f3")
                                      (hasheq 'type "Delete" 'actor bob 'object (string-append bob "/n7")))))
  (check-equal? (Q "[:find [?n ...] :in $ % ?me :where (follows ?me ?a) [?a :ap/preferredUsername ?n]]" d2 ap-rules me)
                (Q "[:find [?n ...] :in $ % ?me :where (follows ?me ?a) [?a :ap/preferredUsername ?n] [(not= ?n \"dave\")]]"
                   ap-db ap-rules me))
  (check-false (member "Lunch" (map (lambda (r) (vector-ref r 0)) (set->list (Q "[:find ?c :where [_ :ap/content ?c]]" d2)))))
  (check-equal? (Q "[:find (count ?l) . :in $ % :where (liked ?n ?l)]" d2 ap-rules) 2 "the like of a deleted note goes with it"))

(test-case "a pending follow, and full-text search"
  (check-equal? (Q "[:find ?n . :in $ % :where (follow-requested ?a ?b) [?a :ap/preferredUsername ?n]]" ap-db ap-rules)
                "bob")
  (check-equal? (Q "[:find ?c :where [(fulltext $ :ap/content \"datalog\") [[?n]]] [?n :ap/content ?c]]" ap-db)
                (set (vector "Datalog on a small server") (vector "Yes, Datalog fits a timeline"))))

(test-case "made in the last minute: ids carry their time"
  (check-equal? (Q "[:find (count ?n) . :in $ ?since :where [?n :ap/type \"Note\"]
                     [(uuidv7-floor ?since) ?lo] [(>= ?n ?lo)]]"
                   ap-db (- (current-milliseconds) 60000))
                7))

;; ================================================================ Matrix

(define room "!garden:khana.example")
(define (ev id type sender ts content #:state-key [sk #f] #:room [r room] #:redacts [redacts #f])
  (define e (hasheq 'event_id id 'type type 'sender sender 'room_id r 'origin_server_ts ts 'content content))
  (let* ([e (if sk (hash-set e 'state_key sk) e)]
         [e (if redacts (hash-set e 'redacts redacts) e)])
    e))
(define (msg id sender ts body #:rel [rel #f])
  (ev id "m.room.message" sender ts (let ([c (hasheq 'msgtype "m.text" 'body body)])
                                      (if rel (hash-set c 'm.relates_to rel) c))))
(define (member-ev id user ts m) (ev id "m.room.member" user ts (hasheq 'membership m) #:state-key user))

(define mx-db
  (feed (empty-db matrix-schema) matrix->tx
        (list (ev "$c" "m.room.create" "@ann:khana.example" 1 (hasheq) #:state-key "")
              (member-ev "$m1" "@ann:khana.example" 2 "join")
              (ev "$n1" "m.room.name" "@ann:khana.example" 3 (hasheq 'name "Garden") #:state-key "")
              (member-ev "$m2" "@ben:remote.example" 4 "join")
              (member-ev "$m3" "@cid:khana.example" 5 "join")
              (msg "$1" "@ann:khana.example" 10 "the tomatoes are red")
              (msg "$2" "@ben:remote.example" 11 "send a photo")
              (msg "$3" "@cid:khana.example" 12 "in a thread" #:rel (hasheq 'rel_type "m.thread" 'event_id "$1"))
              (ev "$r1" "m.reaction" "@ben:remote.example" 13
                  (hasheq 'm.relates_to (hasheq 'rel_type "m.annotation" 'event_id "$1" 'key "🍅")))
              (ev "$r2" "m.reaction" "@cid:khana.example" 14
                  (hasheq 'm.relates_to (hasheq 'rel_type "m.annotation" 'event_id "$1" 'key "🍅")))
              (msg "$4" "@ann:khana.example" 15 "reply to ben"
                   #:rel (hasheq 'm.in_reply_to (hasheq 'event_id "$2")))
              (member-ev "$m4" "@ben:remote.example" 16 "leave")
              (ev "$n2" "m.room.name" "@ann:khana.example" 17 (hasheq 'name "Vegetable garden") #:state-key "")
              (msg "$5" "@cid:khana.example" 18 "oops, a secret")
              (ev "$x" "m.room.redaction" "@cid:khana.example" 19 (hasheq) #:redacts "$5")
              (msg "$o1" "@ann:khana.example" 20 "another room" #:rel #f))))
(define room-e (eid-of mx-db ":m/room-id" room))

(test-case "the newest messages of a room, from the [room ts] tuple"
  (define qs "[:find ?ev ?ts :in $ ?room :where [?ev :m/room ?room] [?ev :m/ts ?ts] [?ev :m/type \"m.room.message\"]
               :order-by [?ts :desc] :limit 3]")
  (check-equal? (for/list ([r (Q qs mx-db room-e)]) (vector-ref r 1)) (list 20 18 15))
  (check-true (for/or ([l (explain-plan qs mx-db room-e)])
                (string-contains? l "by the sorted index of :m/room+ts")))
  ;; and back from a token
  (check-equal? (for/list ([r (Q "[:find ?ts :in $ ?room ?from :where [?ev :m/room ?room] [?ev :m/ts ?ts]
                                   [(< ?ts ?from)] [?ev :m/type \"m.room.message\"] :order-by [?ts :desc] :limit 2]"
                                 mx-db room-e 15)])
                  (vector-ref r 0))
                (list 12 11)))

(test-case "state now: the name after a rename, who is still in"
  (check-equal? (Q "[:find ?n . :in $ % ?room :where (room-name ?room ?n)]" mx-db matrix-rules room-e)
                "Vegetable garden")
  (check-equal? (Q "[:find [?uid ...] :in $ % ?room :where (joined ?room ?u) [?u :m/user-id ?uid]]"
                   mx-db matrix-rules room-e)
                (Q "[:find [?uid ...] :in $ ?room :where [?u :m/user-id ?uid] [(in ?uid [\"@ann:khana.example\" \"@cid:khana.example\"])]]"
                   mx-db room-e))
  (check-equal? (Q "[:find ?m . :in $ % ?room :where [?u :m/user-id \"@ben:remote.example\"] (member ?room ?u ?m)]"
                   mx-db matrix-rules room-e)
                "leave"))

(test-case "reactions, threads, replies, users of a server"
  (define root (eid-of mx-db ":m/event-id" "$1"))
  (check-equal? (Q "[:find ?k (count ?s) :in $ % ?ev :where (reaction ?ev ?k ?s)]" mx-db matrix-rules root)
                (set (vector "🍅" 2)))
  (check-equal? (Q "[:find [?b ...] :in $ % ?root :where (in-thread ?root ?e) [?e :m/body ?b]]" mx-db matrix-rules root)
                (list "in a thread"))
  (check-equal? (Q "[:find ?b . :in $ % :where (reply-to ?e ?p) [?p :m/body \"send a photo\"] [?e :m/body ?b]]"
                   mx-db matrix-rules)
                "reply to ben")
  (check-equal? (Q "[:find [?uid ...] :where [_ :m/user-id ?uid] [(mxid-server ?uid) ?s] [(= ?s \"remote.example\")]]" mx-db)
                (list "@ben:remote.example")))

(test-case "a redaction takes the content out of now"
  (define e (eid-of mx-db ":m/event-id" "$5"))
  (check-equal? (Q "[:find ?b :in $ ?e :where [?e :m/body ?b]]" mx-db e) (set))
  (check-equal? (Q "[:find ?r . :in $ ?e :where [?e :m/redacted ?r]]" mx-db e) #t)
  (check-equal? (Q "[:find ?b :where [(fulltext $ :m/body \"secret\") [[?x]]] [?x :m/body ?b]]" mx-db) (set)))
