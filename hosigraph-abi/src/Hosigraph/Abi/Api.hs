-- SPDX-License-Identifier: BlueOak-1.0.0
{-# LANGUAGE OverloadedStrings #-}
-- |
-- Module      : Hosigraph.Abi.Api
-- Description : What hosigraph offers through its C door: the operations and the shape of each.
--
-- This is the one place the shapes are written.  The C header, the Haskell exports and the
-- check of every request and every answer are made from it ("Setu.Gen", "Setu.Dispatch").
--
-- == How values go over the wire
--
-- Bodies are UTF-8 EDN (T-12).  A request is @{:op :write :args {...}}@, an answer is
-- @{:ok ...}@ or @{:error :kind :message "..."}@.
--
-- [value]   @42@, @1.5@, @"text"@, @true@, @:keyword@, @#uuid "01a21aec-c46b-7226-b63c-5ab791b7584a"@
--           (hosigraph's own 'Value': an integer is 64 bits, a float is finite); a vector of those, with
--           @nil@ for a missing part, is a tuple (what a @:tuple@ attribute holds: read, and asked for,
--           never written).  A query that compares with an attribute of type @:uuid@ must say that its
--           value is a UUID, in the text or in an input: a string is not read as one there.
--           A tuple with a reserved head uses @[:hosi/tuple [parts ...]]@. Ordinary tuples
--           retain their vector form.
-- [id]      the host-owned primary id of an entity: a string or a UUID, according to @:primary-key@.
--           Internal numeric entity ids are not part of this contract.
-- [ref]     an entity: its id, or @[:tmp 1]@ for one this batch makes; the answer of @write@ says
--           which id it got.
-- [refval]  a reference read back from the database: @[:hosi/ref id]@, or @[:hosi/unresolved]@ when
--           the target cannot be named (usually erased).  References are always tagged outside a
--           position whose type is already a reference.
-- [val]     what an event holds: a value, or @[:ref ref]@ (a reference to another entity).
-- [op]      @[:create ref :attr val]@ or @[:delete ref :attr val]@.
-- [entity]  @{:person/name ["Frege"] :person/age [70]}@: attribute to every value it has now.
-- [input]   what a query's @:in@ is given: @[:scalar v]@, @[:coll [v ...]]@, @[:rel [[v ...] ...]]@.
--           (Rules are not offered.)
-- [cell]    a value, or @[:pull tree]@ for a @(pull ?e [...])@: the tree is a value, a vector
--           (many), or a map from attribute to tree (an entity), in the order the query gave.
--
-- == Opening
--
-- @open@ is given UTF-8 EDN text (see 'openTy'):
--
-- > {:dir "/var/lib/hosi"
-- >  :schema {:person/name {:type :string} :person/age {:type :long}}
-- >  :config {:khana [:jvm "java" "/opt/datalevin-standalone.jar"] :sync true}}
--
-- @:khana@ is how the khana is run: @[:jvm java jar]@ (a resident JVM, the default), or @[:dtlv-repl exe]@
-- (one resident native @dtlv repl@).  They open the same
-- files.  @[:racket dir]@ runs khana-rkt inside this process, from a bundle made by
-- @legacy/khana-rkt/scripts/bundle-racket.sh@ (no other process at all); only a libhosi built with the cabal flag
-- @khana-racket@ has it (another says so when it is opened), and its khana is a file of its own.  Only the JVM has fulltext through this door (the native khanas have it with a tokenizer, 'Hosigraph.hcTokenizer', which
-- is not an option here).
--
-- @:primary-key@ in @:config@ is required.  It declares the host-owned primary id, say
-- @{:attr :hosi/id :type :string}@ (or @:uuid@).  The attribute is unique; a new entity is given its
-- host-chosen value in the batch that makes it, and that value cannot be changed or deleted.  Every
-- entity reference through this door is that public id; numeric entity ids stay inside hosigraph.
--
-- Without @:dir@ (@{}@) nothing is opened: the connection answers @:ping@ and @:abi@ and refuses
-- every other operation (@HOSI_ERR_APP@, kind @:bad-argument@).  A host can use it to check that
-- the library loads, and which contract it speaks, before it has a database to give.
module Hosigraph.Abi.Api
  ( api
  , openTy
  , tyValue, tyId, tyRef, tyVal, tyOp, tyCond, tyInput, tyResultColumn, tyCell, tyEntity, tyEvent, tyPlace
  , tyWriteReport, tyChunk, tySealReport, tyBackupReport, tyTrace, tyStats
  , tyErasure, tyEraseReport, tyCleanReport, tyFreezeReport, tyMigrationStatus
  ) where

import           Setu.Spec

api :: Api
api = Api
  { apiName      = "hosi"
  , apiVersion   = 2
  , apiAppErr    = "APP"
  , apiAppErrDoc = "hosigraph refused the request: a write it would not keep, a query it could not run, a file that is corrupt"
  , apiOps       =
      [ Op "write"
          "Write one batch, all of it or none. Gives the ids that the [:tmp n] names got. With :when, only if every condition still holds in now, checked and written under one lock, so that no other writer comes between: read, then write with :when what you read. If one does not hold nothing is written and the answer is the error kind :conflict, whose message is the conditions that failed, as EDN (read again, and try again)."
          (TMap [Field "ops" (TVec tyOp), Field "when" (TOpt (TVec tyCond))])
          tyWriteReport
      , Op "write-many"
          "Write several batches at once, each as if written alone; the answers come in the order given. A batch that is refused is an [:error kind message] in its place."
          (TMap [Field "batches" (TVec (TVec tyOp))])
          (TVec (TTag [Variant "ok" [tyWriteReport], Variant "error" [TKw, TStr]]))
      , Op "seal"
          "Freeze the tail into chunks. Nil if the tail was empty."
          TNil
          tySealReport
      , Op "backup"
          "Copy the events of this open world into dir/events, so that open on dir gives the world as it was at one moment (it makes the khana again from them). Reads and writes go on; writes wait for the last step only. dir/events must not be there yet; it appears when the copy is whole and synced. Erased bytes that clean has not yet taken out are in the copy too."
          (TMap [Field "dir" TStr])
          tyBackupReport
      , Op "get-entities"
          "What the khana (now) holds about each entity, all from the same instant, in the order asked. Missing or empty entities answer as empty entities."
          (TMap [Field "ids" (TVec tyId)])
          (TVec tyEntity)
      , Op "query-many"
          "Datalog queries against now, all from the same instant, in the order asked. Each query declares how each output column is converted (:raw, :entity, [:attr a], or :pull); references come back tagged."
          (TMap [Field "queries" (TVec tyQuery)])
          (TVec (TVec (TVec tyValue)))
      , Op "query-cells-many"
          "Like query-many, with (pull ?e [...]) allowed in :find. Each answer is rows of cells."
          (TMap [Field "queries" (TVec tyQuery)])
          (TVec (TVec (TVec tyCell)))
      , Op "highest"
          "The facts of one attribute from the high end of its order, as many as limit: the entities with the largest value, the largest first and, among equal values, the largest id first (for a timeline, the newest, when the attribute is a time). Each answer is the :val and the :id; give the last one as :after to get the next page. It reads about limit facts directly from the index. To apply a filter, ask for more and filter, or use a query over a window. The attribute has to be in the schema with a type (not any) and not be a tuple, and :after has that type. Ask for the entities with get-entities."
          (TMap [Field "attr" TKw, Field "limit" TInt, Field "after" (TOpt tyPlace)])
          (TVec tyPlace)
      , Op "highest-in"
          "Like highest, for the facts of some keys only (the newest of the notes of these authors). The attribute is a tuple of exactly two attributes of one entity, (key, order); the answer is the entities whose key is one of keys: at most limit, the largest order value first and, among equal values, the largest id first, whichever key they have. Each answer is the :key, the :val (the order value) and the :id; give :val and :id of the last one as :after to get the next page. It costs about a seek per key and one per fact in the answer, whatever the facts' spread among the keys (a walk with a filter reads every fact newer than the last that passes). The order part has to be a long, the key part has a type (not any), keys have the key part's type, and :after is a long."
          (TMap [Field "attr" TKw, Field "keys" (TVec tyValue), Field "limit" TInt, Field "after" (TOpt tyPlace)])
          (TVec tyKeyedPlace)
      , Op "index-page"
          "Read the highest facts of one typed attribute, or merge the highest facts of the selected keys of a (key, long) tuple. Entries are in descending order of value then entity id. Pass next as after with the same source to read another page; nil means this read exhausted the source."
          (TMap [Field "source" (TTag [Variant "attribute" [TKw], Variant "keys" [TKw, TVec tyValue]])
                , Field "limit" TInt, Field "after" (TOpt tyPlace)])
          (TMap [Field "entries" (TVec (TUnion [tyPlace, tyKeyedPlace]))
                , Field "next" (TOpt tyPlace)])
      , Op "history"
          "Every event about one entity, oldest first, from the chunks and the tail."
          (TMap [Field "id" tyId])
          (TVec tyEvent)
      , Op "history-trace"
          "Like history, with what the lookup did: which chunks were skipped, and what each one asked answered."
          (TMap [Field "id" tyId])
          (TMap [Field "events" (TVec tyEvent), Field "trace" tyTrace])
      , Op "verify"
          "Check everything checkable. An empty vector means all is well; otherwise each string is a problem."
          TNil
          (TVec TStr)
      , Op "stats"
          "Counts: generations, chunks, the tail, what the khana has folded."
          TNil
          tyStats
      , Op "rebuild-khana"
          "Throw the khana away and fold it again from the chunks and the tail."
          TNil
          TNil
      , Op "erase"
          "Make entities gone, from the events and from now, in one step however many erasures are given. It hides them at once; their bytes leave the disk when clean has run. Gives the ids that owned-by matched, whether or not they were erased before."
          (TMap [Field "erasures" (TVec tyErasure)])
          tyEraseReport
      , Op "migration-status"
          "Count live entities and how many still lack the configured primary id. For reading a pre-0.3 world before migration; zero missing means the public API is fully usable."
          TNil
          tyMigrationStatus
      , Op "migrate-primary-ids"
          "Migrate live entities that still lack the configured primary id. [:preserve-numeric] is the compatibility mode for pre-0.3 applications whose public application ids were hosigraph's numeric ids: each entity keeps its existing number as a decimal string. [:provided ids] assigns the given public ids in deterministic creation order; fewer ids than missing entities migrate one prefix and the call may be repeated, more are refused. No numeric id crosses this door. The answer is the status after migration."
          (TTag [Variant "preserve-numeric" [], Variant "provided" [TVec tyId]])
          tyMigrationStatus
      , Op "clean"
          "Let what erase took out go from the disk: write the chunks again without the erased events, then make the khana a new file. At most max-chunks chunks per call (all, if left out); records-left above 0 means call again. Call it when the host is quiet; writes go on meanwhile."
          (TOpt (TMap [Field "max-chunks" (TOpt TInt)]))
          tyCleanReport
      , Op "freeze"
          "Put a month that nobody has read or written for cold-after-ms (see open) into one cold chunk: a smaller footprint, and the same answers from history. Does nothing when open was not given cold-after-ms. At most max-units (kind, month) units per call (all, if left out)."
          (TOpt (TMap [Field "max-units" (TOpt TInt)]))
          tyFreezeReport
      ]
  }

-- ---------------------------------------------------------------------------
-- The words

-- | A hosigraph value.  A vector is a tuple, what a composite-tuple attribute holds: its parts, @nil@ for one the
-- entity does not have yet.  (It is read, and asked for by a query or a condition; it is never written, so 'tyVal'
-- has none.)
tyValue :: Ty
tyValue = TUnion (tyScalars ++ [tyRefTarget, tyEscapedTuple, TVec (TOpt TAny)])

-- | The values that are not tuples.
tyScalars :: [Ty]
tyScalars = [TInt, TDouble, TStr, TBool, TKw, TUuid]

-- | A host-owned primary id.  The primary key type of a world is either string or UUID, never both.
tyId :: Ty
tyId = TUnion [TStr, TUuid]

-- | A reference read back where an ordinary scalar is also possible.
tyEscapedTuple :: Ty
tyEscapedTuple = TTag [Variant "hosi/tuple" [TVec (TOpt TAny)]]

tyRefTarget :: Ty
tyRefTarget = TTag [Variant "hosi/ref" [tyId], Variant "hosi/unresolved" []]

-- | An existing entity, or one the batch makes.
tyRef :: Ty
tyRef = TUnion [TStr, TUuid, TTag [Variant "tmp" [TInt]]]

-- | What an event holds: a value, or the id of another entity.
tyVal :: Ty
tyVal = TUnion (tyScalars ++ [TTag [Variant "ref" [tyRef]]])

tyOp :: Ty
tyOp = TTag
  [ Variant "create" [tyRef, TKw, tyVal]
  , Variant "delete" [tyRef, TKw, tyVal]
  ]

-- | A fact about now that a write asks to still be true: this entity has this value for this attribute,
-- does not have it, or has no value at all for the attribute.  No @[:tmp n]@: a new entity has no state.
tyCond :: Ty
tyCond = TTag
  [ Variant "holds" [tyId, TKw, tyValue]
  , Variant "lacks" [tyId, TKw, tyValue]
  , Variant "unset" [tyId, TKw]
  ]

tyInput :: Ty
tyInput = TTag
  [ Variant "scalar" [tyValue]
  , Variant "coll"   [TVec tyValue]
  , Variant "rel"    [TVec (TVec tyValue)]
  , Variant "rules"  [TStr]
  ]

-- | A cell of a row: a value, or a pulled tree (the tree is not described further).  A tuple whose first part is the
-- keyword @:pull@ cannot be told from a pull by its look.
tyCell :: Ty
tyCell = TUnion (tyScalars ++ [tyRefTarget, tyEscapedTuple, TTag [Variant "pull" [TAny]], TVec (TOpt TAny)])

tyResultColumn :: Ty
tyResultColumn = TTag [Variant "raw" [], Variant "entity" [], Variant "attr" [TKw], Variant "pull" []]

tyQuery :: Ty
tyQuery = TMap [Field "q" TStr, Field "inputs" (TOpt (TVec tyInput)), Field "columns" (TVec tyResultColumn)]

tyEntity :: Ty
tyEntity = TDict (TVec tyValue)

-- | A place in the order of an attribute: the value, and the entity that has it.
tyPlace :: Ty
tyPlace = TMap [Field "val" tyValue, Field "id" tyId]

-- | A place in the order of a tuple of (key, order): the key it was found under, the order value, and the entity.
tyKeyedPlace :: Ty
tyKeyedPlace = TMap [Field "key" tyValue, Field "val" tyValue, Field "id" tyId]

tyEvent :: Ty
tyEvent = TMap
  [ Field "seq" TInt, Field "kind" (TEnum ["create", "delete"]), Field "id" tyId
  , Field "attr" TKw, Field "val" tyValue ]

tyWriteReport :: Ty
tyWriteReport = TMap
  [ Field "temps" (TVec (TVec (TUnion [TInt, TStr, TUuid])))   -- pairs [n id]
  , Field "first-seq" TInt, Field "last-seq" TInt, Field "sealed" TBool ]

tyChunk :: Ty
tyChunk = TMap
  [ Field "name" TStr, Field "tier" TStr, Field "kind" (TEnum ["create", "delete"])
  , Field "month" TStr, Field "events" TInt, Field "ids" TInt
  , Field "min-seq" TInt, Field "max-seq" TInt
  , Field "hash" TStr ]

tySealReport :: Ty
tySealReport = TOpt (TMap [Field "events" TInt, Field "generation" TInt, Field "chunks" (TVec tyChunk)])

tyBackupReport :: Ty
tyBackupReport = TMap [Field "generation" TInt, Field "last-seq" TInt, Field "chunks" TInt, Field "bytes" TInt]

tyTrace :: Ty
tyTrace = TMap
  [ Field "month" TStr, Field "chunks" TInt
  , Field "skipped-by-month" TInt, Field "skipped-by-range" TInt, Field "skipped-by-erase" TInt, Field "skipped-by-filter" TInt
  , Field "probed" (TVec (TMap
      [ Field "chunk" TStr
      , Field "says" (TEnum ["not-star", "look-alike", "star", "empty-sky"])
      , Field "found" (TOpt TInt) ]))
  , Field "tail-events" TInt ]

-- | What to erase.  Times are milliseconds since 1970-01-01T00:00Z, and a span is @[from, to)@ on the
-- time an entity was /created/ (an id is a creation time).
tyErasure :: Ty
tyErasure = TTag
  [ Variant "ids"              [TVec tyId]                        -- these entities
  , Variant "span"             [tyId, tyId]                       -- creation order, first to last inclusive
  , Variant "between"          [TInt, TInt]                       -- every entity created in the time span
  , Variant "owned-by"         [TVec TKw, TVec tyId]              -- attributes, owners: whatever has one of them with an owner as its value
  , Variant "owned-through" [TVec (TVec TKw), TVec tyId]
  , Variant "owned-by-between" [TVec TKw, TVec tyId, TInt, TInt]  -- ...and was created in the time span
  ]

tyEraseReport :: Ty
tyEraseReport = TMap
  [ Field "generation" TInt, Field "dropped" (TVec TStr), Field "recorded" (TVec TStr)
  , Field "retracted" TInt, Field "owned" (TVec tyId) ]

tyCleanReport :: Ty
tyCleanReport = TMap
  [ Field "rewritten" (TVec (TMap [Field "chunk" TStr, Field "into" (TOpt TStr)]))   -- into nil: nothing of it was left
  , Field "skipped" (TVec TStr), Field "records-left" TInt
  , Field "khana-cleaned" TBool, Field "khana-rebuilt" TBool ]

tyFreezeReport :: Ty
tyFreezeReport = TMap
  [ Field "frozen" (TVec (TMap [Field "kind" (TEnum ["create", "delete"]), Field "month" TStr, Field "into" (TOpt TStr)]))
  , Field "skipped" (TVec (TMap [Field "kind" (TEnum ["create", "delete"]), Field "month" TStr])) ]

tyMigrationStatus :: Ty
tyMigrationStatus = TMap [Field "entities" TInt, Field "missing" TInt]

tyStats :: Ty
tyStats = TMap
  [ Field "generation" TInt, Field "chunks" TInt, Field "sealed-seq" TInt, Field "next-seq" TInt
  , Field "tail-events" TInt, Field "tail-bytes" TInt, Field "folded-seq" TInt, Field "khana-datoms" TInt ]

-- | What @open@ is given (as EDN text).  Everything may be left out; without @:dir@ no database
-- is opened.
openTy :: Ty
openTy = TMap
  [ Field "dir" (TOpt TStr)
  , Field "schema" (TOpt (TDict attrSchema))
  , Field "config" (TOpt config)
  ]
  where
    attrSchema = TMap
      [ Field "type"   (TOpt (TEnum ["any", "string", "long", "double", "boolean", "keyword", "ref", "uuid"]))
      , Field "card"   (TOpt (TEnum ["one", "many"]))
      , Field "unique" (TOpt (TEnum ["identity", "value"]))
      , Field "tuple"  (TOpt (TVec TKw))
      , Field "fulltext" (TOpt TBool) ]
    config = TMap
      [ Field "seal-events"       (TOpt TInt)
      , Field "seal-age-ms"       (TOpt TInt)
      , Field "block-events"      (TOpt TInt)
      , Field "cold-block-events" (TOpt TInt)
      , Field "cold-after-ms"     (TOpt TInt)
      , Field "sync"              (TOpt TBool)
      , Field "legacy-replay"     (TOpt TBool)
      , Field "reader-cache-bytes" (TOpt TInt)
      , Field "primary-key"       (TOpt (TMap [Field "attr" TKw, Field "type" (TEnum ["string", "uuid"])]))
      , Field "khana" (TOpt (TTag [Variant "dtlv" [TStr], Variant "dtlv-repl" [TStr], Variant "jvm" [TStr, TStr], Variant "racket" [TStr]])) ]
