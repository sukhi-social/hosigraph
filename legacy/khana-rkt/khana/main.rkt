#lang racket/base
;; khana: hosigraph's "now", as a Datalog engine in Racket.
(require "edn.rkt" "store.rkt" "parse.rkt" "engine.rkt" "pull.rkt" "id.rkt")
(provide q prepare explain-plan current-query-functions
         pull pull-many
         empty-db db-with transact db? db-datoms db-schema db-max-tx
         open-db close-db db-on-disk? db-seq db-sync! db-release! db-verify verify-db-file
         db-store-address db-view db-view-newest
         (struct-out datom) (struct-out tx-report)
         parse-query parse-rules fulltext-search
         nil nil? truthy? kw
         uuid uuid? uuid-n uuid-str (struct-out inst) (struct-out tagged)
         uuidv7 uuidv7? uuid-ms uuidv7-floor uuidv7-ceiling make-uuidv7-generator current-uuidv7
         db-id-kind
         read-edn read-edn-all string->edn string->edn-all edn->string write-edn
         value-compare sort-values edn-vector)
