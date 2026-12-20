# hosigraph, the long guide ⭐

A small embedded database that **keeps the past as events**, and keeps **"now" as a copy you can throw away**.
The short introduction is the [README](../README.md). All documents are listed in [docs/](README.md).

The guide was one long page. It is now one page for each subject.
The old headings are kept below, so that an old link still lands in the right place.

It follows the [design document v0.2.0-draft](design/hosiDB-design-v0.2.0-draft.md), which calls the project **hosiDB**: the events and the khana,
the Binary Fuse filter and the "deep path" that reads a chunk by ranges, and the local part of Erase, cleaning and freezing.
**S3 itself is not here.** The code is in Haskell.

**Start here:** [Concepts](guide/concepts.md), then [Getting started](guide/getting-started.md).

## The idea

→ [guide/concepts.md](guide/concepts.md)

## What the names mean

→ [guide/concepts.md](guide/concepts.md#what-the-names-mean)

## Get started

→ [guide/getting-started.md](guide/getting-started.md)

### Run the tests against Datalevin

→ [guide/getting-started.md](guide/getting-started.md#run-the-tests-against-datalevin)

## Use it

→ [guide/writing.md](guide/writing.md#use-it)

## Host ids and UUIDs

→ [guide/writing.md](guide/writing.md#host-ids-and-uuids)

### Host ids: the primary key

→ [guide/writing.md](guide/writing.md#host-ids-the-primary-key)

### UUIDs: `TUuid`

→ [guide/writing.md](guide/writing.md#uuids-tuuid)

## Writing only if

→ [guide/writing.md](guide/writing.md#writing-only-if)

## Faster with groups

→ [guide/writing.md](guide/writing.md#faster-with-groups)

## Order and cut, tuples, and words

→ [guide/queries.md](guide/queries.md#order-and-cut-tuples-and-words)

### `:order-by`, `:limit`, `:offset`

→ [guide/queries.md](guide/queries.md#order-by-limit-offset)

### `highest`: the newest *n*, without sorting all of them

→ [guide/queries.md](guide/queries.md#highest-the-newest-n-without-sorting-all-of-them)

### `highestIn`: the newest *n* of some keys

→ [guide/queries.md](guide/queries.md#highestin-the-newest-n-of-some-keys)

### Tuples: `tuple`

→ [guide/queries.md](guide/queries.md#tuples-tuple)

### Words: `fulltext`

→ [guide/queries.md](guide/queries.md#words-fulltext)

#### Words of your own: a `Tokenizer` (experimental)

→ [guide/queries.md](guide/queries.md#words-of-your-own-a-tokenizer-experimental)

## Where "now" lives

→ [guide/khana.md](guide/khana.md#where-now-lives)

### khana-rs inside the process: `khanaRust`

→ [guide/khana.md](guide/khana.md#khana-rs-inside-the-process-khanarust)

### khana-rkt inside the process: `KhanaRacket` (experimental)

→ [guide/khana.md](guide/khana.md#khana-rkt-inside-the-process-khanaracket-experimental)

#### In libhosi: a database with no other process

→ [guide/khana.md](guide/khana.md#in-libhosi-a-database-with-no-other-process)

## Measurements

→ [guide/measurements.md](guide/measurements.md#measurements)

## Erase, clean and freeze

→ [guide/maintenance.md](guide/maintenance.md#erase-clean-and-freeze)

### Erase: make entities gone

→ [guide/maintenance.md](guide/maintenance.md#erase-make-entities-gone)

### Clean: let it go from the disk

→ [guide/maintenance.md](guide/maintenance.md#clean-let-it-go-from-the-disk)

### What "gone" means

→ [guide/maintenance.md](guide/maintenance.md#what-gone-means)

### Freeze: a quiet month goes cold

→ [guide/maintenance.md](guide/maintenance.md#freeze-a-quiet-month-goes-cold)

### Carry: a closed month keeps only what makes now

→ [guide/maintenance.md](guide/maintenance.md#carry-a-closed-month-keeps-only-what-makes-now)

### From the C door

→ [guide/maintenance.md](guide/maintenance.md#from-the-c-door)

### Measured

→ [guide/maintenance.md](guide/maintenance.md#measured)

### Not here

→ [guide/maintenance.md](guide/maintenance.md#not-here)

## A backup of an open world

→ [guide/maintenance.md](guide/maintenance.md#a-backup-of-an-open-world)

## Reading the past into a khana, newest first

→ [guide/maintenance.md](guide/maintenance.md#reading-the-past-into-a-khana-newest-first)

### A live backfill: writes go on, and it can take the khana's place

→ [guide/maintenance.md](guide/maintenance.md#a-live-backfill-writes-go-on-and-it-can-take-the-khanas-place)

## From other languages (`setu/`, `hosigraph-abi/`)

→ [guide/other-languages.md](guide/other-languages.md#from-other-languages-setu-hosigraph-abi)

### `hosigraph stdio`

→ [guide/other-languages.md](guide/other-languages.md#hosigraph-stdio)

## Errors

→ [guide/reference.md](guide/reference.md#errors)

## Limits

→ [guide/reference.md](guide/reference.md#limits)

## Schema evolution and old facts

→ [guide/reference.md](guide/reference.md#schema-evolution-and-old-facts)

## What 0.3 promises

→ [guide/reference.md](guide/reference.md#what-03-promises)

### The files

→ [guide/reference.md](guide/reference.md#the-files)

### The names

→ [guide/reference.md](guide/reference.md#the-names)

### Not in 0.3

→ [guide/reference.md](guide/reference.md#not-in-03)

## How the files are laid out

→ [guide/internals.md](guide/internals.md#how-the-files-are-laid-out)

### When the system stops

→ [guide/internals.md](guide/internals.md#when-the-system-stops)

## The filter and the deep path

→ [guide/internals.md](guide/internals.md#the-filter-and-the-deep-path)

## What is inside a chunk

→ [guide/internals.md](guide/internals.md#what-is-inside-a-chunk)

## Notes on the current state

→ [guide/internals.md](guide/internals.md#notes-on-the-current-state)

## Open questions for the design document

→ [guide/internals.md](guide/internals.md#open-questions-for-the-design-document)
