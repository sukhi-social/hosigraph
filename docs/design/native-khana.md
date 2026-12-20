# The native khana: GraalVM, and why not jank

hosigraph's khana is Datalevin. There are two ways to run it: in a JVM (`KhanaDatalevinJvm`), or as one native program, `dtlv`, kept up as a repl (`KhanaDtlvRepl`).
That native `dtlv` is **Datalevin compiled ahead of time by GraalVM `native-image`**, built and released by Datalevin itself.
So the "native compiler for Clojure" route is already the one hosigraph takes, and the one supported upstream.

This page writes down a second route that was tried on 2026-12-01 and does not work yet: compiling Datalevin with [jank](https://github.com/jank-lang/jank), the Clojure dialect on LLVM and C++.

## What was tried

* jank `0.1-alpha` (the Ubuntu 24.04 package from `ppa.jank-lang.org`, jank `main` of 2026-11-27), on Linux x86_64.
* Datalevin `1.2.11` (`main`, shallow clone). Its `src/` is about 151,000 lines of Clojure in 329 files, and about 51,000 lines of Java in 130 files.
* Each `.clj` file was copied as `.cljc` (jank loads `.jank` and `.cljc`), and `datalevin.util`, `datalevin.lmdb`, `datalevin.datom`, `datalevin.query` and `datalevin.core` were required one by one.

## What happened

1. Each one stops at its first `require` of a JVM library: `clojure.java.io`, `clojure.edn`, `taoensso.nippy`, `taoensso.timbre`, and so on. jank has no such modules.
2. With those replaced by empty namespaces, the next stop is `import`: jank refuses it (`` `import` is not supported in jank. For C/C++ dependencies, use `include` instead. ``). 258 of the 329 files have an `(:import …)`.
3. With the imports taken out, the next stop is a Java class: `Runtime/getRuntime` in `datalevin.util`, `defprotocol` in `datalevin.async`.
4. Asked alone, jank 0.1-alpha resolves **none** of these:

   | form | in Datalevin's `src/` | in jank 0.1-alpha |
   |---|---|---|
   | `defprotocol` | 123 | unresolved symbol |
   | `defrecord` | 89 | unresolved symbol |
   | `deftype` | 176 | unresolved symbol |
   | `reify` | 76 | unresolved symbol |
   | `definterface` | 14 | unresolved symbol |
   | `extend-type` / `extend-protocol` | 12 / 7 | unresolved symbol |
   | a Java call, `(.method …)` | about 6,700 | no JVM; C++ interop instead |
   | a type hint, `^SomeClass` | about 5,700 | |

   jank's book says the same: "No records (yet)", "No protocols (yet)", "No `import`".

## Why it is not a small port

Even with protocols and records in jank, Datalevin is a JVM program, not a Clojure program that happens to run on the JVM:

* **Storage.** LMDB is reached through JavaCPP (`dtlvnative`) and `java.nio.ByteBuffer`; the key and value encodings (`datalevin.bits`) are written against `ByteBuffer`.
* **Java source.** 51,000 lines: the C++ bindings, the search engine, Snowball stemmers, utility collections.
* **JVM libraries.** nippy, eclipse-collections, RoaringBitmap, JavaFastPFOR, zstd-jni, jraft (HA), Bouncy Castle, sci, transit, jsonista.
* **Threads.** `java.util.concurrent` executors and futures.

Compiling it with jank would mean rewriting those parts against C/C++ (LMDB's C API, CRoaring, zstd, and so on): a fork of Datalevin, not a build of it.

## What hosigraph does instead

* **The native khana is `dtlv`**, Datalevin's GraalVM build. It starts in about 25 to 30 ms, needs no JDK, and opens the same `khana-dtlv/` files as the JVM.
* **CI runs the whole suite on it** on Linux x86_64 (job `dtlv` in `.github/workflows/test.yml`, the release zip checked against a pinned sha256). The first run, by hand: 196 passed, 0 failed.
* **What GraalVM costs**: `dtlv` cannot run an analyzer of ours for `fulltext` (`Can only freeze an inter-fn`); a `Tokenizer` covers that (see the guide, "Words of your own").

## When to look at jank again

When jank has protocols, records and `deftype`. Even then, start with something small and pure-Clojure from the khana's side (the query parser, say), not with storage.
The C++ interop in jank is the interesting part for hosigraph: a khana in the same process, over LMDB's C API, would answer the open question in `TODO.md` ("how strongly to say 'embedded'"). That would be a new khana written for jank, not Datalevin compiled by it.

## A khana of hosigraph's own, in Racket

[khana-rkt/](../../legacy/khana-rkt/README.md) is a Datalog engine written for the khana's daily work. It was inspired by [Datalevin](https://github.com/datalevin/datalevin), a project we love: do take a look at it.
It is in Racket, which embeds in a C (so a Haskell) process through `libracketcs`; `legacy/khana-rkt/embed/` does that from C, 56 to 74 µs a query (two runs).
It speaks the Datomic-style query language hosigraph's hosts already write, gives new entities UUIDv7 ids, and carries vocabularies for ActivityPub and Matrix (schema, rules, JSON in).
It is tuned for the fixed shapes an SNS asks all day (a timeline, the next page, a lookup by IRI).
It is wired into hosigraph now, as an experimental khana inside the process (`KhanaRacket`; and inside libhosi with `:khana [:racket DIR]`): the guide's "khana-rkt inside the process" says how, and what it does not do yet (`fulltext`). The plan to make it the main khana is [khana-rkt-main.md](khana-rkt-main.md).
