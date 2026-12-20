# hosigraph ⭐

[![test](https://github.com/sukhi-social/hosigraph/actions/workflows/test.yml/badge.svg)](https://github.com/sukhi-social/hosigraph/actions/workflows/test.yml)

A small embedded database that **keeps the past as events**, and keeps **"now" as a copy you can put down**.

*Embedded* means it is a library inside your program, not a server you run.
Use it when you want to ask what is true now, and also what happened before.

> [!NOTE]
> **0.3 is for one process on one machine, on a local disk.** It is made of [Haskell, sara and Rust](#haskell-sara-and-rust). The khana can also be
> [Datalevin](https://github.com/datalevin/datalevin), which is older and does more: [what the Rust khana does not do yet](khana-rs/README.md#what-it-does-not-do).
> What 0.1.0 wrote is still readable, but 0.3 is an API break: the default `Hosigraph` API exposes host primary ids and hides internal numeric ids. **S3 is not here yet** (it waits in 0.4).
> 0.3 keeps the event format. It moves the 0.2 numeric-id API to `Hosigraph.Internal.Raw`, adds migration helpers, typed public query conversion, and public-id erase/history/newest-first operations.
> Come and sit with it for a while; if anything puzzles you, an issue is welcome.

## The idea

1. Every change is an **event**: a `Create` or a `Delete` of one fact, such as *this person's name is Frege*. Events are only added, never edited. **The events are the truth.**
2. **"Now"** is a database called the **khana**, built by folding the events (applying them in order). Lose it, or stop trusting it? Throw it away; the events build it again.
3. So there are two ways to read:

| You ask about | You get it from | Call |
|---|---|---|
| **now** | the khana | `getEntity`, `query` |
| **the past** | the events of one ID | `history` |

```mermaid
flowchart LR
    W([write]) --> T[tail log]
    T == "fold, at every write" ==> K{{"khana: now"}}
    T -- "seal: freeze" --> C[(chunks)]
    C -. "fold, only to rebuild" .-> K
```

* **Every day** (thick arrow): a write goes into the tail log and is folded into the khana at once.
* **`seal`** (thin arrow): the tail log is frozen into chunks. The khana is not touched.
* **Rebuild** (dotted arrow): only when the khana is lost or doubted (`rebuildKhana`). It folds the chunks, then the tail log, into a fresh khana.

It promises one thing first: **write, seal, restart, and get the same answers.**
The tests stop the system in five places and check what comes back.

## Try it

You need GHC 9.10 or newer (tested with 9.10.3), cabal, Rust (cargo), and a C compiler with C23 (gcc 13 or newer, or clang).
You need no database program.

```sh
git clone https://github.com/sukhi-social/hosigraph && cd hosigraph
scripts/khana-rs.sh          # builds the Rust part and tells cabal where it is
cabal build hosigraph
cabal exec -- ghc -package hosigraph -package containers -outputdir /tmp/first-build -o /tmp/first example/first/First.hs
/tmp/first
```

It writes three facts about Frege and prints them as "now", then as the past:

```
fromList [(:person/age,[VInt 70]),(:person/name,[VStr "Frege"]),(:person/public-id,[VStr "u_frege"])]
[[VStr "Frege"]]
Event {evSeq = 1, evKind = KCreate, evId = IdStr "u_frege", evAttr = :person/public-id, evVal = VStr "u_frege"}
Event {evSeq = 2, evKind = KCreate, evId = IdStr "u_frege", evAttr = :person/name, evVal = VStr "Frege"}
Event {evSeq = 3, evKind = KCreate, evId = IdStr "u_frege", evAttr = :person/age, evVal = VInt 70}
```

The heart of [that program](example/first/First.hs):

```haskell
cfg = defaultConfig
  { hcKhanaBackend = khanaRust                                               -- where "now" lives
  , hcPrimaryKey   = Just (PrimaryKey "person/public-id" TString) }          -- the ids your program chooses

main = bracket (openHosiWith cfg "/tmp/hosi-first" schema) closeHosi $ \h -> do
  r <- write h [ Create (NewEntity 1) "person/public-id" (Lit (VStr "u_frege"))
               , Create (NewEntity 1) "person/name"      (Lit (VStr "Frege"))
               , Create (NewEntity 1) "person/age"       (Lit (VInt 70)) ]
  let frege = wrTemps r M.! 1
  getEntity h frege >>= print                                                -- now
  query h "[:find ?n :where [?e :person/name ?n]]" [] [RAttr "person/name"] >>= print
  _ <- seal h                                                                -- freeze the log into chunks
  history h frege >>= mapM_ print                                            -- the past
```

A write goes in whole, or not at all. `verify` rebuilds a khana from the events and checks that it equals yours.

**Next:** [Concepts](docs/guide/concepts.md) → [Getting started](docs/guide/getting-started.md) → [Writing and reading](docs/guide/writing.md). All documents: [docs/](docs/README.md).

## Haskell, sara and Rust

| Part | What it does | Where |
|---|---|---|
| **Haskell** | the library: the events, the chunks, every read and write of files | `src/` |
| **sara** | decides, as pure rules that read and write nothing. Today one rule of the library: what `carry` keeps of a closed month | `sara/` ([README](sara/README.md)) |
| **Rust** | keeps "now": a khana on redb, linked into your program | `khana-rs/` ([README](khana-rs/README.md)) |

This is new, and it is what a plain build gives (cabal flags `khana-rust` and `sara-rules`, both on).
It needs Rust (cargo) and a C compiler with C23: gcc 13 or newer, or clang. No sara compiler: the rules' C is committed.

The other ways are all still here: `-f -khana-rust` leaves the Rust khana out (no cargo needed; bring Datalevin),
`-f -sara-rules` uses the carry rule written in Haskell, and `-f khana-racket` takes [khana-rkt](legacy/khana-rkt/README.md)
in place of the Rust khana. The libhosi and hex packages that are released are built as before, without either.

`defaultConfig` itself still names Datalevin (a JVM and its jar), so set `hcKhanaBackend = khanaRust` to use the Rust khana.

## A timeline

"The newest 20 notes of the people I follow", a page after a page: what a feed asks for.

```haskell
-- open with a primary key, as above. The schema: ("note/by", attr TString), ("note/at", attr TLong), and the pair of the two, which the khana keeps for you:
--             ("note/by+at", tuple ["note/by", "note/at"])
let source = ByKeys "note/by+at" (map VStr followed)
page1 <- indexPage h source Nothing 20
-- Read pageEntries page1; pass pageNext page1 back only when it is Just.
```

It takes a short walk for each person and merges them, so what it costs follows the number of people.
On 200,000 made-up notes, the underlying `highestIn` scan took **3.9 ms** for 400 people with 400 notes each (the same question as a query, `:order-by … :limit 20`, took 240 ms). For a few people who wrote little, the query does as well.
[Where it stops, and the numbers](docs/guide/queries.md#highestin-the-newest-n-of-some-keys).

<details>
<summary><b>How does it ask the past without waking everything?</b></summary>

<br>

A question about one ID goes through gates, the cheapest first:

1. the **zone map** in the manifest (month, ID range): no file is touched;
2. the chunk's **Binary Fuse filter**: a few bytes per ID. "Certainly not" is always right; "maybe" is wrong about once in 65,536;
3. only for a "maybe", the chunk is opened and the slot is found.

A chunk that the filter turns away is **never opened**. A test checks this.

</details>

## Which pieces do I need?

The repository holds more than one package. Most people need only one row of this table.

| You write in | You use | And "now" lives in |
|---|---|---|
| Haskell | `hosigraph` (`src/`) | khana-rs (new), Datalevin (`dtlv`, or the JVM), or khana-rkt |
| Elixir, with Ecto | `ecto_hosi`, which uses `hosi` | through libhosi: Datalevin, or khana-rkt (experimental, Linux only) |
| Elixir, without Ecto | `hosi` (`hosigraph-ex/`) | through libhosi: Datalevin, or khana-rkt (experimental, Linux only) |
| C, Go, Python, or anything with a C FFI | `libhosi` (`hosigraph-abi/`) | Datalevin, or khana-rkt inside libhosi (experimental, Linux only) |
| anything that can talk over a pipe | the `hosigraph stdio` program (`hosigraph-abi/`) | Datalevin, or khana-rkt (experimental) |

## What is in this repository

**The library**

| Directory | What it is |
|---|---|
| `src/` | hosigraph itself (Haskell) |
| `test/` | its tests, and small saved worlds that must stay readable |
| `takka/` | the words hosigraph and Datalevin share: values, EDN, Datalog syntax ([README](takka/README.md)) |
| `khana-rs/` | the khana in Rust, part of a plain build ([README](khana-rs/README.md)) |
| `sara/` | rules written in sara, and the C and Haskell made from them ([README](sara/README.md)) |

**For other languages**

| Directory | What it is |
|---|---|
| `hosigraph-abi/` | the shared library `libhosi` and the `hosigraph stdio` program ([README](hosigraph-abi/README.md)) |
| `setu/` | the generator that writes that C interface from one description; meant to get its own repository ([README](setu/README.md)) |
| `hosigraph-ex/` | `hosi`, the Elixir package ([README](hosigraph-ex/README.md)) |
| `ecto_hosi/` | an Ecto adapter on `hosi` ([README](ecto_hosi/README.md)) |

**Around it**

| Directory | What it is |
|---|---|
| `docs/` | the documents ([map](docs/README.md)) |
| `example/`, `app/` | [example programs](example/README.md); `app/` is the demo `hosigraph-demo` |
| `scripts/` | build, benchmark and release scripts ([README](scripts/README.md)) |
| `spec/` | a model of the design in Lean, with proofs ([README](spec/README.md)) |
| `legacy/khana-rkt/` | the earlier in-process khana, in Racket; still built and tested ([README](legacy/khana-rkt/README.md)) |

If you need rules, `or`, lookup refs or `fulltext`, take Datalevin: it is the one tested the longest, and the only one with `fulltext`.

## Run the tests and the demo

```sh
scripts/khana-rs.sh
cabal build all
cabal test
HOSIGRAPH_DATALEVIN_JAR=/path/to/datalevin-1.2.10-standalone.jar cabal run hosigraph-demo   # the demo uses Datalevin
```

Tested with GHC 9.10.3 on macOS arm64, and on Linux x86_64 (the JVM khana, and the native `dtlv` 1.2.11).
Why the native khana is Datalevin's own GraalVM build, and not Datalevin compiled with jank: [the native khana](docs/design/native-khana.md).

> [!TIP]
> The tests of the Rust khana (`[rkt]`, named after the door it shares with khana-rkt) need nothing else. For [Datalevin](https://github.com/datalevin/datalevin), bring either the `dtlv` executable, or JDK 21 and the standalone jar.
> Without them the tests still run, and print which parts they skipped. How to point hosigraph at Datalevin: [Getting started](docs/guide/getting-started.md#run-the-tests-against-datalevin).

## Where it is

- [x] Phase 1: events, chunks, the khana, restart-safe
- [x] Phase 2, first half: the filter, and reading a chunk by ranges
- [x] A C interface, `libhosi`, written by [setu](docs/guide/other-languages.md) (seen working on macOS and Linux; not yet on Windows)
- [x] `hosigraph stdio`: the same operations over stdin and stdout, one line each, EDN or (`--json`) JSON ([guide](docs/guide/other-languages.md#hosigraph-stdio))
- [x] Phase 3, the local part: `erase` (ids, a span of ids or time, or what an account owns), `clean`, `freeze` (cold chunks), also through the C door
- [x] 0.2: an order and a cut (`:order-by`, `:limit`), pairs (`tuple`), words (`fulltext`), and the newest *n* (`highest`, `highestIn`), also through the C door and in Elixir
- [x] 0.3: host public primary ids by default; internal numeric ids move to `Hosigraph.Internal.Raw`
- [x] Experimental: [khana-rkt](legacy/khana-rkt/README.md), a khana inside the process (`KhanaRacket`; Linux, macOS and Windows), and inside libhosi and Elixir too (Linux only, so far). No `fulltext` on it yet
- [x] Haskell, sara and Rust: the khana in Rust and the first sara rule, on by default (new)
- [ ] S3 ([plan](TODO.md), for 0.4)

Speed is only roughly measured, and the guide lists [the limits](docs/guide/reference.md#limits).

## More

- [All documents](docs/README.md)
- [The design this grew from](docs/design/hosiDB-design-v0.2.0-draft.md) (it was called hosiDB then) and [design notes](docs/design/design-notes.md)
- [CHANGELOG](CHANGELOG.md) and [what is left to do](TODO.md)

*P.S.* `Hosi` + `Khana` sounds like *hoshi kana*: "is it a star?"

## License

[Blue Oak Model License 1.0.0](LICENSE): short, plain English. Do what you like, and pass the licence (or its link) on with it.
What hosigraph stands on is in [`docs/dependency-licenses.md`](docs/dependency-licenses.md). Datalevin is a separate program with its own licence; hosigraph only talks to it.
