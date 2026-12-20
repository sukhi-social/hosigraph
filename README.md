# hosigraph ⭐

[![test](https://github.com/sukhi-social/hosigraph/actions/workflows/test.yml/badge.svg)](https://github.com/sukhi-social/hosigraph/actions/workflows/test.yml)

A small embedded database that **keeps the past as events**, and keeps **"now" as a copy you can put down**.

> [!NOTE]
> **0.3 is for one process on one machine, on a local disk.** It is made of [Haskell, sara and Rust](#haskell-sara-and-rust). The khana can also be
> [Datalevin](https://github.com/datalevin/datalevin), which is older and does more: [what the Rust khana does not do yet](khana-rs/README.md#what-it-does-not-do).
> What 0.1.0 wrote is still readable, but 0.3 is an API break: the default `Hosigraph` API exposes host primary ids and hides internal numeric ids. **S3 is not here yet** (it waits in 0.4).
> 0.3 keeps the event format. It moves the 0.2 numeric-id API to `Hosigraph.Internal.Raw`, adds migration helpers, typed public query conversion, and public-id erase/history/newest-first operations.
> Come and sit with it for a while; if anything puzzles you, an issue is welcome.

## The idea

1. Every change is an **event**: a `Create` or a `Delete` of one fact. Events are only added, never edited. **The events are the truth.**
2. **"Now"** is a Datalog database called the **khana**, built by folding the events. Lose it, or stop trusting it? Throw it away; the events build it again.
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

## Haskell, sara and Rust

| Part | What it does | Where |
|---|---|---|
| **Haskell** | the library: the events, the chunks, every read and write of files | `src/` |
| **sara** | decides, as pure rules that read and write nothing. Today one rule of the library: what `carry` keeps of a closed month | `sara/` ([README](sara/README.md)) |
| **Rust** | keeps "now": a khana on redb, linked into your program | `khana-rs/` ([README](khana-rs/README.md)) |

This is new, and it is what a plain build gives (cabal flags `khana-rust` and `sara-rules`, both on).
It needs Rust (cargo) and a C compiler with C23: gcc 13 or newer, or clang. No sara compiler: the rules' C is committed.

```sh
scripts/khana-rs.sh    # builds khana-rs, and tells cabal where it is (cabal.project.local)
cabal build all
cabal test
```

```haskell
cfg = defaultConfig { hcKhanaBackend = khanaRust }   -- khanaIsRust says whether this build has it
```

The other ways are all still here: `-f -khana-rust` leaves the Rust khana out (Datalevin only, no cargo needed),
`-f -sara-rules` uses the carry rule written in Haskell, and `-f khana-racket` takes [khana-rkt](legacy/khana-rkt/README.md)
in place of the Rust khana. The libhosi and hex packages that are released are built as before, without either.

## A taste

```haskell
main = bracket (openHosiWith cfg "/tmp/hosi" schema) closeHosi $ \h -> do
  r <- write h [ Create (NewEntity 1) "person/public-id" (Lit (VStr "u_frege"))
               , Create (NewEntity 1) "person/name" (Lit (VStr "Frege"))
               , Create (NewEntity 1) "person/age"  (Lit (VInt 70)) ]
  let frege = wrTemps r M.! 1                                     -- the host public id
  getEntity h frege >>= print                                     -- now
  query h "[:find ?n :where [?e :person/name ?n]]" [] [RAttr "person/name"] >>= print
  _ <- seal h                                                     -- freeze the tail log into chunks
  history h frege >>= mapM_ print                                 -- the past
```

A write goes in whole, or not at all. `verify` rebuilds a khana from the events and checks that it equals yours.

See [Choose a read path](docs/reads.md) for entity lookups, Datalog, ordered pages, and history.

## A timeline

"The newest 20 notes of the people I follow", a page after a page: what a feed asks for.

```haskell
-- the schema: ("note/by", attr TString), ("note/at", attr TLong), and the pair of the two, which the khana keeps for you:
--             ("note/by+at", tuple ["note/by", "note/at"])
let source = ByKeys "note/by+at" (map VStr followed)
page1 <- indexPage h source Nothing 20
-- Read pageEntries page1; pass pageNext page1 back only when it is Just.
```

It takes a short walk for each person and merges them, so what it costs follows the number of people.
On 200,000 made-up notes, the underlying `highestIn` scan took **3.9 ms** for 400 people with 400 notes each (the same question as a query, `:order-by … :limit 20`, took 240 ms). For a few people who wrote little, the query does as well.
[Where it stops, and the numbers](docs/guide.md#highestin-the-newest-n-of-some-keys).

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

The repository holds more than one package. Most people need only a few of them.

| You write in | You use | And "now" lives in |
|---|---|---|
| Haskell | `hosigraph` (`src/`) | khana-rs (new), Datalevin (`dtlv`, or the JVM), or khana-rkt |
| Elixir, with Ecto | `ecto_hosi`, which uses `hosi` | through libhosi: Datalevin, or khana-rkt (experimental, Linux only) |
| Elixir, without Ecto | `hosi` (`hosigraph-ex/`) | through libhosi: Datalevin, or khana-rkt (experimental, Linux only) |
| C, Go, Python, or anything with a C FFI | `libhosi` (`hosigraph-abi/`) | Datalevin, or khana-rkt inside libhosi (experimental, Linux only) |
| anything that can talk over a pipe | the `hosigraph stdio` program (`hosigraph-abi/`) | Datalevin, or khana-rkt (experimental) |

What each directory is:

* `src/`, `test/`, `app/`: hosigraph itself, its tests, and a small demo (`hosigraph-demo`).
* `khana-rs/`: the khana in Rust ([README](khana-rs/README.md)).
* `sara/`: rules written in sara, and the C and Haskell made from them ([README](sara/README.md)).
* `takka/`: the words hosigraph and Datalevin share ([README](takka/README.md)).
* `legacy/khana-rkt/`: the earlier khana inside the process, a Datalog engine in Racket ([README](legacy/khana-rkt/README.md)). Still built and tested.
* `setu/`: writes the C door from one description of an API; made to move to a repository of its own ([README](setu/README.md)).
* `hosigraph-abi/`: that door for hosigraph: the shared library `libhosi`, and the `hosigraph` program (`hosigraph stdio`).
* `hosigraph-ex/`: `hosi`, hosigraph from Elixir through libhosi ([README](hosigraph-ex/README.md)).
* `ecto_hosi/`: an Ecto adapter on `hosi` ([README](ecto_hosi/README.md)).
* `example/hosi-mikke/`: Japanese words for `fulltext`, from Sudachi (experimental).
* `docs/`, `scripts/`: the guide and the design notes; benchmarks and the release script.

If you need rules, `or`, lookup refs or `fulltext`, take Datalevin: it is the one tested the longest, and the only one with `fulltext`.

## Running it

```sh
scripts/khana-rs.sh
cabal build all
cabal test
cabal run hosigraph-demo   # the demo uses Datalevin
```

Tested with GHC 9.10.3 on macOS arm64, and on Linux x86_64 (the JVM khana, and the native `dtlv` 1.2.11).
Why the native khana is Datalevin's own GraalVM build, and not Datalevin compiled with jank: [the native khana](docs/native-khana.md).

> [!TIP]
> The tests of the Rust khana (`[rkt]`, named after the door it shares with khana-rkt) need nothing else. For [Datalevin](https://github.com/datalevin/datalevin), bring either the `dtlv` executable, or JDK 21 and the standalone jar.
> Without them the tests still run, and print which parts they skipped. How to point hosigraph at Datalevin: [the long guide](docs/guide.md).

## Where it is

- [x] Phase 1: events, chunks, the khana, restart-safe
- [x] Phase 2, first half: the filter, and reading a chunk by ranges
- [x] A C interface, `libhosi`, written by [setu](docs/guide.md#from-other-languages-setu-hosigraph-abi) (seen working on macOS and Linux; not yet on Windows)
- [x] `hosigraph stdio`: the same operations over stdin and stdout, one line each, EDN or (`--json`) JSON ([guide](docs/guide.md#hosigraph-stdio))
- [x] Phase 3, the local part: `erase` (ids, a span of ids or time, or what an account owns), `clean`, `freeze` (cold chunks), also through the C door
- [x] 0.2: an order and a cut (`:order-by`, `:limit`), pairs (`tuple`), words (`fulltext`), and the newest *n* (`highest`, `highestIn`), also through the C door and in Elixir
- [x] 0.3: host public primary ids by default; internal numeric ids move to `Hosigraph.Internal.Raw`
- [x] Experimental: [khana-rkt](legacy/khana-rkt/README.md), a khana inside the process (`KhanaRacket`; Linux, macOS and Windows), and inside libhosi and Elixir too (Linux only, so far). No `fulltext` on it yet
- [x] Haskell, sara and Rust: the khana in Rust and the first sara rule, on by default (new)
- [ ] S3 ([plan](TODO.md), for 0.4)

Speed is only roughly measured, and the guide lists the limits.

## More

- [The long guide](docs/guide.md): Datalevin setup, file layout, limits, and what the names mean
- [The design this grew from](docs/hosiDB-design-v0.2.0-draft.md) (it was called hosiDB then) and [design notes](docs/design-notes.md)
- [takka](takka/README.md): the small library of words hosigraph and Datalevin share
- [hosi-mikke](example/hosi-mikke/README.md): an example, Japanese words for `fulltext` from Sudachi (experimental)

*P.S.* `Hosi` + `Khana` sounds like *hoshi kana*: "is it a star?"

## License

[Blue Oak Model License 1.0.0](LICENSE): short, plain English. Do what you like, and pass the licence (or its link) on with it.
What hosigraph stands on is in [`docs/dependency-licenses.md`](docs/dependency-licenses.md). Datalevin is a separate program with its own licence; hosigraph only talks to it.
