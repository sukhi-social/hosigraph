# Getting started

Build hosigraph, run a first program, then choose what you need. New words are in [Concepts](concepts.md).

[All documents](../README.md)

## What you need

| For | You need |
|---|---|
| a plain build | GHC 9.10 or newer (tested with 9.10.3), cabal, Rust (cargo), and a C compiler with C23: gcc 13 or newer, or clang. No sara compiler: the rules' C is committed |
| a build without Rust | add `-f -khana-rust`; then "now" needs Datalevin |
| Datalevin (another place for "now") | JDK 21 or newer with the standalone jar, or the `dtlv` executable |

## Build

```sh
git clone https://github.com/sukhi-social/hosigraph && cd hosigraph
scripts/khana-rs.sh      # cargo builds khana-rs, and cabal.project.local says where it is
cabal build hosigraph
```

Run `scripts/khana-rs.sh` once before the first build, and again when `khana-rs/` changes.
(`cabal build all` builds everything, including the C library and the examples.)

## A first program

[`example/first/First.hs`](../../example/first/First.hs) writes three facts, then reads them as "now" and as the past.

```sh
cabal exec -- ghc -package hosigraph -package containers -outputdir /tmp/first-build -o /tmp/first example/first/First.hs
/tmp/first
```

```
fromList [(:person/age,[VInt 70]),(:person/name,[VStr "Frege"]),(:person/public-id,[VStr "u_frege"])]
[[VStr "Frege"]]
Event {evSeq = 1, evKind = KCreate, evId = IdStr "u_frege", evAttr = :person/public-id, evVal = VStr "u_frege"}
Event {evSeq = 2, evKind = KCreate, evId = IdStr "u_frege", evAttr = :person/name, evVal = VStr "Frege"}
Event {evSeq = 3, evKind = KCreate, evId = IdStr "u_frege", evAttr = :person/age, evVal = VInt 70}
```

It keeps its world in `/tmp/hosi-first`. Delete that directory to start over; a second run writes the same public id again, which is refused.

Two settings in it matter:

* **`hcPrimaryKey`** names the attribute that holds your own id for each entity. The `Hosigraph` module **requires** it; without it, opening stops with `BadArgument`.
* **`hcKhanaBackend = khanaRust`** keeps "now" inside your program. `defaultConfig` names Datalevin, which needs a JVM and a jar. See [where "now" lives](khana.md).

In your own code, `openHosi key dir schema` and `withHosi key dir schema` are shorter ways to open. Both use `defaultConfig`, so they want `datalevin-standalone.jar` in the place where you run, and `java`.

## Run the tests

```sh
cabal test                               # the tests that need no Datalevin
cabal run hosigraph-demo                 # a walk-through from November to December (needs Datalevin, below)
```

The demo needs the JVM: set `HOSIGRAPH_DATALEVIN_JAR` (and `HOSIGRAPH_JAVA` if `java` is not on your path).
It uses the numeric-id API (`Hosigraph.Internal.Raw`) to show what happens inside; your program does not need that.

Tested: GHC 9.10.3 with `cabal build all`, on macOS (arm64) and Linux (x86_64);
the GitHub Actions workflow ([`test.yml`](../../.github/workflows/test.yml)) runs the tests on ubuntu-24.04, with the JVM.

> **`scripts/build-ghc.sh`** builds with plain `ghc`, for machines where cabal cannot reach Hackage:
> `scripts/build-ghc.sh app` (or `test`). It writes to `build/`. Plain `ghc` must be able to see `aeson` (and `QuickCheck` for the tests).
> **It has not been run to the end.** On the Mac where it was tried, plain `ghc` could not see `aeson`. Use cabal.

## Run the tests against Datalevin

The tests of the Rust khana (`[rkt]`, named after the door it shares with khana-rkt) need nothing else. The Datalevin tests need a real Datalevin, so tell them where it is. If you do not, they print that they skipped those parts.

```sh
HOSIGRAPH_DTLV=/path/to/dtlv cabal test        # the native dtlv
HOSIGRAPH_DATALEVIN_JAR=/path/to/datalevin-1.2.10-standalone.jar HOSIGRAPH_JAVA=/path/to/java cabal test   # a resident JVM (JDK 21 or newer)
```

| You give | Tests that run |
|---|---|
| nothing | those of the events, chunks, filters, the deep path, the tail log and the EDN writer |
| `dtlv` | those, and the ones that use the khana through `dtlv`, through one resident `dtlv repl` (`KhanaDtlvRepl`, the tests start with `[dtlv-repl]`) |
| the JVM | those, and the ones that use the khana through the JVM (`[jvm]`) |
| `dtlv` and the JVM | all of them (including: write with the JVM and read with `dtlv`, and the reverse) |

The same scenarios run on `dtlv`, on the resident `dtlv repl` and on the JVM; the write queue and the regions run on the JVM and on the repl.
The tests choose the khana themselves. `HOSIGRAPH_TEST_ONLY='[dtlv-repl]'` runs one group (any text in a test's name will do).
`HOSIGRAPH_TEST_SHARD=2/3` runs a third of them (every third test, from the second): three machines with `1/3`, `2/3` and `3/3` run the whole suite between them, as CI does.

Next: [Writing and reading](writing.md).
