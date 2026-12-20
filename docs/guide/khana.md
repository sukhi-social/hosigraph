# Where "now" is kept

The **khana** is the database of what is true now. It is built from the events.
This page helps you choose **which program** keeps it, and explains each choice.

**Which one should I take?**

| You want | Take |
|---|---|
| to try it, or to install nothing else | `khanaRust` |
| rules, `or`, lookup refs or `fulltext` | Datalevin (`KhanaDatalevinJvm` or `KhanaDtlvRepl`). It has been tested the longest |
| the earlier in-process khana, in Racket | `KhanaRacket` (experimental) |

`defaultConfig` names the Datalevin JVM, so set `hcKhanaBackend` if you want another.
**Switching is safe:** the new khana is built from the events. Nothing has to be migrated.

[All documents](../README.md)

## Where "now" lives

Each choice is called a **khana backend**.

* **Outside your program:** Datalevin, reached in two ways (below).
* **Inside your program:** [khana-rs](#khana-rs-inside-the-process-khanarust), in Rust, which a plain build links; and [khana-rkt](#khana-rkt-inside-the-process-khanaracket-experimental).

(A third Datalevin way, `KhanaDtlv`, ran `dtlv exec` and started a process for each operation. It was removed. Numbers measured with it are kept in [Measurements](measurements.md), marked `dtlv exec` (removed). Use `KhanaDtlvRepl` with the same `dtlv` file; the files are the same.)

| | `KhanaDatalevinJvm java jar` (default) | `KhanaDtlvRepl path` |
|---|---|---|
| What it is | Datalevin in **one JVM that stays up** (one for each `Hosi`) | Datalevin in **one native `dtlv repl` that stays up** (one process for each `Hosi`) |
| One operation | about 0.6 to 0.9 ms (the first call: 1.3 to 1.6 s to start) | about 0.1 ms to read, 0.25 ms to write (the first call: about 30 ms to start) |
| What you need | JDK 21 or newer, and the jar (about 93 MB) | one `dtlv` file (tried with 1.2.11) |
| Write-ahead log | yes (relaxed) | yes (the same) |
| `(max ?x)` and `(min ?x)` | work | work with `dtlv` 1.2.11; **do not** with 1.2.10 (see [Limits](reference.md#limits)) |
| `fulltext` | yes | with a tokenizer |
| Files in | `khana-dtlv/` | `khana-dtlv/` |

The JVM and `dtlv` numbers are from 2026-11-16; the repl's are from 2026-11-22 (another program, `dtlv` 1.2.11). They were not taken side by side. See [Measurements](measurements.md).

```haskell
cfg = defaultConfig { hcKhanaBackend = KhanaDtlvRepl "/usr/local/bin/dtlv" }
cfg = defaultConfig { hcKhanaBackend = KhanaDatalevinJvm "java" "/path/to/datalevin-1.2.10-standalone.jar" }
```

**Good to know**

* If `dtlv`, `java`, or the jar is missing, `openHosi` stops with `BackendMissing` **before it touches anything**. The default expects `datalevin-standalone.jar` in the place where you run, so give the real path.
* To switch from one khana to another, the events are folded into the new one. The tests do this in both directions.
* The two Datalevin backends read the same files, so they must not be open at the same time. Through hosigraph they cannot be: a world is open once at a time (see "One opener at a time" under [Limits](reference.md#limits)). A program that opens `khana-dtlv/` on its own is not stopped by that, and hosigraph does not check the LMDB lock.

**If something fails**

* If the JVM or the repl dies or stops answering, that one call fails (a write fails with `KhanaFailed`). The next call starts a new one. Nothing is lost, because the khana can be built again from the events. This was tried with `kill -9`.
* A silent call has a generous **five-minute limit**, in the repl and the JVM alike. After it the process is ended and that one call fails. Large transactions and rebuilds can still take minutes; set up your own supervision if you expect longer operations.

**The write-ahead log**

Both open the khana with Datalevin's write-ahead log in the **relaxed profile** (small segments, small retention), and write with `transact-ack!`.

* A write waits for the log once, not for the log and LMDB's own sync as well. Measured: one write per transaction is about 3 times faster (batches, `writeMany`, are the same speed).
* If the process dies, the khana may lose its last few writes. The **folded seq** (the number of the last event the khana holds) is in the same transaction as the facts. So the next open sees that the khana is behind the tail log, and folds the rest in.
* `clean` also takes its compacted copy through the repl, and `txlog/` is made. An erased value stays in `txlog/` until `clean` and is in no file after it (the same test as the JVM's).
* With the repl, a write is 0.235 ms with the log and 0.37 ms without (about 1.6 times; the JVM's is about 3 times).
* **The repl killed with `kill -9` after 200 acknowledged writes kept all 200** (three times).
* **Not tried:** the power going off, or the operating system crashing, with the relaxed profile.

**How `KhanaDtlvRepl` talks**

* It starts `dtlv repl` at the first call and keeps it. It sends one form at a time (under a lock) and reads one line back. The form prints a string, so the answer is one line, however many newlines the value has. The connection stays open, so a call does not open and close the database.
* A value with a newline, the word `user> `, a lone parenthesis, a thousand characters or unicode comes back whole, and 20,000 facts go through in one write (tested).
* `closeHosi` closes the connection and ends the repl. A native `dtlv repl` with a database open may not leave when its input pipe closes, so hosigraph also starts a tiny POSIX watchdog: if the Haskell process disappears, the watchdog ends the repl; when the repl exits normally, the watchdog exits too.
* What the interpreter itself refuses (a form it cannot read) goes to standard error; hosigraph returns the first lines of it as the error.

**The JVM** is talked to one line at a time. `closeHosi` ends it, and so does the end of your process.

**Schema and queries**

* The hosigraph schema becomes the Datalevin schema (`:db/valueType`, `:db/cardinality`, `:db/unique`). `TAny` has no type.
* A typed attribute takes a value of exactly that type. In particular a bare string is not accepted for `TKeyword`, because Datalevin accepts it but indexes it incorrectly.
* Your EDN Datalog goes to Datalevin as it is, and `pull` works in `queryCells`.

### khana-rs inside the process: `khanaRust`

New. **khana-rs** (`khana-rs/`; Rust, on redb, a small key-value store) is linked into your program, so nothing else is started:

```haskell
cfg = defaultConfig { hcKhanaBackend = khanaRust }
```

1. Run `scripts/khana-rs.sh` before `cabal build`. It builds the library with cargo and tells cabal where it is.
2. `khanaIsRust` is `False` in a build with `-f -khana-rust` or `-f khana-racket`.
3. It does less than Datalevin: see [what it does not do](../../khana-rs/README.md#what-it-does-not-do).

`defaultConfig` itself still names Datalevin.

### khana-rkt inside the process: `KhanaRacket` (experimental)

**khana-rkt** (`legacy/khana-rkt/`) is a Datalog engine written in Racket, with its indexes in a redb file, linked into your program. It needs no other process. It is the earlier in-process khana; a plain build uses khana-rs.

```haskell
cfg = defaultConfig { hcKhanaBackend = KhanaRacket (racketPathsUnder "/path/to/hosigraph/legacy/khana-rkt") }
```

#### Build

It is behind the cabal flag `khana-racket`, **off by default**:

```sh
cabal build -f khana-racket --disable-shared
```

It links Racket CS (`libracketcs.a`, with its headers), and also `liblz4`, `zlib` and `ncurses`. A program built without the flag stops with `BackendMissing` at open, before it touches anything.

**Where the Racket comes from (Linux)**

* CI uses **Racket 9.3, built from its source**: racket-lang.org's Linux builds have no `libracketcs.a`.
* Ubuntu's `racket` package has both the library and headers, in `/usr/lib` and `/usr/include/racket`, and the flag looks there by default. It is 8.10 on Ubuntu 24.04. CI tested that until 0.3.0-rc.3 and no longer does.
* `--disable-shared` is needed because that `libracketcs.a` is not position-independent, so it cannot go into a shared library.
* **No prebuilt position-independent Racket was found for Linux.** Racket's own Linux builds and Ubuntu's package have a static `libracketcs.a` only: Racket CS turns `--enable-shared` off.
* A Racket built from its source with `-fPIC` can go into a shared library. `legacy/khana-rkt/scripts/build-pic-racket.sh PREFIX` builds Racket 9.3 CS from `racket-minimal-9.3-src-builtpkgs.tgz` (checked against its SHA-256) with `CFLAGS="-fPIC -O2" ./configure --enable-cs --prefix=PREFIX`, `make` and `make install`. With it, hosigraph builds with its shared library, and the `[rkt]` tests pass. The same Racket is what CI links into programs on Linux:

    ```sh
    cabal build -f khana-racket --extra-lib-dirs=PREFIX/lib --extra-include-dirs=PREFIX/include/racket ...
    ```

    Then give `racketPathsIn PREFIX khanaRktDir`, so that the boot files are that Racket's own (they must match the library). The tests take `HOSIGRAPH_RACKET_PREFIX=PREFIX`.

**macOS and Windows** link racket-lang.org's Racket CS dynamically (9.3, as CI uses), on the machine's own architecture (an x86_64 Racket under Rosetta cannot load an arm64 store).

1. `RACKET_HOME` is Racket's top directory, the one with `collects` in it.
2. `legacy/khana-rkt/scripts/racket-link-lib.sh RACKET_HOME OUT` puts in `OUT` a library the build links as `-lracketcs`:
    * on macOS, a copy of the library inside `lib/Racket.framework` that calls itself `@rpath/libracketcs.dylib`. (The framework has only `Versions/<version>/`, so `-framework Racket` does not find it, and its library calls itself by a relative path, which dyld does not search.)
    * on Windows, an import library for `lib/libracketcs_*.dll`, made from the `.def` Racket ships (GHC's linker does not link a DLL itself).
3. Build:

    ```sh
    cabal build -f khana-racket --disable-shared --extra-include-dirs=RACKET_HOME/include --extra-lib-dirs=OUT ...
    ```

4. At run time, macOS finds the library through an rpath: add `--ghc-options=-optl-Wl,-rpath,OUT`. Windows finds the DLL on `PATH` (add `RACKET_HOME/lib`) or beside the program.
5. Then give `racketPathsHome RACKET_HOME khanaRktDir`. It is in `IO`, because on macOS it looks for the boot files in the framework. The tests take `HOSIGRAPH_RACKET_HOME=RACKET_HOME`.

* A path with spaces in it (`/Applications/Racket v9.3`, `C:\Program Files\Racket`) works from Haskell. For `make -C legacy/khana-rkt/embed`, give a symlink or Windows' short name (`cygpath -m -s`).
* On Windows, an open khana's file is locked (redb locks it), so it cannot be read or moved until it is closed. A closed khana lets go of its file at once: the snapshots it still holds are closed with it.

**arm64.** CI runs khana-rkt and the `[rkt]` tests on Linux arm64 (Racket 9.3 built from its source, as on x64) and on macOS arm64. Not on Windows arm64: racket-lang.org's arm64 Racket (8.14 and later) does not start on GitHub's Windows arm64 runner, and GHC has no Windows arm64 build, so `KhanaRacket` cannot be built there in any case.

#### Before the first run

1. Build khana-rkt's store: `cargo build --release` in `legacy/khana-rkt/store`.
2. Compile its entry module: `raco make legacy/khana-rkt/khana/embed.rkt`.
3. Choose the paths:
    * `racketPathsUnder` uses the paths of Ubuntu's package for Racket's own files;
    * `racketPathsIn PREFIX` uses those of a Racket installed under a prefix;
    * give `RacketPaths` yourself for another install.

**Versions must match.**

* The entry module must be compiled by the same Racket version as the one linked in.
* `khana_host.c` must be compiled against the linked Racket's own `racketcs.h` (`racket_boot_arguments_t` is not the same in 8.10 and 9.3). Against another version's header, Racket does not boot: `malformed boot file`.
* The headers in `--extra-include-dirs` win over Ubuntu's in `/usr/include/racket`, which are used only when none are given.
* After moving to another Racket, build hosigraph again from clean (or in another `--builddir`): cabal does not see that Racket's headers changed.

#### How it runs

* Racket is booted once for the process, on a thread of its own (`legacy/khana-rkt/embed/khana_host.c`). It can only be called from that thread.
* A call from any Haskell thread is handed to that thread and waited for. Calls run one at a time, in the order they come. It is a `safe` foreign call, so other Haskell threads keep running.
* Waking a sleeping thread costs more than a light call (some 20 µs in a small VM). So between calls Racket's thread spins about 50 µs before it sleeps, and so does one waiting caller (only one, so that spinning callers do not take the cores the readers need).
* While Racket waits for the next call, the thread is deactivated, so Racket's other places can collect garbage.
* Every operation that the Datalevin khana does with Clojure is one EDN request to `legacy/khana-rkt/khana/hosi.rkt`, and the answers have the same shapes.

**Readers.** A Racket **place** is a separate Racket instance that runs beside the main one.

* Queries and scans (`query`, `queryMany`, `queryCells`, the pages and the datoms) are read by **reader places**, side by side and beside the writes. Racket's thread only hands each one over, and the Haskell thread waits for the answer. Each reader reads the newest commit at the moment it starts, so a read made after a write has returned sees that write.
* The readers are one pool for the process, shared by every world. `rpReaders` (4 in the helpers) is how many a world wants, and the pool grows to the largest number any world has asked for. A reader takes about 60 MB, and the pool starts at the first query, not at open. With `rpReaders = 0`, every read stays on Racket's thread.
* Point reads (an entity, a lookup, `highest`, a count) stay on Racket's thread. They take tens of microseconds there, less than the hand-over to a reader and back (about 150 µs).
* Racket CS collects garbage in every place at once. When the pool grows, what is alive then (mostly code and modules, which live as long as the process) is moved into Chez Scheme's static generation, so a major collection no longer goes over it. That made a major collection with four readers about 45 ms shorter, and so the longest wait of a read too.

#### Files, types, and what is missing

* **Files.** The khana is `khana-rkt/khana.redb` inside the world's directory (khana-rs uses the same place). It is not Datalevin's file, so switching to `KhanaRacket` makes the khana again from the events, as any other switch does.
* **Types.** Value types are checked as for Datalevin, before anything is sent (khana-rkt itself only checks refs and tuples). A unique value that another entity holds is refused with Datalevin's wording, so `WriteUniqueViolation` carries the attribute and the holder.
* **Not yet:**
    * `fulltext` attributes are refused (`SchemaRefused`): khana-rkt's search is not Datalevin's.
    * Rules can be given as text (`InRulesEdn`), not as parsed rules.
    * Writes and point reads are one at a time, on Racket's thread.

**Tested.** The tests that every backend runs (`[rkt]`, 67 of them: writes, reads, history, erase, clean, backfill, schema changes, UUIDs, the 0.1.0 files) pass:

```sh
cabal build -f khana-racket --disable-shared --enable-tests hosigraph:test:spec
HOSIGRAPH_KHANA_RKT=$PWD/legacy/khana-rkt $(cabal list-bin -f khana-racket --disable-shared hosigraph:test:spec)
```

#### Speed

`hosigraph-bench-rkt-reads` (built with the flag) reads one world of 2000 entities from 1, 4 and 8 Haskell threads, with 0 and 4 readers. With 8 threads, on a machine with 4 cores (Linux x86_64, `+RTS -N4`):

| read | 0 readers | 4 readers |
|---|---|---|
| a point read (an entity, then a query on a unique value) | 7300–7500/s | 8600–9000/s |
| a heavy query (a join over every entity, about 10 ms) | 110/s | 280–330/s (about 3×) |

* One query alone, from one thread, waits **longer** with readers: about 310 µs instead of 185 µs for the point read above, because of the hand-over. What readers add is room for several queries at once.
* Short reads do not scale with cores. Garbage collection is not why: it was about 2% of the time (measured from a C host). Most of the time goes to handing each request over and back (copying it between places, and waking the threads that wait).
* `make -C legacy/khana-rkt/embed host-bench` measures the C host alone: from 8 threads, about 34,000 calls/s that do nothing, 23,000 entity reads/s, and 16,000 queries/s through 4 readers. The comparison with Datalevin has not been made yet.

#### In libhosi: a database with no other process

**libhosi** is hosigraph as a shared library with a C interface (`hosigraph-abi`; see [other languages](other-languages.md)). It can carry khana-rkt inside it.
Opened with `:khana [:racket DIR]`, the world, its khana and Racket all live in the host's process: nothing is started, no JVM, no `dtlv`.

```clojure
{:dir "/var/lib/hosi"
 :schema {:p/name {:type :string}}
 :config {:primary-key {:attr :p/id :type :string} :khana [:racket "/opt/myapp/racket"]}}
```

It takes three steps to build, and gives two directories to ship:

1. **A Racket CS built with `-fPIC`**, since its `libracketcs.a` goes into a shared library. `legacy/khana-rkt/scripts/build-pic-racket.sh PREFIX` downloads Racket 9.3's source and builds it under `PREFIX` (some minutes; it wants a C compiler and the headers of liblz4, zlib and ncurses).
2. **The Racket bundle**: `legacy/khana-rkt/scripts/bundle-racket.sh PREFIX DIR`, after `cargo build --release` in `legacy/khana-rkt/store`. `DIR` holds that Racket's boot files and collects, and khana-rkt compiled by that same Racket, with its store (about 22 MB on Linux: of Racket's collects, only the compiled modules khana-rkt loads, and the boot files compressed). It has no absolute paths in it, so it can be moved anywhere. This `DIR` is what `:khana [:racket DIR]` names (and `racketPathsBundle DIR` from Haskell).
3. **libhosi with the flag**:

   ```sh
   cabal build -f khana-racket --extra-include-dirs=PREFIX/include/racket --extra-lib-dirs=PREFIX/lib hosigraph-abi:flib:hosi
   hosigraph-ex/scripts/bundle-libhosi.sh dist-newstyle/…/libhosi.so LIBDIR
   ```

   `LIBDIR` is libhosi with every library it needs. Racket is linked into it, so `LIBDIR` and `DIR` are all there is.

A libhosi built without the flag answers an open with `:racket` with `:backend-missing`, as it does when `DIR` has no khana-rkt in it.

**From Elixir**, a Repo of ecto_hosi takes `khana: [racket: DIR]`. hosigraph-ex's NIF (its C part) is built from source on that libhosi, with `LIBDIR` as its `priv/`. After that, `HOSI_BUILD=none` keeps `priv/` as it is (otherwise a build without a libhosi of its own can fetch a prebuilt one in its place, without khana-rkt). As CI does it:

```sh
mkdir -p hosigraph-ex/priv && cp -a LIBDIR/. hosigraph-ex/priv/
(cd hosigraph-ex && HOSI_BUILD=source HOSI_LIB_DIR="$PWD/priv" HOSI_INCLUDE_DIR="$PWD/../hosigraph-abi/gen/include" mix compile)
cd ecto_hosi && HOSI_BUILD=none HOSI_REAL=1 HOSI_RACKET=DIR mix test      # all 288 pass, in about 15 seconds
```

`hosigraph-abi/test/abi_racket.py LIBDIR/libhosi.so DIR` drives it from Python (ctypes). It writes, reads and queries from 8 threads at once, checks a conflict and a refused value, closes, opens again, rebuilds the khana, and checks that the process started no other process. CI (`rkt-abi`) runs it, and then ecto_hosi's tests, after moving both directories elsewhere. It has been run on Linux (x86_64) only.

Everything said above holds here too: one Racket per process, one pool of readers (4 with `:racket`), writes one at a time, no `fulltext`.

**Warnings**

* **The bundle is code.** `DIR` holds machine code (the boot files, the compiled modules, the store's `.so`) that runs inside the host with its rights, as libhosi does. Ship it with libhosi, and let only those who may change libhosi change it. `:khana` should never be taken from a user.
* **The first open chooses the Racket for the process.** Racket boots at the first open with `:racket`, before the world itself is opened, and stays even when that open fails or the world is closed. An open with another `DIR` is refused until the process ends. Two spellings of one place (`/opt/b`, `/opt/./b`, a symbolic link to it) are the same `DIR`.
