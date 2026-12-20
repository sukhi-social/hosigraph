# From other languages, and over a pipe

For programs that are not written in Haskell. You have two choices:

| You want | Use |
|---|---|
| to call hosigraph as a library (C, Go, Python, Elixir, ...) | `libhosi`, a shared library with a C interface |
| to talk to it from a process, over stdin and stdout | the program `hosigraph stdio` |

Both take the same requests and give the same answers, written in **EDN** (the way Clojure writes data: `{:op :abi}`). `hosigraph stdio` can also speak JSON.
Headings on this page say "C door": that means the C interface.

[All documents](../README.md)

## From other languages (`setu/`, `hosigraph-abi/`)

hosigraph is a Haskell library. To use it elsewhere, the repository has two more packages. Neither changes `hosigraph` or `takka`, and `hosigraph`, `takka` and `setu` still have no C.

* **`setu/`** (working name; Pali for "bridge") writes the interfaces other languages use, from one description of an API (`Setu.Spec.Api`): the operations, the shape of each argument and answer (`Ty`), and the error kinds. It is a set of pure functions from the description to text, so the files it writes are committed, and `--check` tells you when they are out of date. It also holds what every interface shares: the table of waiting requests (`Setu.Ticket`) and the table of operations (`Setu.Dispatch`).
* **`hosigraph-abi/`** is its first user. `Hosigraph.Abi.Api` describes hosigraph. `gen/` holds what setu writes from it: `include/hosi.h`, the Haskell `foreign export`s, and a small C file that starts the Haskell runtime and guards the calls. The shared library is `libhosi`.

**The operations:** `write`, `write-many`, `get-entities`, `highest`, `highest-in`, `index-page`, `query-many`, `query-cells-many`, `history`, `history-trace`, `seal`, `backup`, `verify`, `stats`, `rebuild-khana`, `erase`, `migration-status`, `migrate-primary-ids`, `clean`, `freeze`.

`setu/` is made to be moved into a repository of its own (it has its own README, changelog, CI file and a `cabal.project.standalone`). [`docs/design/split-setu.md`](../design/split-setu.md) says how, what was tried, and what is still to be decided.

### The C functions

The C interface is thin and does not change when an operation is added:
`hosi_runtime_init`, `hosi_open`, `hosi_submit`, `hosi_cancel`, `hosi_close`, `hosi_runtime_shutdown`, `hosi_thread_done`, `hosi_abi_version`.

How a request works:

1. You hand in a request with a **number** you choose and a body.
2. It is answered **once**, through your callback, with a status (`HOSI_OK`, `HOSI_ERR_APP`, ...) and a body.
3. Both bodies are UTF-8 EDN: `{:op :write :args {...}}` going in; `{:ok ...}` coming back, or an error such as `{:error :write-rejected :message "..."}` or `{:error :unique-violation :message "..."}`.

* The reserved operations `:ping` and `:abi` work on every connection, without a database.
* `open` takes EDN too (`{:dir ".." :schema {..} :config {..}}`) and returns a handle at once. The database starts on a thread of its own, and a failure to start is the answer of every request.
* A callback never runs on the thread that called `submit`, `cancel` or `close`, and `close` returns after all callbacks have returned.

### `hosigraph stdio`

The same operations for a process that talks over a pipe.

```
hosigraph stdio [--json] [OPEN]
```

It reads requests on stdin and answers on stdout, **one EDN line each** (`{:op :write :args {...}}` in, `{:ok ...}` or `{:error :kind :message "..."}` out).
`OPEN` is what `open` takes (`'{:dir ".." :schema {..} :config {..}}'`), or `@FILE` to read it from a file. Without it, nothing is opened and only `:ping` and `:abi` answer.

Try it:

```bash
scripts/khana-rs.sh
cabal build hosigraph-abi:exe:hosigraph
printf '{:op :abi}\n' | $(cabal list-bin hosigraph-abi:exe:hosigraph) stdio
```

* Answers come one at a time, in the order of the requests (use `write-many` and `query-many` to ask for several at once).
* A blank line is skipped, and `\r\n` is a line end.
* A request that does not follow the rules is answered with an `{:error ...}` line, and the process goes on. End of input closes the database and exits 0.
* If it cannot open, the one line of stdout is that error, stderr says it in words, and the exit code is 1. stdout holds answers and nothing else.
* The database can take a while to open (a big one needs its khana read first); the first answer comes after that.

### JSON

`hosigraph stdio --json [--ids-as-strings] [OPEN]` speaks the same contract with JSON lines, for a client that has no EDN reader. It is only another way of writing the same requests and answers. The shape of each operation (`Hosigraph.Abi.Api`) decides how a line is read.

```
{"op":"write","args":{"ops":[["create",["tmp",1],"person/name","Frege"],["create",["tmp",1],"person/score",3]]}}
{"ok":{"temps":[[1,58047583928451072]],"first-seq":1,"last-seq":2,"sealed":false}}
{"error":"conflict","message":"..."}
```

**How JSON maps to EDN**

| EDN | JSON |
|---|---|
| a map | an object |
| a vector | an array |
| a tagged vector | an array that starts with its tag: `["create", ...]`, `["tmp", 1]`, `["ref", ...]` |
| a key, or a keyword the shape asks for | a bare string (`"person/name"`, `"create"`) |
| a keyword, where a value may be a string or a keyword | a string that starts with `:` (`":active"`) |
| a string that really starts with `:` | written with one more (`"::x"` is the string `":x"`) |

Answers are written the same way.

**Numbers: 1 and 1.0**

* If `open` named the attribute, its schema type decides: `:double` makes `3` a double; `:long` and `:ref` accept a string of digits.
* For an attribute the schema does not name, a number with a fraction or an exponent is a double, and a whole number is an integer.
* An answer always writes a double with a fraction (`3.0`).

**UUIDs** are `{"type":"uuid","value":"01a21aec-c46b-7226-b63c-5ab791b7584a"}`, in requests and answers. If `open` declared the attribute as `uuid`, a write or a condition may give a plain string. A query's inputs have no attribute to go by, so they say it in full.

**Saying the type yourself.** `{"type":"double","value":1}` is the double 1.0, whatever the schema says and whatever your language can write.

* The types are the names `open` uses: `double`, `long` (a number or a string of digits), `string` (so `":x"` needs no escape), `keyword` and `uuid`.
* It is read wherever a value or a number may stand, and not where an object is a map of its own, so a map with a `"type"` and a `"value"` key is still a map there.
* What you wrote is not changed by the schema: a `long` given to a `:double` attribute is a `long`, and hosigraph's own check says so.

**Big ids** (read this if you use JavaScript)

* JavaScript rounds a number past 2^53, and ids are past it (an id holds its creation time). So `--ids-as-strings` writes every integer past ±2^53 in an answer as a string of digits.
* A request may always give an integer as a string of digits where an integer is asked for (`{"ids":["58047583928451072"]}`), and for a `:long` or `:ref` attribute.
* The one thing it cannot tell: an integer past 2^53 in an attribute of type `:any` comes back as a string, like a string of digits that was written there. Give such an attribute a type.

The text of a query (`:q`) is still Datalog, a string.

### Building and checking the library

```bash
cabal run hosigraph-abi-gen -- --out   hosigraph-abi/gen    # write the generated files
cabal run hosigraph-abi-gen -- --check hosigraph-abi/gen    # fail if they are out of date
cabal build hosigraph-abi:flib:hosi                          # libhosi
python3 -I hosigraph-abi/test/abi_conformance.py <path to libhosi>   # the rules, through ctypes, with a fake database
cabal test setu:spec hosigraph-abi:spec
```

The ctypes conformance check does not call `erase`, `clean` or `freeze` (it uses a fake database). The Haskell tests do, through the dispatcher, over a real hosigraph.

**Seen working**

* The Haskell tests above, and the ctypes conformance, on macOS (arm64) and in CI on Linux (job `abi`; and `libhosi.yml`, on the bundles for x86_64-linux, aarch64-linux and aarch64-darwin).
* `hosigraph-abi:spec` runs the operations against a real database when `HOSIGRAPH_DTLV` (or `HOSIGRAPH_DATALEVIN_JAR` and `HOSIGRAPH_JAVA`) is set, as CI does with the JVM. Without one they are skipped, with a line saying so.
* A host that is not Python has run too: Elixir, in ecto_hosi's tests on a real libhosi (job `ecto`; with khana-rkt inside libhosi, job `rkt-abi`).

**Not yet, or good to know**

* **Windows.** `libhosi.yml` has a leg for it, allowed to fail; it has not passed yet.
* The runtime cannot be started again after `hosi_runtime_shutdown` (GHC's runtime refuses), and signal handlers are never installed (`--install-signal-handlers=no`), so Ctrl-C stays with the host.
* **Shipping.** The library names GHC's libraries by absolute path, so a copy for someone else's machine needs them gathered with it: `hosigraph-ex/scripts/bundle-libhosi.sh` does that, and `libhosi.yml` makes and tries such bundles.
