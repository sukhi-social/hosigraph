# hosigraph-abi

hosigraph for programs that are not written in Haskell. It builds two things:

| Thing | What it is | Build |
|---|---|---|
| `libhosi` | a shared library with a small C interface | `cabal build hosigraph-abi:flib:hosi` |
| `hosigraph stdio` | a program that takes one request per line on stdin and answers on stdout | `cabal build hosigraph-abi:exe:hosigraph` |

Run `scripts/khana-rs.sh` first (see [Getting started](../docs/guide/getting-started.md)).

## Try it

This asks the program which version of the interface it speaks. No database is needed.

```sh
printf '{:op :abi}\n' | $(cabal list-bin hosigraph-abi:exe:hosigraph) stdio
```

```
{:ok {:name "hosi", :version 2, :ops [:ping :abi :write :write-many :seal :backup :get-entities :query-many :query-cells-many :highest :highest-in :index-page :history :history-trace :verify :stats :rebuild-khana :erase :migration-status :migrate-primary-ids :clean :freeze]}}
```

How requests and answers look, the JSON form, and what has not been tried: [From other languages](../docs/guide/other-languages.md).

## What is inside

| Path | What it holds |
|---|---|
| `src/` | the description of the operations (`Hosigraph.Abi.Api`) and what each does |
| `gen/` | files written from that description (C header, `foreign export`s, a C layer). Do not edit them |
| `app/` | the `hosigraph` program, and the generator `hosigraph-abi-gen` |
| `test/` | Haskell tests, and checks from Python through `ctypes` |

After you change the description:

```sh
cabal run hosigraph-abi-gen -- --out   hosigraph-abi/gen    # write the files
cabal run hosigraph-abi-gen -- --check hosigraph-abi/gen    # fail if they are out of date
```

The generator is [setu](../setu/README.md).
