# ecto_hosi

An [Ecto](https://hex.pm/packages/ecto) adapter for [hosigraph](https://github.com/sukhi-social/hosigraph),
a database where an append-only event log is the truth and "now" is a Datalevin (Datalog) copy folded from it.

You keep `Repo`, schemas, changesets and `preload`, and you get **facts instead of tables**,
**Datalog with recursive rules**, the **history** of any record, and **real erasure**.
日本語: [README.ja.md](README.ja.md)

> Not on Hex. Tested on Linux aarch64 only. This version is not released yet, and it does not read
> data that 0.2.0 wrote until you run `mix hosi.migrate_ids -r MyApp.Repo` once; it preserves existing integer ids.

## Install

```elixir
# mix.exs
{:ecto_hosi, github: "sukhi-social/hosigraph", sparse: "ecto_hosi"}
```

You also need:

* **libhosi**, hosigraph's compiled core. Prebuilt downloads exist only for releases that publish them;
  from a checkout, build it with GHC 9.10.3 + cabal (`cabal build hosigraph-abi:flib:hosi`) and compile
  your app with `HOSI_BUILD=source HOSI_LIB_DIR=<dir of libhosi.so> HOSI_INCLUDE_DIR=<hosigraph-abi/gen/include>`
  ([hosigraph-ex](../hosigraph-ex/README.md#getting-libhosi); the `HOSI_LIB_DIR` route was not tried here).
* **Datalevin** 1.2.10: JDK 21+ with the standalone jar, or the native `dtlv`.

## A taste

```elixir
defmodule MyApp.Repo do
  use Ecto.Repo, otp_app: :my_app, adapter: Ecto.Adapters.Hosi
end

config :my_app, MyApp.Repo,
  dir: "/var/lib/my_app/hosi",
  schemas: [MyApp.Note, MyApp.Pinned],
  khana: [jvm: "/opt/datalevin/datalevin-1.2.10-standalone.jar"]

# a schema is a view of facts
defmodule MyApp.Note do
  use Ecto.Schema
  use Ecto.Hosi.View

  hosi_where type: "note"          # a record is a note when `type` is :note
  hosi_owner :author_id            # its maker: erased with that account
  hosi_keyword :type, ["note"]
  hosi_record_type :type

  schema "note" do                 # Ecto needs a name; nothing is put in front of the fields
    field :type, :string, default: "note"
    field :author_id, :id
    field :content, :string        # the attribute `content`
  end
end

defmodule MyApp.Pinned do
  use Ecto.Schema
  use Ecto.Hosi.View

  hosi_where :pinned_at            # whatever has this fact
  hosi_owner :nobody

  schema "pinned" do
    field :pinned_at, :utc_datetime_usec
    field :content, :string        # the same attribute as the note's
  end
end

note = MyApp.Repo.insert!(%MyApp.Note{author_id: me, content: "hello"})
#=> facts: [id :type :note] [id :author_id me] [id :content "hello"] [id :hosi/owner me]

MyApp.Repo.update!(Ecto.Changeset.change(%MyApp.Pinned{id: note.id}, pinned_at: DateTime.utc_now()))
MyApp.Repo.get!(MyApp.Pinned, note.id).content   #=> "hello"
MyApp.Repo.explain(from n in MyApp.Note, where: n.content == "hello")
```

Run `mix hosi.doctor` to check that the pieces are there, and read the **[guide](docs/guide.md)**:
facts and views, from Ecto to Datalog, create / update / delete / erase, transactions, and the limits.

## What is there

* **Ecto:** `insert` `update` (+`optimistic_lock`) `delete` `insert_all` (+`on_conflict`) `update_all`
  `delete_all` `get` `get_by` `all` `one` `exists?` `aggregate` `preload`, joins, `group_by`,
  aggregates, `unique_constraint`, `foreign_key_constraint`, `Repo.transaction` and `Ecto.Multi`.
* **Views and rules:** shared vocabularies, many values, references to any record, keywords, UUIDs,
  unique / final / record-type / file rules, `on_delete`, tombstones.
* **Added to the Repo:** `explain` · `datalog` (rules, `load:`) · `highest` · `highest_in` · `facts` ·
  `history` · `write_batch` · `write_facts` · `erase` · `erase_account` · `clean`
* **Tasks:** `mix hosi.doctor`, `mix hosi.attributes`

## Ids in 0.3

Ecto still sees positive integer `:id` values, but they are **host public ids chosen by ecto_hosi**, not hosigraph's internal numeric ids. The adapter writes them to the reserved unique `ecto-hosi/id` attribute and converts references at the ABI edge. hosigraph's internal id never appears in Ecto, Datalog answers, history, or erase reports.

## Different from SQL

* A record shows up in a view because of its facts; an update through any view changes facts.
* `delete` says what it removes, and refuses to remove facts the view does not show.
* `not` means "there is no such fact".
* Transactions are not SQL transactions: one batch is atomic; the rest is undone on rollback.
* No subqueries, windows, `union`, `lock`, `with_cte`, `stream`, queries by name, or migrations.

## Config keys

`:dir`, `:schemas` (the views), `:khana` (`[jvm: jar]`, `[jvm: jar, java: path]`, `[dtlv: path]`, or
`[racket: bundle]`: khana-rkt inside the BEAM's own process, with no JVM and no other process; it needs a libhosi
built with khana-rkt in it and a bundle of khana-rkt/scripts/bundle-racket.sh, see hosigraph's guide, "In libhosi"),
`:open` (extra open options of hosigraph), `:timeout` (how long a write waits, default 15000),
`:precheck_unique` (default `true`), `:join` (a second Repo over the same database), `:hosi` (the module
that talks to hosigraph, default `Hosi`).

<!-- coderabbit-ai-generated:v1 -->

<!-- coderabbit-ai-generated-section:v1:c5667a1e44685df341fdbda4e8a4caf34fa78dd8a68df359dc7d8476e40c531c -->

### Recovering a world with legacy values

Back up the closed world and work on a copy with the original schema. Add `open: %{config: %{:"legacy-replay" => true}}` to the Repo options (merge it into any existing `open:` settings). When opening through `Hosi.start_link` directly, put the same key in `open.config`; the EDN ABI spelling is `:config {:legacy-replay true}`. Haskell uses `hcLegacyReplay = True`.

This allows older logged integers in double attributes, floats in long attributes, and strings in keyword attributes to replay. Run `verify` on the copy after recovery. The option preserves old coercions, including unreliable indexing of legacy keyword strings, and leaves history intact. Use it again when rebuilding that history, or export normalized facts to a new world. It does not relax type checks on new writes.

This is separate from the public ID migration. It does not convert old Ecto tables into views.

## Testing your app

<!-- /coderabbit-ai-generated:v1 -->

`config :my_app, MyApp.Repo, hosi: Ecto.Hosi.Fake` runs the Repo in memory with no libhosi or Datalevin.
It refuses what hosigraph refuses of the usual calls, but it is a stand-in: test important paths against
the real engine too.

## Development

```sh
HOSI_BUILD=none mix test      # on the stand-in

# on the real engine (HOSI_DTLV=<dtlv> instead of HOSI_JAR for the native khana)
HOSI_REAL=1 HOSI_BUILD=source HOSI_JAR=<datalevin.jar> mix test

# on khana-rkt, inside this process: a libhosi with khana-rkt in it (LIBDIR, bundled), the NIF built on it,
# then the tests with HOSI_BUILD=none so that priv/ stays as it is (see hosigraph's guide, "In libhosi")
mkdir -p ../hosigraph-ex/priv && cp -a <LIBDIR>/. ../hosigraph-ex/priv/
(cd ../hosigraph-ex && HOSI_BUILD=source HOSI_LIB_DIR="$PWD/priv" HOSI_INCLUDE_DIR="$PWD/../hosigraph-abi/gen/include" mix compile)
HOSI_REAL=1 HOSI_BUILD=none HOSI_RACKET=<bundle> mix test
```

After switching between the two, `mix deps.compile hosi --force`.
Run on the real engine with GHC 9.10.3, Datalevin 1.2.10 as a JVM, and Ecto 3.14.3. Not run: macOS,
the native `dtlv`, Ecto 3.12/3.13, large data.
