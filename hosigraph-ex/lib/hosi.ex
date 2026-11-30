defmodule Hosi do
  @moduledoc """
  hosigraph from Elixir, through libhosi (the C ABI that setu wrote).

  A connection is a process. It owns one `hosi_conn`, numbers the requests, and gives each
  answer back to whoever waited for it.

      {:ok, db} = Hosi.start_link(open: %{dir: "/var/lib/hosi", schema: %{"person/name": %{type: :string}}})
      {:ok, %{temps: _}} = Hosi.write(db, [[:create, [:tmp, 1], :"person/name", "Frege"]])
      Hosi.stop(db)

  With `open: %{}` nothing is opened: the connection answers `ping` and `abi` and refuses the rest.

  Answers are `{:ok, term}` or `{:error, {status, kind, message}}`. `status` is what the library
  said (`:app`, `:protocol`, `:io`, `:timeout`, `:cancelled`, `:closed`, `:internal`); `kind` and
  `message` are in the body when there is one (`nil` when not). A request that never reached the
  library is `{:error, {:submit, reason}}`.

  Maps come back with atom keys, because EDN keywords become atoms (see `Hosi.Edn`).
  """
  use GenServer

  alias Hosi.{Edn, Nif}

  @type conn :: GenServer.server()

  ## ---- starting and stopping

  @doc """
  Start a connection. `:open` is a map (written as EDN) or EDN text, and is what `hosi_open` is
  given. The rest of the options go to `GenServer`. Opening returns at once; if the database
  cannot be opened, the first requests are answered with that failure.
  """
  def start_link(opts \\ []) do
    {open, gen_opts} = Keyword.pop(opts, :open, %{})
    GenServer.start_link(__MODULE__, open, gen_opts)
  end

  @doc "Close it. Every request still waiting is answered `:closed`."
  def stop(conn, reason \\ :normal, timeout \\ :infinity), do: GenServer.stop(conn, reason, timeout)

  ## ---- asking

  @doc """
  One request: the operation (an atom, `:"write-many"` as the API spells it) and its arguments.
  The caller waits at most `timeout` ms (then the call exits, as `GenServer.call` does); the work
  itself is not stopped. The library's `hosi_cancel` is not offered yet: the ids are the
  connection's own, and nothing here needs it.
  """
  @spec request(conn, atom, term, timeout) :: {:ok, term} | {:error, term}
  def request(conn, op, args \\ nil, timeout \\ 5_000) do
    body = Edn.encode(if args == nil, do: %{op: op}, else: %{op: op, args: args})

    case GenServer.call(conn, {:request, body}, timeout) do
      {:error, _} = e -> e
      {status, bytes} -> answer(status, bytes)
    end
  end

  @doc false
  def answer(:ok, bytes) do
    case Edn.decode(bytes) do
      {:ok, %{ok: value}} -> {:ok, value}
      {:ok, other} -> {:error, {:internal, nil, "not an answer: " <> inspect(other)}}
      {:error, why} -> {:error, {:internal, nil, "unreadable answer: " <> why}}
    end
  end

  def answer(status, bytes) do
    case Edn.decode(bytes) do
      {:ok, %{error: kind, message: msg}} -> {:error, {status, kind, msg}}
      _ -> {:error, {status, nil, bytes}}
    end
  end

  ## ---- the operations (see Hosigraph.Abi.Api for what each takes and gives)

  def ping(conn, value \\ 1), do: request(conn, :ping, value)
  def abi(conn), do: request(conn, :abi)

  @doc """
  One batch, all of it or none. Ops are `[:create, ref, attr, val]` / `[:delete, ...]`, ref is the host primary id (a string, or `{:uuid, text}` for a UUID world)
  or `[:tmp, n]` for an entity the batch makes. Opening a real database requires a host primary key,
  for example `%{config: %{:"primary-key" => %{attr: :"user/id", type: :string}}}` (`:uuid` for a UUID).

  With `when:`, the batch goes in only if every condition still holds in now. The conditions are
  checked and the batch written under one lock, so no other writer can come between: read, then
  write with `when:` what you read.

      {:ok, [%{"post/likes": [n]}]} = Hosi.get_entities(db, [post])
      Hosi.write(db, [[:create, post, :"post/likes", n + 1]],
        when: [[:holds, post, :"post/likes", n]])

  A condition is `[:holds, id, attr, value]` (it has this value), `[:lacks, id, attr, value]` (it
  does not), or `[:unset, id, attr]` (it has no value at all). There is no `[:tmp, n]` here: a new
  entity has no state to ask about.

  When one does not hold nothing is written, and the answer is `{:error, {:app, :conflict, message}}`;
  the message is the conditions that failed, as EDN (`Hosi.Edn.decode/1` reads it). Read again, and try again.

  `timeout:` is how long the caller waits, in ms or `:infinity` (5000 if left out); `write_many/3`,
  `erase/3` and `clean/2` take it too. When it runs out the call exits, as `GenServer.call/3` does,
  and the write goes on without the caller: whether it will be saved is then not known.
  """
  def write(conn, ops, opts \\ []) do
    args = %{ops: ops}
    args = if conds = Keyword.get(opts, :when), do: Map.put(args, :when, conds), else: args
    request(conn, :write, args, wait(opts))
  end

  def write_many(conn, batches, opts \\ []),
    do: request(conn, :"write-many", %{batches: batches}, wait(opts))
  def seal(conn), do: request(conn, :seal)

  @doc """
  Copy the events of the open world into `dir/events`, so that `open` on `dir` gives it as it was at one
  moment (the khana is made again from them). Reads and writes go on; writes wait for the last step only.
  `dir/events` must not be there yet; it appears when the copy is whole. Answers `:generation`, `:"last-seq"`,
  `:chunks` and `:bytes`. `timeout` (ms, default 30 minutes) bounds the wait.
  """
  def backup(conn, dir, timeout \\ 1_800_000), do: request(conn, :backup, %{dir: dir}, timeout)
  def get_entities(conn, ids), do: request(conn, :"get-entities", %{ids: ids})

  @doc """
  The facts of one attribute from the high end of its order, `limit` of them: the entities with the largest
  value, the largest first and, among equal values, the largest id first (for a timeline, the newest, when the
  attribute is a time). Each one is `%{val: value, id: id}`; ask for the entities with `get_entities/2`.

      {:ok, page} = Hosi.highest(db, :"note/at", 20)
      {:ok, next} = Hosi.highest(db, :"note/at", 20, after: List.last(page))   # the next 20

  It reads about `limit` facts directly from the index,
  and it cannot be given a filter: ask for more and filter, or use a query over a window. The attribute has to
  be in the schema with a type (not `:any`) and not be a tuple, and `after:` has that type; otherwise the answer
  is `{:error, {:app, :"bad-argument", message}}`.
  """
  def highest(conn, attr, limit, opts \\ []) do
    args = %{attr: attr, limit: limit}
    args = if place = Keyword.get(opts, :after), do: Map.put(args, :after, place), else: args
    request(conn, :highest, args)
  end

  @doc """
  Like `highest/4`, for the facts of some keys only: the newest `limit` of the notes of these authors. `attr` is a
  tuple of exactly two attributes of one entity, `(key, order)` (`tuple ["note/by", "note/at"]` in the schema);
  `keys` are values of the key part. Each one is `%{key: key, val: order_value, id: id}`, the largest order value
  first and, among equal values, the largest id first, whichever key it has.

      {:ok, page} = Hosi.highest_in(db, :"note/by+at", followed, 20)
      {:ok, next} = Hosi.highest_in(db, :"note/by+at", followed, 20, after: List.last(page))

  It costs about a seek per key and one per fact in the answer, whatever the facts' spread among the keys (walking
  `highest/4` and dropping what is not wanted reads every fact newer than the last one that passes). The order
  part has to be a long, the key part has a type (not `:any`), `keys` have the key part's type, and `after:` is a
  long order value with an id; otherwise the answer is `{:error, {:app, :"bad-argument", message}}`.
  """
  def highest_in(conn, attr, keys, limit, opts \\ []) do
    args = %{attr: attr, keys: keys, limit: limit}
    args =
      if place = Keyword.get(opts, :after),
        do: Map.put(args, :after, Map.take(place, [:val, :id])),
        else: args

    request(conn, :"highest-in", args)
  end

  @doc """
  Read a page in descending order of value, then ID. Choose `{:attribute, attr}` for one
  attribute or `{:keys, tuple_attr, keys}` to merge the selected keys of a `(key, long)` tuple.
  The result has `:entries` and `:next`. Reuse `:next` as `after:` with the same source;
  `nil` means the index had no more matching facts on this read.

      source = {:keys, :"note/by+at", followed}
      {:ok, %{entries: notes, next: cursor}} = Hosi.index_page(db, source, 20)
  """
  def index_page(conn, source, limit, opts \\ [])

  def index_page(conn, {:attribute, attr}, limit, opts),
    do:
      request(conn, :"index-page", %{source: [:attribute, attr], limit: limit, after: opts[:after]})

  def index_page(conn, {:keys, attr, keys}, limit, opts),
    do:
      request(conn, :"index-page", %{source: [:keys, attr, keys], limit: limit, after: opts[:after]})

  @doc """
  Run one Datalog query against the current facts and return its rows.

  `opts[:columns]` is how each output column is read (`:raw`, `:entity`, `[:attr, attribute]`,
  or `:pull`); a column beyond the list is `:raw`. The default `[]` reads every column as `:raw`.
  """
  def query(conn, q, inputs \\ [], opts \\ []),
    do: one_query(query_many(conn, [%{q: q, inputs: inputs, columns: opts[:columns] || []}]))

  @doc """
  Run one Datalog query, allowing pull expressions in the result.

  `opts[:columns]` is how each output column is read; declare a pull column as `:pull` so reference
  conversion follows the pull pattern. A column beyond the list is `:raw`. The default `[]` reads
  every column as `:raw`.
  """
  def query_cells(conn, q, inputs \\ [], opts \\ []),
    do: one_query(query_cells_many(conn, [%{q: q, inputs: inputs, columns: opts[:columns] || []}]))

  @doc """
  Each query is `%{q: "[:find ...]", columns: columns}`, with `:inputs` optional. Inputs are
  `[:scalar, v]`, `[:coll, vs]`, `[:rel, rows]`, or `[:rules, text]`. `:columns` says how each output
  column is read: `:raw`, `:entity`, `[:attr, attribute]`, or `:pull`. Entity results and reference
  values come back tagged as `[:"hosi/ref", id]`; a reference that cannot be named is
  `[:"hosi/unresolved"]`. A literal reference inside Datalog text is `[:hosi/ref id]`.
  """
  def query_many(conn, queries), do: request(conn, :"query-many", %{queries: queries})
  def query_cells_many(conn, queries), do: request(conn, :"query-cells-many", %{queries: queries})

  defp one_query({:ok, [rows]}), do: {:ok, rows}
  defp one_query({:error, _} = error), do: error

  @doc "Count live entities and how many still lack the configured primary id (pre-0.3 migration)."
  def migration_status(conn), do: request(conn, :"migration-status")

  @doc """
  Migrate entities missing the configured primary id. With no second argument, or with
  `:preserve_numeric`, a pre-0.3 numeric application id is preserved as a decimal-string public id.
  With a list of public ids, those host-provided ids are assigned in deterministic creation order;
  fewer ids than missing entities migrate one prefix, so the call may be repeated.
  """
  def migrate_primary_ids(conn, mode_or_ids \\ :preserve_numeric)

  def migrate_primary_ids(conn, :preserve_numeric),
    do: request(conn, :"migrate-primary-ids", [:"preserve-numeric"])

  def migrate_primary_ids(conn, ids) when is_list(ids),
    do: request(conn, :"migrate-primary-ids", [:provided, ids])

  def history(conn, id), do: request(conn, :history, %{id: id})
  def history_trace(conn, id), do: request(conn, :"history-trace", %{id: id})
  def verify(conn), do: request(conn, :verify)
  def stats(conn), do: request(conn, :stats)
  def rebuild_khana(conn), do: request(conn, :"rebuild-khana")

  @doc """
  Make entities gone, from the events and from now, in one step however many erasures are given. It
  hides them at once; their bytes leave the disk when `clean/2` has run. Each erasure is one of

      [:ids, [id, ...]]                               # these entities
      [:span, first_id, last_id]                      # creation order, first to last, inclusive
      [:between, from_ms, to_ms]                      # every entity created in [from, to), ms since 1970
      [:"owned-by", [attr, ...], [owner, ...]]        # whatever has one of the attributes with an owner as its value
      [:"owned-by-between", [attr, ...], [owner, ...], from_ms, to_ms]

  The answer has `:generation`, `:dropped`, `:recorded`, `:retracted` and `:owned` (the ids the
  `:"owned-by"` parts matched, whether or not they were erased before).
  """
  def erase(conn, erasures, opts \\ []), do: request(conn, :erase, %{erasures: erasures}, wait(opts))

  @doc """
  Let what `erase/2` took out go from the disk: the chunks are written again without the erased
  events, then the khana becomes a new file. `max_chunks:` limits one call (all, if left out);
  `:"records-left"` above 0 in the answer means call again. Call it when the host is quiet; writes go on meanwhile.
  """
  def clean(conn, opts \\ []),
    do: request(conn, :clean, limit(opts, :max_chunks, :"max-chunks"), wait(opts))

  @doc """
  Put a month nobody has read or written for `cold-after-ms` (see `open`) into one cold chunk: a
  smaller footprint, the same answers from `history/2`. Does nothing when `open` was not given
  `cold-after-ms`. `max_units:` limits one call to that many (kind, month) units (all, if left out).
  """
  def freeze(conn, opts \\ []), do: request(conn, :freeze, limit(opts, :max_units, :"max-units"))

  defp wait(opts), do: Keyword.get(opts, :timeout, 5_000)

  defp limit(opts, key, wire) do
    case Keyword.get(opts, key) do
      nil -> nil
      n -> %{wire => n}
    end
  end

  ## ---- the process

  @impl true
  def init(open) do
    # trap exits so that `terminate/2` runs and the connection is closed properly
    Process.flag(:trap_exit, true)
    uri = if is_binary(open), do: open, else: Edn.encode(open)

    with :ok <- Nif.init(),
         {:ok, conn} <- Nif.open(uri) do
      {:ok, %{conn: conn, next: 1, waiting: %{}}}
    else
      {:error, reason} -> {:stop, {:hosi, reason}}
    end
  end

  @impl true
  def handle_call({:request, body}, from, %{conn: c, next: id} = st) do
    case Nif.submit(c, id, body, self()) do
      :ok ->
        {:noreply, %{st | next: id + 1, waiting: Map.put(st.waiting, id, from)}}

      {:error, reason} ->
        {:reply, {:error, {:submit, reason}}, %{st | next: id + 1}}
    end
  end

  @impl true
  def handle_info({:hosi_done, id, status, body}, st) do
    {from, waiting} = Map.pop(st.waiting, id)
    if from, do: GenServer.reply(from, {status, body})
    {:noreply, %{st | waiting: waiting}}
  end

  # the parent going away is handled by GenServer itself (terminate/2 runs); other links are not our business
  def handle_info({:EXIT, _from, _reason}, st), do: {:noreply, st}

  @impl true
  def terminate(_reason, st) do
    # close returns after every callback has returned, so each answer is already in the mailbox
    Nif.close(st.conn)
    drain(st.waiting)
  end

  defp drain(waiting) when map_size(waiting) == 0, do: :ok

  defp drain(waiting) do
    receive do
      {:hosi_done, id, status, body} ->
        case Map.pop(waiting, id) do
          {nil, w} -> drain(w)
          {from, w} -> GenServer.reply(from, {status, body}); drain(w)
        end
    after
      0 -> :ok
    end
  end
end
