defmodule Ecto.Adapters.Hosi do
  @moduledoc """
  An Ecto adapter for [hosigraph](https://github.com/sukhi-social/hosigraph): an append-only event
  log with a Datalog database (Datalevin) folded from it.

  ## Setup

      defmodule MyApp.Repo do
        use Ecto.Repo, otp_app: :my_app, adapter: Ecto.Adapters.Hosi
      end

      config :my_app, MyApp.Repo,
        dir: "/var/lib/my_app/hosi",
        schemas: [MyApp.User, MyApp.Note],     # the views
        khana: [jvm: "/opt/datalevin/datalevin-1.2.10-standalone.jar"]

  ## Facts, not tables

  hosigraph keeps facts, `[record attribute value]`: a user's name is `[17 :name "Ada"]`. It has
  no tables, and neither does the adapter. A schema is a **view** of facts (`Ecto.Hosi.View`): it
  says which facts make a record show up, and which attributes its fields read and write. One
  record can show up in several views. Attributes that views share are declared once in a
  vocabulary (`Ecto.Hosi.Vocabulary`), and rules belong to attributes.

  The integer `:id` of a view is the record's adapter-generated public id. hosigraph's internal numeric id never crosses the ABI.
  With `ids: :uuidv7` it is a UUIDv7, seen as UUID text through `Ecto.Hosi.UUIDv7`, and an insert
  (or a row of `insert_all`) may give its own.

  ## What works as in Ecto

  `insert`, `update` (with `optimistic_lock`), `delete`, `insert_all`, `update_all`,
  `delete_all`, `get`, `get_by`, `all`, `one`, `exists?`, `aggregate`, `preload`, joins,
  `group_by`, and `unique_constraint` in changesets. What Ecto queries cannot say, Datalog can:
  `c:datalog/2`.

  ## What is different

    * **A record shows up in a view because of its facts.** An update through any view adds,
      changes or removes facts; a view of a record type changes only records of that type.
    * **`delete` says what it removes.** A record with a record type is deleted through a view of
      that type, and leaves the type's tombstone (`hosi_tombstone`) if there is one. A record with
      none is removed only if the view shows all its facts. Anything else is refused.
    * **`not` is "there is no such fact".** `where: not (u.age > 30)` also finds records that have
      no age at all; SQL would skip them because `NULL > 30` is unknown. `!=`, `<` and the rest need
      the fact to exist, as in SQL.
    * **No transactions.** hosigraph writes one batch atomically; Ecto's step-by-step
      transactions do not fit it. Use `c:write_batch/2` for all-or-nothing writes of several records.
    * `Repo.insert` of a changeset with associations writes parent and children one after
      the other (not atomically).
    * `from "name"` and `insert_all("name", ..)` are not offered: there is nothing a name would
      name. Use a view, or Datalog.
    * `stream` is not supported.
    * No migrations: the hosigraph schema is derived from your views when the Repo starts.
    * **Only the Repo's `:schemas`** are read and written.
    * **A write waits `timeout:`** (or the Repo's `:timeout`, 15 s). When that runs out the result is
      unknown: hosigraph goes on with the write.

  ## Functions added to your Repo

    * `datalog(query, opts \\\\ [])` – a Datalog query (`Ecto.Hosi.Query.datalog/1` or a request),
      with rules; `load: View` answers structs. Misspelt attributes and strings for keywords or
      UUIDs raise (`check: false` to skip that)
    * `explain(queryable, opts \\\\ [])` – the Datalog an Ecto query becomes, and what runs in Elixir
    * `facts(struct_or_id)` – the facts of one record
    * `history(struct_or_id)` – its past: by field for a struct, every event for an id
    * `highest(attribute, limit, opts \\\\ [])` – newest-first pages over one attribute
    * `highest_in(view, {key, order}, keys, limit, opts \\\\ [])` – the newest records of some keys,
      by a `hosi_tuple key, order` index
    * `write_batch(steps, opts \\\\ [])` – several inserts, updates and deletes, all or nothing
    * `write_facts(ops, opts \\\\ [])` – facts written directly, with the rules of the attributes
    * `erase(erasures, opts \\\\ [])` – really remove (right to be forgotten)
    * `erase_account(struct, opts \\\\ [])` – erase what an account owns, and leave its tombstone
    * `clean(opts \\\\ [])` – let what was erased leave the disk

  ## Pointing hosigraph at Datalevin

  hosigraph keeps "now" in Datalevin: a resident JVM with the standalone jar, or the native `dtlv`.

      khana: [jvm: "/opt/datalevin/datalevin-1.2.10-standalone.jar"]   # `java` from the PATH
      khana: [jvm: "/path/datalevin.jar", java: "/usr/lib/jvm/bin/java"]
      khana: [dtlv: "/opt/datalevin/dtlv"]

  The adapter also sets the VM's `SIGCHLD` back to its default when it starts (a setting of the
  whole VM): the BEAM starts with it ignored, and the Haskell runtime inside it then cannot wait for
  the `dtlv`/`java` process it started ("waitForProcess: does not exist (No child processes)").

  `mix hosi.doctor` checks that the pieces are there.

  ## Options

    * `:dir` – the hosigraph directory (also used by `mix ecto.create` / `ecto.drop`)
    * `:schemas` – the views kept here
    * `:khana` – where "now" is kept (above)
    * `:open` – more options for opening hosigraph (merged with the rest)
    * `:hosi` – the module that talks to hosigraph (default `Hosi`; `Ecto.Hosi.Fake` for tests)
    * `:timeout` – how long a write waits, in ms (default 15000)
    * `:shutdown` – how long the Repo's supervisor waits for hosigraph to close, in ms or
      `:infinity` (default 60000). Closing finishes the khana's files: after a large write that
      can take several seconds, and a close cut short makes the next open redo the work
    * `:precheck_unique` – default `true`: before writing a unique value, ask whether it is taken,
      so the changeset error is exact. Set `false` to rely on hosigraph's own `unique` alone (one
      query less per write; the error is then worked out from hosigraph's message)
  """

  @behaviour Ecto.Adapter
  @behaviour Ecto.Adapter.Schema
  @behaviour Ecto.Adapter.Queryable
  @behaviour Ecto.Adapter.Storage
  @behaviour Ecto.Adapter.Transaction

  alias Ecto.Hosi.{
    Backend,
    Bulk,
    Change,
    Conflict,
    Config,
    Delete,
    Derived,
    Model,
    PublicId,
    Reader,
    Store,
    Tx,
    Types
  }

  require Logger

  ## ------------------------------------------------------------ Ecto.Adapter

  @impl Ecto.Adapter
  defmacro __before_compile__(_env) do
    quote do
      use Ecto.Hosi.StaticMulti

      @doc "Count live entities still missing the 0.3 public primary id."
      def migration_status, do: Ecto.Hosi.RepoApi.migration_status(__MODULE__)

      @doc "Migrate a pre-0.3 ecto_hosi database, preserving integer ids as public ids."
      def migrate_primary_ids, do: Ecto.Hosi.RepoApi.migrate_primary_ids(__MODULE__)

      @doc """
      Run a Datalog query (see `Ecto.Hosi.Query.datalog/1`). Returns the rows, a set: in no
      particular order. `load: View`, for a query that finds one id, answers the view's structs;
      `load: [View, nil, ..]` puts structs in the columns that name a view. A row with a record
      its view does not show is left out. A misspelt attribute, or a string where a keyword or a
      UUID is kept, raises; `check: false` sends the query as it is.
      """
      def datalog(query, opts \\ []), do: Ecto.Hosi.RepoApi.datalog(__MODULE__, query, opts)

      @doc "The Datalog an Ecto query becomes, what runs in Elixir, and what it costs."
      def explain(queryable, opts \\ []),
        do: Ecto.Hosi.Explain.explain(__MODULE__, queryable, opts)

      @doc """
      The facts of one record (a struct, or its id), as hosigraph keeps them now. A reference is
      an id as the app sees it (UUID text with `ids: :uuidv7`); with `ids: :uuidv7` the id may be
      given as UUID text.
      """
      def facts(struct_or_id), do: Ecto.Hosi.RepoApi.facts(__MODULE__, struct_or_id)

      @doc """
      The past of one record, oldest first. For a struct, the changes of each field:
      `%{field => [%{seq: .., kind: :create | :delete, value: ..}]}` (an attribute that is not a
      field of the view is under its own name). For an id, every event. A reference is an id as
      the app sees it, and with `ids: :uuidv7` the id may be given as UUID text.
      """
      def history(struct_or_id), do: Ecto.Hosi.RepoApi.history(__MODULE__, struct_or_id)

      @doc """
      The records with the largest values of an attribute, the largest first: `{places, last}`,
      each place `%{id: .., value: ..}`. Pass `after: last` for the next page. `load: View` answers
      the view's structs instead, and leaves out the records it does not show.
      """
      def highest(attribute, limit, opts \\ []),
        do: Ecto.Hosi.RepoApi.highest(__MODULE__, attribute, limit, opts)

      @doc """
      The newest records of some keys by the view's `hosi_tuple key, order` index, newest first:
      `[%{id: .., key: .., at: ..}]`. `after:` a place from an earlier call starts after it.
      """
      def highest_in(view, tuple, keys, limit, opts \\ []),
        do: Ecto.Hosi.RepoApi.highest_in(__MODULE__, view, tuple, keys, limit, opts)

      @doc "Really remove entities, as hosigraph's `erase` does: `erase([[:ids, [id]]])`."
      def erase(erasures, opts \\ []), do: Ecto.Hosi.RepoApi.erase(__MODULE__, erasures, opts)

      @doc """
      Erase an account: every record that has it as `hosi/owner`, then leave the account's own
      record as a tombstone. The account is a struct or its id (UUID text with `ids: :uuidv7`).
      See `Ecto.Hosi.Account`.
      """
      def erase_account(account, opts \\ []),
        do: Ecto.Hosi.Account.erase(__MODULE__, account, opts)

      @doc """
      Let what `erase` took out leave the disk, as hosigraph's `clean` does. Returns its report;
      while `:"records-left"` is above 0, call it again. Waits as long as it takes unless
      `timeout:` says otherwise; `max_chunks:` limits one call.
      """
      def clean(opts \\ []), do: Ecto.Hosi.RepoApi.clean(__MODULE__, opts)

      @doc """
      Several writes in one atomic batch:

          Repo.write_batch(
            insert: {:post, post_changeset},
            insert: {:comment, comment_changeset, refs: [post_id: :post]},
            update: {:pin, Ecto.Changeset.change(%Pinned{}, pinned_at: now), record: :post},
            update: {:author, author_changeset}
          )
          #=> {:ok, %{post: %Post{}, comment: %Comment{}, pin: %Pinned{}, author: %Author{}}}
      """
      def write_batch(steps, opts \\ []), do: Ecto.Hosi.Batch.run(__MODULE__, steps, opts)

      @doc """
      Write facts directly, `[:create | :delete, id or [:tmp, n], attribute, value]`, with the
      rules of the attributes. See `Ecto.Hosi.Facts`.
      """
      def write_facts(ops, opts \\ []), do: Ecto.Hosi.Facts.write(__MODULE__, ops, opts)
    end
  end

  @shared_meta [:backend, :conn, :model, :declared, :precheck_unique, :ids]

  @impl Ecto.Adapter
  def ensure_all_started(_config, _type), do: {:ok, []}

  @impl Ecto.Adapter
  def init(config) do
    case Keyword.get(config, :join) do
      nil ->
        init_own(config)

      other ->
        {:ok, child, meta} = join(other)
        {:ok, child, Map.put(meta, :timeout, Keyword.get(config, :timeout, 15_000))}
    end
  end

  # `join: OtherRepo` (or `{OtherRepo, dynamic_name}`): a second repo over the SAME hosigraph, in
  # the same BEAM. It starts nothing and shares the other repo's connection, views and rules, so
  # its writes keep them in step. The other repo has to be started.
  defp join({_repo, name}) do
    child = %{
      id: {:joined, name},
      start: {Task, :start_link, [fn -> :ok end]},
      restart: :temporary
    }

    {:ok, child, name |> Ecto.Adapter.lookup_meta() |> Map.take(@shared_meta)}
  end

  defp join(repo) when is_atom(repo), do: join({repo, repo.get_dynamic_repo()})

  # A worker's default is 5 seconds, then the supervisor kills it: shorter than closing takes
  # after a large write (11 s after writing about 70 000 records, khana-rkt on one CPU).
  @shutdown :timer.minutes(1)

  defp init_own(config) do
    repo = Keyword.fetch!(config, :repo)
    backend = Keyword.get(config, :hosi, Hosi)
    if backend == Hosi, do: wait_for_children!()
    model = config |> Keyword.get(:schemas, []) |> Model.build()
    warn_undeclared(model)
    name = Keyword.get(config, :conn_name, Module.concat(repo, Conn))
    open = Config.open(config, model)

    child_spec = %{
      id: name,
      start: {Ecto.Hosi.Start, :start_link, [backend, [open: open, name: name], name]},
      type: :worker,
      shutdown: Keyword.get(config, :shutdown, @shutdown)
    }

    meta = %{
      backend: backend,
      conn: name,
      model: model,
      declared: for({attr, spec} <- open.schema, is_atom(attr), into: %{}, do: {attr, spec}),
      precheck_unique: Keyword.get(config, :precheck_unique, true),
      timeout: Keyword.get(config, :timeout, 15_000),
      ids: ids!(config)
    }

    {:ok, child_spec, meta}
  end

  # what kind of id the Repo makes: `Ecto.Hosi.PublicId`
  defp ids!(config) do
    case Keyword.get(config, :ids, :integer) do
      kind when kind in [:integer, :uuidv7] ->
        kind

      other ->
        raise ArgumentError, "ids: is :integer (the default) or :uuidv7, got #{inspect(other)}"
    end
  end

  defp warn_undeclared(model) do
    for {attr, holders} <- Model.undeclared(model) do
      fields = Enum.map(holders, &"#{inspect(&1)}.#{model.views[&1].field_of[attr]}")

      Logger.warning(
        "ecto_hosi: #{Model.kw(attr)} refers to a record and says nothing about a delete of it, so " <>
          "the reference is left pointing at nothing#{held(fields)}. Say what should happen: " <>
          "hosi_ref :field, on_delete: :cascade, :nilify, :restrict or :keep (or on_delete: in " <>
          "the vocabulary)"
      )
    end
  end

  defp held([]), do: ""
  defp held(fields), do: " (#{Enum.join(fields, ", ")})"

  @impl Ecto.Adapter
  def checkout(_meta, _config, fun), do: fun.()

  @impl Ecto.Adapter
  def checked_out?(_meta), do: false

  @impl Ecto.Adapter
  def loaders(primitive, type), do: Types.loaders(primitive, type)

  @impl Ecto.Adapter
  def dumpers(primitive, type), do: Types.dumpers(primitive, type)

  ## ------------------------------------------------------------ Ecto.Adapter.Queryable

  @impl Ecto.Adapter.Queryable
  def prepare(op, query) when op in [:all, :update_all, :delete_all], do: {:nocache, {op, query}}

  @impl Ecto.Adapter.Queryable
  def execute(meta, _query_meta, {:nocache, {:all, query}}, params, _opts) do
    Reader.no_subquery!(meta, query)
    Reader.all(meta, query, params)
  end

  def execute(meta, _query_meta, {:nocache, {:update_all, query}}, params, opts),
    do: meta |> writing(query, opts) |> Bulk.update_all(query, params)

  def execute(meta, _query_meta, {:nocache, {:delete_all, query}}, params, opts),
    do: meta |> writing(query, opts) |> Bulk.delete_all(query, params)

  # the meta for a query that writes, once the query may
  defp writing(meta, query, opts) do
    Reader.no_subquery!(meta, query)
    Backend.with_timeout(meta, opts)
  end

  @impl Ecto.Adapter.Queryable
  def stream(_meta, _query_meta, _query, _params, _opts) do
    raise ArgumentError,
          "Ecto.Adapters.Hosi does not support stream/2 (ecto_hosi's limit, not hosigraph's)"
  end

  ## ------------------------------------------------------------ Ecto.Adapter.Schema

  @impl Ecto.Adapter.Schema
  def autogenerate(:id), do: nil
  def autogenerate(:embed_id), do: Ecto.UUID.generate()
  def autogenerate(:binary_id), do: Ecto.UUID.bingenerate()

  @impl Ecto.Adapter.Schema
  def insert(meta, into, fields, on_conflict, returning, opts) do
    view = view!(meta, into)
    meta = Backend.with_timeout(meta, opts)
    Conflict.check!(on_conflict)
    {given, fields} = given_id(meta, fields)
    values = field_values(meta, fields)

    case Conflict.find(meta, view, values, on_conflict, given) do
      # a given id says which record the insert is: a conflict with another is not its to resolve
      {:conflict, id} when given != nil and id != given ->
        id_differs!(meta, given, id)

      {:conflict, id} ->
        upsert_existing(meta, view, id, values, on_conflict, returning)

      # a record the view does not show is not named: the insert goes on as without a target, and
      # the unique it meets is its error
      {:elsewhere, _} when given != nil ->
        create(meta, view, values, given, on_conflict, returning)

      {:elsewhere, id} ->
        if Conflict.nothing?(on_conflict),
          do: {:ok, []},
          else: Conflict.elsewhere!(view, id)

      :none ->
        create(meta, view, values, given, on_conflict, returning)
    end
  end

  defp create(meta, view, values, given, on_conflict, returning) do
    id_free!(meta, given)
    insert_new(meta, view, Change.new(meta, view, values), given, on_conflict, returning)
  end

  # With `ids: :uuidv7` an insert may give its own id (a UUID made elsewhere). It is claimed in the
  # write; hosigraph refuses one that is taken.
  defp given_id(%{ids: :uuidv7}, fields) do
    case Keyword.pop(fields, :id) do
      {nil, fields} -> {nil, fields}
      {id, fields} when is_integer(id) -> {id, fields}
    end
  end

  defp given_id(_meta, fields), do: {nil, fields}

  # A given id that is taken (also by a deleted record, until an erase) is refused when no
  # conflict found the record that has it; the claim in the write still refuses one taken meanwhile.
  # (A conflict on that record is an upsert of it, or nothing to do.)
  defp id_free!(_meta, nil), do: :ok

  defp id_free!(meta, given) do
    if Backend.taken?(meta, given) do
      raise Ecto.Hosi.Error,
        reason: :id_taken,
        message: "the id given to the insert is taken by another record: #{PublicId.wire(given)}"
    end

    :ok
  end

  defp id_differs!(meta, given, id) do
    raise Ecto.Hosi.Error,
      reason: {:id_differs, Backend.app_id(meta, id)},
      message:
        "the insert gives the id #{Backend.app_id(meta, given)}, and its conflict is with " <>
          "record #{Backend.app_id(meta, id)}: on_conflict acts only on the record that has the " <>
          "given id"
  end

  defp upsert_existing(meta, view, id, values, on_conflict, returning) do
    if Conflict.nothing?(on_conflict) do
      {:ok, []}
    else
      entity = Backend.read_one(meta, id)
      {ops, conds} = Conflict.ops(meta, view, id, entity, values, on_conflict)

      write_guarded(
        meta,
        view,
        ops,
        conds,
        fn -> returning_values(meta, view, id, returning) end,
        Map.new(values)
      )
    end
  end

  # `on_conflict: :nothing` treats a unique violation as "nothing to do", unless the insert gives
  # its id: the id is free here, so the violation is with another record.
  defp insert_new(meta, view, facts, given, on_conflict, returning) do
    nothing? = given == nil and Conflict.nothing?(on_conflict)

    case __check_unique__(meta, view, facts, nil) do
      [] ->
        ops = Backend.claim([:tmp, 1], given) ++ Change.create_ops(meta, [:tmp, 1], facts)

        case Backend.write(meta, ops) do
          {:ok, report} ->
            id = report |> Backend.temp_ids() |> Backend.temp_id(1)
            {:ok, returning_values(meta, view, id, returning)}

          # a given id taken meanwhile: `rejected/4` raises
          {:error, {_, kind, msg}} when kind in [:"write-rejected", :"unique-violation"] ->
            if nothing? and nothing_suppresses?(meta, view, facts, msg, on_conflict),
              do: {:ok, []},
              else: {:invalid, rejected(meta, view, facts, msg)}

          {:error, reason} ->
            raise Ecto.Hosi.Error, reason: reason
        end

      violations ->
        if nothing? and violations_on_target?(meta, view, violations, on_conflict),
          do: {:ok, []},
          else: {:invalid, violations}
    end
  end

  # Whether a set of pre-check unique violations is wholly on the conflict target, so
  # `on_conflict: :nothing` may treat it as "nothing to do".  Without a target any unique
  # violation may be skipped (the contract of `Conflict.targetless?/1`); with one, a violation on
  # an attribute the target does not name means the row was refused for a reason the caller did
  # not ask to ignore, and the error behavior is kept.
  defp violations_on_target?(meta, view, violations, on_conflict) do
    if Conflict.targetless?(on_conflict) do
      true
    else
      named = for {:unique, name} <- violations, do: name
      targets = conflict_target_names(meta, view, on_conflict)
      named != [] and Enum.all?(named, &(&1 in targets))
    end
  end

  # The constraint names a conflict target covers: a plain target is its own attributes (each a
  # unique column, or the members of a rule); a fragment is the derived rule that backs it.
  defp conflict_target_names(meta, view, {_, _, targets}) when is_list(targets) do
    case Enum.filter(meta.model.rules, &plain_rule?(&1, targets)) do
      # a multi-attribute target names a composite rule; when none exists over exactly those
      # attributes a single member's violation is a different conflict, so nothing is suppressible
      [] when length(targets) > 1 -> []
      [] -> Enum.map(targets, &Model.unique_name(meta.model, view, &1))
      rules -> Enum.map(rules, & &1.name)
    end
  end

  defp conflict_target_names(meta, _view, {_, _, {:unsafe_fragment, _} = frag}) do
    for rule <- fragment_rules(meta, frag), do: rule.name
  end

  defp conflict_target_names(_meta, _view, _), do: []

  # The plain unique rules a plain conflict target may stand for: `hosi_unique [:a, :b]` itself,
  # or a native tuple over the same members. An expression or partial rule (`lower`, `where`) is
  # not a plain target, even when its members happen to spell the same attributes.
  defp plain_rule?(rule, targets) do
    rule.lower == [] and rule.where == [] and Enum.sort(rule.attrs) == Enum.sort(targets)
  end

  # The derived rules a fragment conflict target stands for, resolved by its columns, its
  # `lower(column)` members and its `WHERE` conditions — two views may declare the same rule under
  # different names, so every match is kept.  A native tuple matches only a plain fragment (it has no
  # `lower` or `where` of its own), and an unrelated rule is never the conflict the target names.
  defp fragment_rules(meta, frag) do
    {items, conds} = Conflict.parse_fragment(frag)
    plain = for {:plain, a} <- items, do: a
    lower = for {:lower, a} <- items, do: a
    cols = Enum.sort(plain ++ lower)

    Enum.filter(meta.model.rules, fn rule ->
      Enum.sort(rule.attrs) == cols and
        Enum.sort(rule.lower) == Enum.sort(lower) and
        Enum.sort(rule.where) == Enum.sort(conds)
    end)
  end

  # Whether `on_conflict: :nothing` may treat a write-time unique violation as "nothing to do".
  # The conflict target decides: without one, any unique violation is nothing to do (the contract
  # of `Conflict.targetless?/1`); with one, only a violation of the rule the target names may be
  # suppressed, since a collision on another unique attribute means the row was not written for a
  # reason the caller did not ask to ignore. The message does not say which rule fired, so the
  # check is at the rule level: the violated attribute is the one the message names, and it is the
  # target's rule when the target covers exactly that attribute.
  defp nothing_suppresses?(meta, view, facts, msg, on_conflict) do
    if Conflict.targetless?(on_conflict) do
      true
    else
      target_attrs = conflict_target_attrs(meta, on_conflict)

      violated_attrs(msg, meta, view, facts) != [] and
        Enum.all?(violated_attrs(msg, meta, view, facts), &(&1 in target_attrs))
    end
  end

  # The attributes a conflict target names, in the form `violated_attrs/4` uses: a plain target is
  # its own attributes; an expression or partial index is the rule whose members the fragment
  # spells out, and that rule is kept under its own derived attribute. When the target matches no
  # unique rule, no violation can be its own, so the answer is empty and nothing is suppressed.
  defp conflict_target_attrs(meta, {_, _, targets}) when is_list(targets) do
    case Enum.filter(meta.model.rules, &plain_rule?(&1, targets)) do
      # same composite rule as the name check: without one a member's violation is not the target
      [] when length(targets) > 1 -> []
      [] -> targets
      rules -> Enum.map(rules, & &1.attr)
    end
  end

  defp conflict_target_attrs(meta, {_, _, {:unsafe_fragment, _} = frag}) do
    # A fragment target is backed by the derived unique rule(s) it resolves to by columns,
    # transformations and conditions; their derived attributes are what a violation of them names.
    # An unrelated rule's violation is not this conflict.
    for rule <- fragment_rules(meta, frag), do: rule.attr
  end

  defp conflict_target_attrs(_meta, _), do: []

  # The unique attributes the refusal message names, limited to those this write could break.
  defp violated_attrs(msg, meta, _view, facts) do
    uniques =
      for(
        {attr, _} <- Enum.sort(facts),
        match?(%{unique: true}, meta.model.attrs[attr]),
        do: attr
      ) ++
        for(rule <- native_rules(meta, facts), do: rule.attr)

    uniques = Enum.uniq(uniques)
    named = Enum.filter(uniques, &mentions?(msg, &1))

    case {named, uniques} do
      {[_ | _], _} -> named
      {[], [one]} -> [one]
      _ -> []
    end
  end

  @impl Ecto.Adapter.Schema
  def insert_all(meta, into, _header, rows, on_conflict, returning, placeholders, opts) do
    view = view!(meta, into)
    meta = Backend.with_timeout(meta, opts)
    Conflict.check!(on_conflict)

    unless placeholders in [nil, []] do
      raise ArgumentError,
            "Ecto.Adapters.Hosi does not support insert_all placeholders (ecto_hosi's limit)"
    end

    for row <- rows, {_, v} <- row, is_tuple(v) do
      raise ArgumentError,
            "Ecto.Adapters.Hosi insert_all takes plain values only (ecto_hosi's limit)"
    end

    # each row as {given id or nil, values}: with `ids: :uuidv7` a row may give its id, as an
    # insert may, and it is claimed in the write
    rows =
      for row <- rows do
        {given, fields} = given_id(meta, row)
        {given, field_values(meta, fields)}
      end

    distinct_given!(rows)

    if Conflict.raise?(on_conflict) do
      insert_all_plain(meta, view, rows, returning)
    else
      insert_all_conflict(meta, view, rows, on_conflict, returning)
    end
  end

  defp insert_all_plain(meta, view, rows, returning) do
    ops =
      rows
      |> Enum.with_index(1)
      |> Enum.flat_map(fn {{given, values}, n} ->
        Backend.claim([:tmp, n], given) ++
          Change.create_ops(meta, [:tmp, n], Change.new(meta, view, values))
      end)

    if ops == [] do
      {0, nil}
    else
      case Backend.write(meta, ops) do
        {:ok, report} ->
          temps = Backend.temp_ids(report)
          ids = for n <- 1..length(rows), do: Backend.temp_id(temps, n)
          {length(ids), insert_all_returning(meta, view, ids, returning)}

        {:error, {_, kind, msg}} when kind in [:"write-rejected", :"unique-violation"] ->
          insert_all_rejected!(msg)

        {:error, reason} ->
          raise Ecto.Hosi.Error, reason: reason
      end
    end
  end

  # Two rows that give one id would be one record twice: refused before anything is written.
  defp distinct_given!(rows) do
    given = for {id, _} <- rows, id != nil, do: id

    if length(given) != length(Enum.uniq(given)) do
      raise ArgumentError, "Ecto.Adapters.Hosi: two rows of the insert_all give the same id"
    end

    :ok
  end

  # What a row of insert_all that is the first with its conflict key does; with a given id, the
  # same rules as `insert/6`.
  defp planned(meta, _view, _values, given, _on_conflict, _nothing?, {:conflict, id})
       when given != nil and id != given,
       do: id_differs!(meta, given, id)

  defp planned(meta, view, values, given, _on_conflict, _nothing?, {:elsewhere, _})
       when given != nil,
       do: {:new, Change.new(meta, view, values), given}

  defp planned(_meta, _view, _values, _given, _on_conflict, true, {kind, _})
       when kind in [:conflict, :elsewhere],
       do: :skip

  defp planned(_meta, _view, values, _given, _on_conflict, _nothing?, {:conflict, id}),
    do: {:old, id, values}

  defp planned(_meta, view, _values, _given, _on_conflict, _nothing?, {:elsewhere, id}),
    do: Conflict.elsewhere!(view, id)

  defp planned(meta, view, values, given, on_conflict, _nothing?, :none),
    do: planned_new(meta, view, values, given, on_conflict)

  # What a row of insert_all came to, for the rows after it with the same conflict key: the record
  # it met, a record the view does not show, or a new record (with the id it gives, or nil).
  defp came_to({:conflict, id}, _given), do: {:record, id}
  defp came_to({:elsewhere, id}, _given), do: {:elsewhere, id}
  defp came_to(_found, given), do: {:new, given}

  # A later row with the same conflict key that gives `given`: the same insert again when it is the
  # record the first row met; otherwise refused, as `insert/6` refuses it.
  defp same_record!(_meta, given, {:record, given}), do: :ok
  defp same_record!(meta, given, {:record, id}), do: id_differs!(meta, given, id)

  defp same_record!(_meta, _given, {:new, _}) do
    raise ArgumentError,
          "Ecto.Adapters.Hosi: two rows of the insert_all have the same conflict_target, and " <>
            "the later one gives an id that the record of the first will not have"
  end

  # A refused insert_all: a given id that is taken (also by a deleted record, until an erase) is
  # said as such, as for an insert; the claim in the write is the only check, to keep it one write.
  defp insert_all_rejected!(msg) do
    if mentions?(msg, PublicId.attr()) do
      raise Ecto.Hosi.Error,
        reason: :id_taken,
        message: "an id given to the insert_all is taken by another record: " <> msg
    end

    raise Ecto.Hosi.Error, message: "insert_all was rejected by hosigraph: " <> msg
  end

  # insert_all with on_conflict: each row is new, or collides with an existing record (the action
  # applies to it), or is skipped. One write for all of it.
  defp insert_all_conflict(meta, view, rows, on_conflict, returning) do
    nothing? = Conflict.nothing?(on_conflict)

    {actions, _seen} =
      Enum.map_reduce(rows, %{}, fn {given, values}, seen ->
        key = Conflict.key(view, values, on_conflict)
        prior = key && Map.get(seen, key)

        cond do
          # a row that gives its id, after one that met a record the view does not show: the
          # insert goes on as on its own (`insert/6`), and its claim or the unique is its error
          given != nil and match?({:elsewhere, _}, prior) ->
            {{:new, Change.new(meta, view, values), given}, seen}

          prior != nil ->
            # a row that gives its id is about the record the row before it came to, or refused,
            # in whichever order the rows are
            if given != nil, do: same_record!(meta, given, prior)

            if nothing? do
              {:skip, seen}
            else
              raise ArgumentError,
                    "Ecto.Adapters.Hosi: on_conflict cannot affect a record a second time " <>
                      "(two rows of the insert_all have the same conflict_target; ecto_hosi's limit)"
            end

          true ->
            found = Conflict.find(meta, view, values, on_conflict, given)
            seen = if key, do: Map.put(seen, key, came_to(found, given)), else: seen
            {planned(meta, view, values, given, on_conflict, nothing?, found), seen}
        end
      end)

    olds = for {:old, id, _} <- actions, do: id
    entities = Map.new(Backend.read(meta, olds))

    # `{ops, conds, id}` of each row that writes; joined once, as appending row by row would copy
    # the whole write for each of them
    {parts, _n} =
      Enum.flat_map_reduce(actions, 0, fn
        :skip, n ->
          {[], n}

        {:new, facts, given}, n ->
          n = n + 1
          ops = Backend.claim([:tmp, n], given) ++ Change.create_ops(meta, [:tmp, n], facts)
          {[{ops, [], {:new, n}}], n}

        {:old, id, values}, n ->
          {o, c} = Conflict.ops(meta, view, id, Map.fetch!(entities, id), values, on_conflict)
          {[{o, c, {:old, id}}], n}
      end)

    ops = Enum.flat_map(parts, &elem(&1, 0))
    conds = Enum.flat_map(parts, &elem(&1, 1))
    ids = Enum.map(parts, &elem(&1, 2))

    if ids == [] do
      {0, nil}
    else
      opts = if conds == [], do: [], else: [when: conds]

      # (nothing to write when every row leaves its record as it is)
      result = if ops == [], do: {:ok, %{}}, else: Backend.write(meta, ops, opts)

      case result do
        {:ok, report} ->
          temps = Backend.temp_ids(report)

          real =
            Enum.map(ids, fn
              {:new, n} -> Backend.temp_id(temps, n)
              {:old, id} -> id
            end)

          {length(real), insert_all_returning(meta, view, real, returning)}

        {:error, {_, :conflict, _}} ->
          raise Ecto.Hosi.Error, message: "a record changed while insert_all ran; try again"

        {:error, {_, kind, msg}} when kind in [:"write-rejected", :"unique-violation"] ->
          insert_all_rejected!(msg)

        {:error, reason} ->
          raise Ecto.Hosi.Error, reason: reason
      end
    end
  end

  # A row with no target under `:nothing` is skipped when it would break a unique value.
  # `:nothing` without a target passes over a row that breaks a unique, unless the row gives its
  # id: the id is free here, so the violation is with another record (as `insert_new/6`)
  defp planned_new(meta, view, values, nil, {:nothing, _, []}) do
    facts = Change.new(meta, view, values)
    if __check_unique__(meta, view, facts, nil) == [], do: {:new, facts, nil}, else: :skip
  end

  defp planned_new(meta, view, values, given, _on_conflict),
    do: {:new, Change.new(meta, view, values), given}

  @impl Ecto.Adapter.Schema
  def update(meta, row, fields, filters, returning, opts) do
    view = view!(meta, row)
    meta = Backend.with_timeout(meta, opts)
    {id, locks} = split_filters(filters)
    changes = field_values(meta, fields, keep_nil: true)
    entity = if id > 1, do: Backend.read_one(meta, id), else: %{}

    if Change.reachable?(view, entity) do
      {ops, conds} = Change.update(meta, id, entity, changes)
      sets = Change.sets(meta, changes, entity)

      conds = Change.existence(meta, view, id, entity) ++ conds ++ lock_conditions(id, locks)

      case __check_unique__(meta, view, sets, id, entity) do
        [] ->
          write_guarded(
            meta,
            view,
            ops,
            conds,
            fn -> returning_values(meta, view, id, returning) end,
            sets
          )

        violations ->
          {:invalid, violations}
      end
    else
      {:error, :stale}
    end
  end

  @impl Ecto.Adapter.Schema
  def delete(meta, row, filters, _returning, opts) do
    view = view!(meta, row)
    meta = Backend.with_timeout(meta, opts)
    {id, locks} = split_filters(filters)
    entity = if id > 1, do: Backend.read_one(meta, id), else: %{}

    if Model.member?(view, entity) do
      case Delete.plan(meta, view, [{id, entity}]) do
        {:ok, ops, conds} ->
          write_guarded(meta, view, ops, conds ++ lock_conditions(id, locks), fn -> [] end, %{})

        {:restrict, name} ->
          {:invalid, [foreign_key: name]}

        {:refused, info} ->
          raise Ecto.Hosi.Error, reason: {:refused, info}, message: Delete.message(meta, info)
      end
    else
      {:error, :stale}
    end
  end

  ## ------------------------------------------------------------ Ecto.Adapter.Transaction
  # Not SQL transactions; see Ecto.Hosi.Tx for what they are and are not.

  @impl Ecto.Adapter.Transaction
  def transaction(meta, opts, fun), do: meta |> Backend.with_timeout(opts) |> Tx.run(fun)

  @impl Ecto.Adapter.Transaction
  def in_transaction?(meta), do: Tx.active?(meta)

  @impl Ecto.Adapter.Transaction
  def rollback(meta, value), do: Tx.rollback(meta, value)

  ## ------------------------------------------------------------ Ecto.Adapter.Storage

  @impl Ecto.Adapter.Storage
  def storage_up(opts) do
    dir = Keyword.fetch!(opts, :dir)

    if File.dir?(dir) do
      {:error, :already_up}
    else
      case File.mkdir_p(dir) do
        :ok -> :ok
        {:error, reason} -> {:error, :file.format_error(reason) |> to_string()}
      end
    end
  end

  @impl Ecto.Adapter.Storage
  def storage_down(opts) do
    dir = Keyword.fetch!(opts, :dir)

    if File.dir?(dir) do
      case File.rm_rf(dir) do
        {:ok, _} -> :ok
        {:error, reason, _} -> {:error, :file.format_error(reason) |> to_string()}
      end
    else
      {:error, :already_down}
    end
  end

  @impl Ecto.Adapter.Storage
  def storage_status(opts), do: if(File.dir?(Keyword.fetch!(opts, :dir)), do: :up, else: :down)

  ## ------------------------------------------------------------ helpers

  # The BEAM starts with SIGCHLD ignored, so the kernel reaps every child the moment it exits.
  # hosigraph's Haskell runtime lives inside the BEAM and starts `dtlv` (or java) itself; when
  # it then waits for that child it gets ECHILD ("waitForProcess: does not exist (No child
  # processes)"). Restoring the default makes the wait work. It is a setting of the whole VM.
  defp wait_for_children! do
    :os.set_signal(:sigchld, :default)
  end

  # the view a write goes through
  defp view!(meta, %{schema: schema} = into) when not is_nil(schema) do
    view = Model.view(meta.model, schema)
    Reader.source!(view, Map.get(into, :source, view.source))
    view
  end

  defp view!(_meta, into) do
    raise ArgumentError,
          "Ecto.Adapters.Hosi does not write by name (#{inspect(Map.get(into, :source))}): " <>
            "hosigraph has no tables, so a name says nothing about the facts. Write through a " <>
            "view of the Repo's :schemas, or with Repo.write_facts/2 (ecto_hosi's limit)"
  end

  # [{attribute, value}] as Ecto gives them -> as the adapter holds them (nil values are not
  # facts, except when removing)
  defp field_values(meta, fields, opts \\ []) do
    keep_nil? = Keyword.get(opts, :keep_nil, false)

    for {attr, value} <- fields, keep_nil? or not is_nil(value) do
      if attr == :id do
        raise ArgumentError,
              "Ecto.Adapters.Hosi cannot insert or change an id: hosigraph makes them " <>
                "(ecto_hosi's limit)"
      end

      {attr, Store.normalize(meta.model, attr, value)}
    end
  end

  defp split_filters(filters) do
    {id_pair, locks} = Enum.split_with(filters, fn {f, _} -> f == :id end)

    case id_pair do
      # An id `PublicId.valid?/1` refuses (0, 1, a negative) is not rejected: it names no record,
      # so the update or delete is stale. Passing it on lets the empty read below end in
      # `{:error, :stale}` rather than raising where `PublicId.wire/1` would.
      [{:id, id}] when is_integer(id) ->
        {id, locks}

      _ ->
        raise ArgumentError,
              "Ecto.Adapters.Hosi needs the integer :id to update or delete a record " <>
                "(ecto_hosi's public ids are integers)"
    end
  end

  defp lock_conditions(id, locks) do
    for {attr, v} <- locks do
      if is_nil(v), do: [:unset, id, attr], else: [:holds, id, attr, v]
    end
  end

  defp write_guarded(meta, view, ops, conds, on_ok, values) do
    if ops == [] do
      # nothing to change, and the record was just read
      {:ok, on_ok.()}
    else
      case Backend.write(meta, ops, when: conds) do
        {:ok, _} ->
          {:ok, on_ok.()}

        {:error, {_, :conflict, _}} ->
          {:error, :stale}

        {:error, {_, kind, msg}} when kind in [:"write-rejected", :"unique-violation"] ->
          {:invalid, rejected(meta, view, values, msg)}

        {:error, reason} ->
          raise Ecto.Hosi.Error, reason: reason
      end
    end
  end

  # The values Ecto asked back (`:id`, or fields it wants read after the write).
  defp returning_values(_meta, _view, id, [:id]), do: [id: id]
  defp returning_values(_meta, _view, _id, []), do: []

  defp returning_values(meta, view, id, returning) do
    entity = Backend.read_back(fn -> Backend.read_one(meta, id) end)
    for attr <- returning, do: {attr, returned(meta, view, id, entity, attr)}
  end

  defp insert_all_returning(_meta, _view, _ids, []), do: nil
  defp insert_all_returning(_meta, _view, ids, [:id]), do: Enum.map(ids, &[&1])

  defp insert_all_returning(meta, view, ids, returning) do
    entities = Backend.read_back(fn -> Backend.get_entities(meta, ids) end) |> Backend.ok!()

    for {id, entity} <- Enum.zip(ids, entities) do
      for attr <- returning, do: returned(meta, view, id, entity, attr)
    end
  end

  defp returned(_meta, _view, id, _entity, :id), do: id

  defp returned(meta, view, _id, entity, attr) do
    case meta.model.attrs[attr] do
      %{card: :many} -> entity |> Map.get(attr, []) |> Enum.sort()
      _ -> Types.read(view.types[attr], Backend.first(entity, attr))
    end
  end

  ## ---- unique constraints
  #
  # Before writing, ask whether a unique value is already taken: that answers precisely, with the
  # constraint name `unique_constraint/3` expects. hosigraph's own `unique` stays the guard against
  # races; if it still refuses, `rejected/4` works out which attribute from the message.

  @doc false
  # the unique rules that the values (`%{attribute => value}`) would break, by the constraint
  # name of a write through `view`
  def __check_unique__(meta, view, values, self_id, entity \\ nil) do
    meta
    |> __taken__(values, self_id, entity)
    |> Enum.map(&{:unique, Model.unique_name(meta.model, view, &1)})
    |> Enum.uniq()
  end

  @doc false
  # the same, as the attributes of those rules
  def __taken__(%{precheck_unique: false}, _values, _self_id, _entity), do: []

  def __taken__(meta, values, self_id, entity) do
    plain =
      for {attr, v} <- Enum.sort(values),
          match?(%{unique: true, tuple: nil}, meta.model.attrs[attr]),
          element <- Store.elements(meta.model, attr, v),
          known?(element),
          taken?(meta, attr, element, self_id),
          uniq: true,
          do: attr

    plain ++ tuple_violations(meta, values, self_id, entity)
  end

  defp known?([:tmp, _]), do: false
  defp known?([:ref, _]), do: false
  defp known?(_), do: true

  # A `tuple: true` rule is hosigraph's own tuple: ask for the pair as one value. The parts a
  # write does not touch are read from the record (an update).
  defp tuple_violations(meta, values, self_id, entity) do
    for rule <- native_rules(meta, values),
        parts = tuple_values(rule, values, entity || %{}),
        parts != nil,
        taken?(meta, rule.attr, parts, self_id) do
      rule.attr
    end
  end

  # the `tuple: true` rules that a write of these values touches
  defp native_rules(meta, values),
    do: meta.model |> Derived.touched(Map.keys(values)) |> Enum.filter(& &1.native)

  defp tuple_values(rule, values, entity) do
    parts =
      Enum.map(rule.attrs, fn a ->
        if Map.has_key?(values, a), do: values[a], else: Backend.first(entity, a)
      end)

    if Enum.any?(parts, &(is_nil(&1) or not known?(&1))), do: nil, else: parts
  end

  defp taken?(meta, attr, value, self_id) do
    value =
      case meta.model.attrs[attr] do
        %{tuple: parts} when parts != nil ->
          Enum.zip_with(parts, value, &Store.out(meta.model, &1, &2))

        _ ->
          Store.out(meta.model, attr, value)
      end

    req = %{q: "[:find ?e :in $ ?v :where [?e #{Model.kw(attr)} ?v]]", inputs: [[:scalar, value]]}
    rows = meta |> Backend.query(req) |> Backend.ok!()
    Enum.any?(rows, fn [e] -> e != self_id end)
  end

  defp rejected(meta, view, values, message) do
    # an id given to an insert (`ids: :uuidv7`) that a record has already
    if mentions?(message, PublicId.attr()) do
      raise Ecto.Hosi.Error,
        reason: :id_taken,
        message: "the id given to the insert is taken by another record: " <> message
    end

    # a tuple the khana keeps is never in the write, but it is what hosigraph names
    uniques =
      for(
        {attr, _} <- Enum.sort(values),
        match?(%{unique: true}, meta.model.attrs[attr]),
        do: attr
      ) ++
        for(rule <- native_rules(meta, values), do: rule.attr)

    uniques = Enum.uniq(uniques)
    named = Enum.filter(uniques, &mentions?(message, &1))
    name = &{:unique, Model.unique_name(meta.model, view, &1)}

    case {named, uniques} do
      {[_ | _], _} -> Enum.map(named, name)
      {[], [one]} -> [name.(one)]
      _ -> raise Ecto.Hosi.Error, message: "hosigraph refused the write: " <> message
    end
  end

  # Does the message name this attribute?  The refusal echoes the refused value, so where the
  # message is a Datom (`#datalevin/Datom [<entity> :<attr> <value>]`) only its attribute token
  # counts; a value that happens to spell another attribute's name is not a violation of it.  A
  # refusal that is not a Datom falls back to naming `:email` or `:"user/email"` anywhere.
  defp mentions?(message, attr) do
    case datom_attr(message) do
      nil ->
        Regex.match?(~r/:"?#{Regex.escape(Atom.to_string(attr))}(?![\w\/\-\.+])/, message)

      tok ->
        tok == Atom.to_string(attr)
    end
  end

  # the attribute token of `Cannot add #datalevin/Datom [<entity> :<attr> <value>] ...`, without the
  # colon, or nil when the message is not that shape
  defp datom_attr(message) do
    case Regex.run(~r/#datalevin\/Datom \[\S+ :([^\s\]]+)/, message) do
      [_, tok] -> tok
      _ -> nil
    end
  end
end
