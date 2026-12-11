defmodule Ecto.Hosi.Backend do
  @moduledoc false
  # The one place that talks to hosigraph. The module that answers (`Hosi`, or a test double with
  # the same functions) lives in the adapter meta as `:backend`; the connection as `:conn`.

  alias Ecto.Hosi.{PublicId, Store}

  def write(meta, ops, opts \\ []) do
    # keywords and UUIDs get hosigraph's form here, once
    ops = Store.ops(meta.model, ops)

    opts =
      case Keyword.fetch(opts, :when) do
        {:ok, conds} -> Keyword.put(opts, :when, Store.conds(meta.model, conds))
        :error -> opts
      end

    if Ecto.Hosi.Tx.active?(meta) do
      Ecto.Hosi.Tx.before_write(meta, ops)
      result = send_write(meta, ops, opts)
      with {:ok, report} <- result, do: Ecto.Hosi.Tx.after_write(meta, report)
      result
    else
      send_write(meta, ops, opts)
    end
  end

  @doc "`meta` with the `timeout:` of one Repo call, if it has one, in place of the Repo's."
  def with_timeout(meta, opts) do
    case Keyword.get(opts, :timeout) do
      nil -> meta
      timeout -> Map.put(meta, :timeout, timeout)
    end
  end

  def timeout(meta), do: Map.get(meta, :timeout, 15_000)

  @doc "One write to hosigraph (values in hosigraph's form), waited for as long as `timeout/1` says."
  def send_write(meta, ops, opts \\ []) do
    timeout = timeout(meta)
    ops = Store.ops(meta.model, ops)

    opts =
      case Keyword.fetch(opts, :when) do
        {:ok, conds} -> Keyword.put(opts, :when, Store.conds(meta.model, conds))
        :error -> opts
      end

    {ops, opts} =
      cond do
        public?(meta) -> public_write(meta, ops, opts)
        ids(meta) == :uuidv7 -> {add_primary_ids(meta, ops), opts}
        true -> {ops, opts}
      end

    waited(timeout, fn ->
      meta.backend.write(meta.conn, ops, Keyword.put(opts, :timeout, timeout))
    end)
    |> decode_write_report(meta)
  end

  @doc """
  `fun`, a call that changes the database. When the wait for it runs out, hosigraph goes on with
  it: the error says that nobody knows yet whether it will be saved.
  """
  def waited(timeout, fun) do
    fun.()
  catch
    :exit, {:timeout, {GenServer, :call, _}} ->
      raise Ecto.Hosi.Error,
        reason: :timeout,
        message:
          "hosigraph did not answer the write within #{timeout} ms. The result is unknown: " <>
            "hosigraph goes on with it, so it may still take effect, also inside a transaction, " <>
            "which then cannot take it back. Look before you try again, or give a longer timeout:."
  end

  @doc "`fun`, reading back what a write has just saved."
  def read_back(fun) do
    fun.()
  catch
    :exit, {:timeout, {GenServer, :call, _}} ->
      raise Ecto.Hosi.Error,
        reason: :timeout,
        message: "the write was saved, but reading it back timed out. Do not write it again."
  end

  @doc "`{:ok, entities}`, each `%{attr => [values]}` in the adapter's form."
  def get_entities(meta, ids) do
    wire_ids = if public?(meta), do: Enum.map(ids, &PublicId.wire/1), else: ids

    with {:ok, entities} <- meta.backend.get_entities(meta.conn, wire_ids) do
      entities = Enum.map(entities, &decode(meta, &1))
      {:ok, Enum.map(entities, &Store.entity(meta.model, &1))}
    end
  end

  @doc """
  Whether a record has the id, or had it: a delete leaves the id (an empty record) until an erase,
  and the id stays taken.
  """
  def taken?(meta, id) do
    wire = if public?(meta), do: PublicId.wire(id), else: id
    {:ok, [entity]} = meta.backend.get_entities(meta.conn, [wire])
    entity != %{}
  end

  @doc "`{:ok, entities}` after public-id reference conversion, but before field conversion."
  def raw_entities(meta, ids) do
    wire_ids = if public?(meta), do: Enum.map(ids, &PublicId.wire/1), else: ids

    with {:ok, entities} <- meta.backend.get_entities(meta.conn, wire_ids) do
      {:ok, Enum.map(entities, &decode(meta, &1))}
    end
  end

  @doc "`[{id, entity}]` of these ids."
  def read(_meta, []), do: []

  def read(meta, ids) do
    ids
    |> Enum.chunk_every(500)
    |> Enum.flat_map(fn chunk ->
      meta |> get_entities(chunk) |> ok!() |> then(&Enum.zip(chunk, &1))
    end)
  end

  @doc "The entity of one id (`%{}` when there is none)."
  def read_one(meta, id) do
    case meta |> get_entities([id]) |> ok!() do
      [entity] -> entity
      _ -> %{}
    end
  end

  @doc "One query; the rows of its answer."
  def query(meta, %{q: _} = req) do
    with {:ok, [rows]} <- query_all(meta, [req]), do: {:ok, rows}
  end

  @doc "Several queries in one call, answered from one snapshot; the rows of each answer."
  def query_all(meta, reqs) do
    reqs = Enum.map(reqs, &(&1 |> normalize_inputs(meta) |> with_columns()))

    case meta.backend.query_many(meta.conn, reqs) do
      {:ok, answers} when length(answers) == length(reqs) ->
        {:ok, Enum.zip_with(reqs, answers, &rows(meta, &1, &2))}

      {:ok, other} ->
        {:error, {:internal, nil, "unexpected query answer: " <> inspect(other)}}

      {:error, _} = e ->
        e
    end
  end

  defp rows(meta, req, rows) do
    rows = Enum.reject(rows, &unnamed?(&1, req.columns))

    if public?(meta),
      do: Enum.map(rows, fn row -> Enum.map(row, &decode_value/1) end),
      else: rows
  end

  # A record found by the query whose public id is gone: an erase has taken its id, and hosigraph's
  # index has not yet let it go. It is being erased, so a read leaves it out.
  defp unnamed?(row, columns) do
    row
    |> Enum.zip(columns)
    |> Enum.any?(&match?({[:"hosi/unresolved"], [:entity]}, &1))
  end

  @doc "The events of one id, with public-id conversion at the ABI edge."
  def history(meta, id) do
    id = if public?(meta), do: PublicId.wire(id), else: id

    case meta.backend.history(meta.conn, id) do
      {:ok, events} ->
        {:ok, if(public?(meta), do: Enum.map(events, &decode_event/1), else: events)}

      other ->
        other
    end
  end

  @doc "hosigraph's highest, with public-id conversion at the ABI edge."
  def highest(meta, attr, limit, opts) do
    opts = if public?(meta), do: encode_cursor(opts), else: opts

    case meta.backend.highest(meta.conn, attr, limit, opts) do
      {:ok, places} ->
        {:ok, if(public?(meta), do: Enum.map(places, &decode_place/1), else: places)}

      other ->
        other
    end
  end

  @doc "hosigraph's highest_in, with public-id conversion at the ABI edge."
  def highest_in(meta, attr, keys, limit, opts) do
    opts = if public?(meta), do: encode_cursor(opts), else: opts

    case meta.backend.highest_in(meta.conn, attr, keys, limit, opts) do
      {:ok, places} ->
        {:ok, if(public?(meta), do: Enum.map(places, &decode_place/1), else: places)}

      other ->
        other
    end
  end

  @doc "hosigraph's erase, with public-id conversion at the ABI edge."
  def erase(meta, erasures, opts) do
    erasures = if public?(meta), do: encode_erasures(erasures), else: erasures

    case meta.backend.erase(meta.conn, erasures, opts) do
      {:ok, report} -> {:ok, decode_erase_report(meta, report)}
      other -> other
    end
  end

  @doc "Count live entities missing the public primary id (pre-0.3 migration)."
  def migration_status(meta), do: meta.backend.migration_status(meta.conn)

  @doc "Preserve pre-0.3 numeric application ids as decimal-string public ids."
  def migrate_primary_ids(meta), do: meta.backend.migrate_primary_ids(meta.conn)

  @doc """
  The op that gives the new record `ref` the id `id` (none when `id` is nil). Only a Repo with
  `ids: :uuidv7` takes ids from outside.
  """
  def claim(_ref, nil), do: []
  def claim(ref, id) when is_integer(id), do: [[:create, ref, PublicId.attr(), id]]

  def ok!({:ok, value}), do: value
  def ok!({:error, reason}), do: raise(Ecto.Hosi.Error, reason: reason)

  @doc """
  `%{n => id}`: the real id each `[:tmp, n]` became, from the report of a write. Made once for a
  write, so that finding the ids of many new records does not walk the whole report for each one.
  """
  def temp_ids(report) do
    (Map.get(report, :temps) || [])
    |> Enum.flat_map(fn
      [n, id] -> [{n, id}]
      {n, id} -> [{n, id}]
      _ -> []
    end)
    |> Map.new()
  end

  @doc "The real id `[:tmp, n]` became, from `temp_ids/1`."
  def temp_id(temps, n) do
    case temps do
      %{^n => id} when not is_nil(id) -> id
      _ -> raise Ecto.Hosi.Error, message: "hosigraph did not report an id for [:tmp, #{n}]"
    end
  end

  @doc "A value as an op writes it: ids of other records are `[:ref, id]` for reference attributes."
  def wrap(meta, attr, value) do
    case meta.model.attrs do
      %{^attr => %{type: :ref}} -> ref(value)
      _ -> value
    end
  end

  defp ref([:ref, _] = ref), do: ref
  defp ref(value), do: [:ref, value]

  @doc "The first value of an attribute in an entity map."
  def first(entity, attr) do
    case Map.get(entity, attr) do
      [v | _] -> v
      _ -> nil
    end
  end

  ## ---- hosigraph 0.3's public-id edge
  #
  # The adapter still uses its own positive integer ids inside Elixir. On the ABI they are strings
  # (`PublicId.wire/1`), chosen here and kept in the reserved unique attribute ecto-hosi/id. They are
  # host ids; hosigraph's internal numeric id never crosses this boundary. With `ids: :uuidv7` they
  # are chosen here for any backend, so that the ids a test double makes are UUIDv7 too.

  @doc "The kind of id a Repo makes: `:integer` (the default) or `:uuidv7`."
  def ids(meta), do: Map.get(meta, :ids, :integer)

  @doc "Whether the backend speaks public ids (`PublicId`), kept in `ecto-hosi/id`."
  def public_ids?(meta), do: public?(meta)

  defp public?(meta) do
    meta.backend == Hosi or
      (Code.ensure_loaded?(meta.backend) and function_exported?(meta.backend, :public_ids?, 0) and
         meta.backend.public_ids?())
  end

  defp public_write(meta, ops, opts) do
    ops = add_primary_ids(meta, ops)
    ops = Enum.map(ops, &encode_op/1)

    opts =
      case Keyword.fetch(opts, :when) do
        {:ok, conds} -> Keyword.put(opts, :when, encode_conds(conds))
        :error -> opts
      end

    {ops, opts}
  end

  defp add_primary_ids(meta, ops) do
    tmps =
      ops
      |> Enum.flat_map(fn
        [kind, [:tmp, n], _attr, _value] when kind in [:create, :delete] -> [n]
        _ -> []
      end)
      |> Enum.uniq()

    claimed =
      for [_, [:tmp, n], attr, _] <- ops, attr == PublicId.attr(), into: MapSet.new(), do: n

    primary =
      for n <- tmps, not MapSet.member?(claimed, n) do
        [:create, [:tmp, n], PublicId.attr(), PublicId.new(ids(meta))]
      end

    primary ++ ops
  end

  defp encode_conds(conds) do
    Enum.map(conds, fn
      [kind, id, attr, value] when kind in [:holds, :lacks] ->
        [kind, encode_entity_ref(id), attr, encode_nested(value)]

      [:unset, id, attr] ->
        [:unset, encode_entity_ref(id), attr]

      other ->
        other
    end)
  end

  defp encode_op([:create, ref, attr, id]) when attr == :"ecto-hosi/id" and is_integer(id),
    do: [:create, encode_entity_ref(ref), attr, PublicId.wire(id)]

  defp encode_op([kind, ref, attr, value]) when kind in [:create, :delete],
    do: [kind, encode_entity_ref(ref), attr, encode_write_value(value)]

  defp encode_op(other), do: other

  defp encode_entity_ref(id) when is_integer(id), do: PublicId.wire(id)
  defp encode_entity_ref(other), do: other

  defp encode_write_value([:ref, id]) when is_integer(id), do: [:ref, PublicId.wire(id)]
  defp encode_write_value(value), do: encode_nested(value)

  # Only explicit entity markers are converted inside values. A plain integer is often an ordinary
  # long attribute and must stay a long.
  defp encode_nested([:"hosi/tuple", parts]),
    do: [:"hosi/tuple", Enum.map(parts, &encode_nested/1)]

  defp encode_nested([:"hosi/ref", id]) when is_integer(id), do: [:"hosi/ref", PublicId.wire(id)]
  defp encode_nested(values) when is_list(values), do: Enum.map(values, &encode_nested/1)

  defp encode_nested(map) when is_map(map) and not is_struct(map),
    do: Map.new(map, fn {k, v} -> {k, encode_nested(v)} end)

  defp encode_nested(other), do: other

  defp encode_cursor(opts) do
    case Keyword.fetch(opts, :after) do
      {:ok, %{id: id} = place} when is_integer(id) ->
        place = %{place | id: PublicId.wire(id)}
        place = Map.update(place, :val, nil, &encode_nested/1)
        Keyword.put(opts, :after, place)

      _ ->
        opts
    end
  end

  defp encode_erasures(erasures) do
    Enum.map(erasures, fn
      [:ids, ids] ->
        [:ids, Enum.map(ids, &encode_entity_ref/1)]

      [:span, first, last] ->
        [:span, encode_entity_ref(first), encode_entity_ref(last)]

      [:"owned-by", attrs, owners] ->
        [:"owned-by", attrs, Enum.map(owners, &encode_entity_ref/1)]

      [:"owned-by-between", attrs, owners, from, to] ->
        [:"owned-by-between", attrs, Enum.map(owners, &encode_entity_ref/1), from, to]

      [:"owned-through", levels, owners] ->
        [:"owned-through", levels, Enum.map(owners, &encode_entity_ref/1)]

      other ->
        other
    end)
  end

  defp decode_write_report({:ok, report}, meta) do
    if public?(meta) do
      temps =
        report
        |> Map.get(:temps, [])
        |> Enum.map(fn
          [n, id] when is_binary(id) -> [n, PublicId.read!(id)]
          other -> other
        end)

      {:ok, Map.put(report, :temps, temps)}
    else
      {:ok, report}
    end
  end

  defp decode_write_report(other, _meta), do: other

  defp decode_event(%{id: id} = event) when is_binary(id),
    do: event |> Map.put(:id, PublicId.read!(id)) |> decode_value()

  defp decode_event(event), do: decode_value(event)

  defp decode_place(%{id: id} = place) when is_binary(id),
    do: place |> Map.put(:id, PublicId.read!(id)) |> decode_value()

  defp decode_place(place), do: decode_value(place)

  defp decode_erase_report(meta, report) do
    cond do
      public?(meta) ->
        Map.update(report, :owned, [], fn ids ->
          Enum.map(ids, &app_id(meta, PublicId.read!(&1)))
        end)

      Map.has_key?(report, :owned) ->
        Map.update!(report, :owned, fn ids -> Enum.map(ids, &app_id(meta, &1)) end)

      true ->
        report
    end
  end

  @doc """
  An id as the app sees it: UUID text for a Repo with `ids: :uuidv7` (as `Ecto.Hosi.UUIDv7` loads
  it), the integer otherwise.
  """
  def app_id(meta, id) when is_integer(id),
    do: if(ids(meta) == :uuidv7, do: PublicId.uuid_text(id), else: id)

  def app_id(_meta, id), do: id

  # the public id is not a field of the record: it is read as the id
  defp decode(meta, entity) do
    if public?(meta), do: decode_entity(entity), else: Map.delete(entity, PublicId.attr())
  end

  defp decode_entity(entity) do
    entity
    |> Map.delete(PublicId.attr())
    |> Map.new(fn {attr, values} -> {attr, Enum.map(values, &decode_value/1)} end)
  end

  defp decode_value([:"hosi/tuple", parts]), do: Enum.map(parts, &decode_value/1)
  defp decode_value([:"hosi/unresolved"]), do: nil
  defp decode_value([:"hosi/ref", id]) when is_binary(id), do: PublicId.read!(id)
  defp decode_value(values) when is_list(values), do: Enum.map(values, &decode_value/1)

  defp decode_value(map) when is_map(map) and not is_struct(map),
    do: Map.new(map, fn {k, v} -> {k, decode_value(v)} end)

  defp decode_value(other), do: other

  # Raw Datalog requests can still hand entity ids as integers where the query itself shows that
  # the input is an entity or a reference. Explicit `[:hosi/ref id]` input is left as it is.
  defp normalize_inputs(%{q: q, inputs: inputs} = req, meta) when is_list(inputs) do
    case Hosi.Edn.decode(q) do
      {:ok, form} ->
        sec = sections(form)
        kinds = input_kinds(sec, meta)
        ins = Enum.reject(Map.get(sec, :in, []), &(&1 == {:symbol, "$"}))

        if length(ins) == length(inputs) do
          converted =
            for {spec, input} <- Enum.zip(ins, inputs) do
              case input_kind(spec, kinds) do
                nil -> input
                {:attr, attr} -> convert_input(input, &Store.out(meta.model, attr, &1))
                :entity -> convert_input(input, &Store.id_out/1)
              end
            end

          Map.put(req, :inputs, converted)
        else
          req
        end

      _ ->
        req
    end
  end

  defp normalize_inputs(req, _meta), do: req

  defp input_kinds(sec, meta) do
    for [entity, attr, value] <- Map.get(sec, :where, []), is_atom(attr), into: %{} do
      cond do
        match?({:symbol, "?" <> _}, value) and match?(%{type: :ref}, meta.model.attrs[attr]) ->
          {:symbol, "?" <> _ = var} = value
          {var, {:attr, attr}}

        match?({:symbol, "?" <> _}, entity) ->
          {:symbol, "?" <> _ = var} = entity
          {var, :entity}

        true ->
          {nil, nil}
      end
    end
    |> Map.delete(nil)
  end

  defp input_kind({:symbol, "%"}, _kinds), do: nil
  defp input_kind({:symbol, "?" <> _ = var}, kinds), do: Map.get(kinds, var)

  defp input_kind([{:symbol, "?" <> _ = var}, {:symbol, "..."}], kinds), do: Map.get(kinds, var)
  defp input_kind(_, _), do: nil

  defp convert_input([:scalar, value], fun), do: [:scalar, fun.(value)]
  defp convert_input([:coll, values], fun), do: [:coll, fun.(values)]
  defp convert_input(other, _fun), do: other

  # hosigraph 0.3 asks every query to say how output columns are converted. Inside ecto_hosi the
  # schema makes the usual cases clear: a variable in an entity position is an entity, and one read
  # from a constant attribute is converted by that attribute. Explicit columns always win.
  defp with_columns(%{columns: _} = req), do: req

  defp with_columns(%{q: q} = req) do
    case Hosi.Edn.decode(q) do
      {:ok, form} -> Map.put(req, :columns, infer_columns(form))
      _ -> Map.put(req, :columns, [])
    end
  end

  defp infer_columns(form) do
    sec = sections(form)
    where = Map.get(sec, :where, [])

    # An entity variable is one in the first place of a pattern, whether the pattern is the full
    # `[?e :attr ?v]` or the abbreviated `[?e :attr]`; a function clause's list starts with a list,
    # so it never lands here.
    entity_vars =
      for [{:symbol, "?" <> _ = var}, attr | rest] <- where,
          is_atom(attr),
          rest == [] or length(rest) == 1,
          uniq: true,
          do: var

    attr_vars =
      for [_, attr, {:symbol, "?" <> _ = var}] <- where, is_atom(attr), into: %{}, do: {var, attr}

    items =
      case Map.get(sec, :find, []) do
        [[{:symbol, "?" <> _} | _] = items] -> items
        items -> items
      end

    for item <- items, item not in [{:symbol, "."}, {:symbol, "..."}] do
      case item do
        {:symbol, "?" <> _ = var} ->
          cond do
            var in entity_vars -> [:entity]
            attr = attr_vars[var] -> [:attr, attr]
            true -> [:raw]
          end

        _ ->
          [:raw]
      end
    end
  end

  defp sections(form) when is_map(form), do: form

  defp sections(form) do
    form
    |> Enum.reduce({nil, %{}}, fn
      k, {_, acc} when k in [:find, :in, :where, :with, :"order-by", :limit, :offset] ->
        {k, Map.put(acc, k, [])}

      x, {k, acc} ->
        {k, Map.update!(acc, k, &(&1 ++ [x]))}
    end)
    |> elem(1)
  end
end
