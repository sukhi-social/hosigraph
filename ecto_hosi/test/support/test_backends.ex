defmodule Ecto.Hosi.Test.Slow do
  @moduledoc false
  # The tests' backend (the stand-in, or `Hosi`) with writes that take a while: after `Slow.by(ms)`,
  # a write of the calling process reaches the connection only after `ms`.

  def by(ms), do: Process.put(__MODULE__, ms)

  defp real, do: Application.fetch_env!(:ecto_hosi, Ecto.Hosi.Test.Repo)[:hosi]

  def start_link(opts), do: real().start_link(opts)
  def public_ids?, do: real() == Hosi

  # After `Slow.refuse(fun)`, a call of the calling process whose query texts `fun` takes is
  # refused, as an engine refuses Datalog it does not know. `Slow.asked()`: the query texts of each
  # call of the calling process, the first call first.
  def refuse(fun), do: Process.put({__MODULE__, :refuse}, fun)
  def asked, do: {__MODULE__, :asked} |> Process.get([]) |> Enum.reverse()

  # the first query of a real engine may take longer than `Hosi`'s own 5 seconds
  def query_many(conn, queries) do
    texts = Enum.map(queries, & &1.q)
    Process.put({__MODULE__, :asked}, [texts | Process.get({__MODULE__, :asked}, [])])
    refused? = Process.get({__MODULE__, :refuse}, fn _ -> false end).(texts)

    case real() do
      _ when refused? -> {:error, {:app, :refused, "refused"}}
      Hosi -> Hosi.request(conn, :"query-many", %{queries: queries}, 120_000)
      other -> other.query_many(conn, queries)
    end
  end

  def get_entities(conn, ids), do: real().get_entities(conn, ids)
  def history(conn, id), do: real().history(conn, id)
  def write(conn, ops, opts \\ []), do: slowly(conn, fn -> real().write(conn, ops, opts) end)
  def erase(conn, erasures, opts \\ []), do: slowly(conn, fn -> real().erase(conn, erasures, opts) end)
  def clean(conn, opts \\ []), do: slowly(conn, fn -> real().clean(conn, opts) end)

  defp slowly(conn, fun) do
    case Process.get(__MODULE__) do
      nil ->
        fun.()

      ms ->
        :ok = :sys.suspend(conn)

        spawn(fn ->
          Process.sleep(ms)
          :sys.resume(conn)
        end)

        fun.()
    end
  end
end

defmodule Ecto.Hosi.Test.NoOpen do
  @moduledoc false
  # A backend whose database cannot be opened: it starts, and answers every query with the failure,
  # as `Hosi` does.

  def start_link(opts), do: Ecto.Hosi.Fake.start_link(opts)

  def query_many(_conn, _queries),
    do: {:error, {:app, :"backend-missing", "KhanaDatalevinJvm: no Datalevin jar at \"/nonexistent.jar\""}}
end

defmodule Ecto.Hosi.Test.Unnamed do
  @moduledoc false
  # The tests' backend, with one more record in every answer whose entity column cannot be named:
  # what a query sees while an erase has taken a record's public id and hosigraph's index still
  # holds it.

  defp real, do: Application.fetch_env!(:ecto_hosi, Ecto.Hosi.Test.Repo)[:hosi]

  def start_link(opts), do: real().start_link(opts)
  def public_ids?, do: real() == Hosi

  def query_many(conn, queries) do
    with {:ok, answers} <- Ecto.Hosi.Test.Slow.query_many(conn, queries) do
      {:ok, Enum.zip_with(queries, answers, &with_unnamed/2)}
    end
  end

  defp with_unnamed(%{columns: columns}, rows) do
    if [:entity] in columns,
      do: rows ++ [Enum.map(columns, fn _ -> [:"hosi/unresolved"] end)],
      else: rows
  end

  defp with_unnamed(_query, rows), do: rows

  def get_entities(conn, ids), do: real().get_entities(conn, ids)
  def history(conn, id), do: real().history(conn, id)
  def write(conn, ops, opts \\ []), do: real().write(conn, ops, opts)
  def erase(conn, erasures, opts \\ []), do: real().erase(conn, erasures, opts)
end

defmodule Ecto.Hosi.Test.SlowClose do
  @moduledoc false
  # A backend that takes a while to close, as hosigraph does after a large write: `close(name, ms,
  # pid)` before the Repo starts, and the connection called `name` takes `ms` to close, then sends
  # `{:closed, name}` to `pid`. It answers every query with no rows.
  use GenServer

  def close(name, ms, pid), do: :persistent_term.put({__MODULE__, name}, {ms, pid})

  def start_link(opts), do: GenServer.start_link(__MODULE__, opts[:name], name: opts[:name])
  def query_many(_conn, queries), do: {:ok, Enum.map(queries, fn _ -> [] end)}

  @impl true
  def init(name) do
    Process.flag(:trap_exit, true)
    {:ok, name}
  end

  @impl true
  def terminate(_reason, name) do
    {ms, pid} = :persistent_term.get({__MODULE__, name})
    Process.sleep(ms)
    send(pid, {:closed, name})
  end
end
