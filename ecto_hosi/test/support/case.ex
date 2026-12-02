defmodule Ecto.Hosi.Case do
  @moduledoc false
  use ExUnit.CaseTemplate

  # Every test starts its own Repo (a dynamic one, with its own directory and connection), so the test
  # modules can run async (`use Ecto.Hosi.Case, async: true`): starting a real hosigraph costs about a second and a half, and that is most of
  # the time of a real run.
  using do
    quote do
      import Ecto.Query
      import Ecto.Hosi.Case, only: [facts: 0, start_repo: 1, direct_write: 1]
      alias Ecto.Hosi.Test.{Doc, Follow, Post, Repo, Rules, User}
      alias Ecto.Hosi.Fake
    end
  end

  setup do
    start_repo()
    :ok
  end

  @doc "Start a Repo of this test's own (`opts` over the test config) and make it the current one."
  def start_repo(opts \\ []) do
    n = System.unique_integer([:positive])
    dir = Path.join(System.tmp_dir!(), "ecto_hosi_#{n}")
    name = :"ecto_hosi_test_repo_#{n}"
    File.rm_rf!(dir)
    on_exit(fn -> File.rm_rf(dir) end)

    start_supervised!(
      {Ecto.Hosi.Test.Repo, [name: name, conn_name: conn_name(name), dir: dir] ++ opts},
      id: name
    )

    Ecto.Hosi.Test.Repo.put_dynamic_repo(name)
    name
  end

  defp conn_name(name), do: :"#{name}_conn"

  @doc "The connection (what `Fake.dump/1` takes) of the Repo this test started."
  def conn, do: conn_name(Ecto.Hosi.Test.Repo.get_dynamic_repo())

  @doc "A write that goes past the adapter, as another program (or `Hosi.write`) would make it."
  def direct_write(ops) do
    backend = Application.get_env(:ecto_hosi, Ecto.Hosi.Test.Repo)[:hosi]
    model = Ecto.Adapter.lookup_meta(Ecto.Hosi.Test.Repo.get_dynamic_repo()).model

    ops =
      if backend == Hosi do
        Enum.map(ops, fn
          [kind, id, attr, value] when kind in [:create, :delete] and is_integer(id) ->
            [kind, Ecto.Hosi.PublicId.wire(id), attr, direct_value(model, attr, value)]

          other ->
            other
        end)
      else
        ops
      end

    {:ok, report} = backend.write(conn(), ops, [])
    report
  end

  defp direct_value(model, attr, id) when is_integer(id) do
    if match?(%{type: :ref}, model.attrs[attr]),
      do: [:ref, Ecto.Hosi.PublicId.wire(id)],
      else: id
  end

  defp direct_value(_model, _attr, value), do: value

  @doc "All facts, as `%{{id, attr} => values}`: from the stand-in, or from a real hosigraph."
  def facts do
    case Application.get_env(:ecto_hosi, Ecto.Hosi.Test.Repo)[:hosi] do
      Ecto.Hosi.Fake ->
        Ecto.Hosi.Fake.dump(conn()).facts

      _real ->
        # hosigraph 0.3 converts references by the attribute they came from. One query per
        # attribute keeps that information; a dynamic `[?e ?a ?v]` row cannot provide it.
        model = Ecto.Adapter.lookup_meta(Ecto.Hosi.Test.Repo.get_dynamic_repo()).model

        attrs = for {attr, spec} <- Enum.sort(model.attrs), spec.tuple == nil, do: attr

        queries =
          for attr <- attrs do
            %{
              q: "[:find ?e ?v :where [?e #{Ecto.Hosi.Model.kw(attr)} ?v]]",
              inputs: [],
              columns: [[:entity], [:attr, attr]]
            }
          end

        {:ok, answers} = Hosi.query_many(conn(), queries)

        for {attr, rows} <- Enum.zip(attrs, answers), [e, v] <- rows do
          {{wire_id(e), attr}, wire_value(v)}
        end
        |> Enum.group_by(&elem(&1, 0), &elem(&1, 1))
    end
  end

  defp wire_id([:"hosi/ref", id]) when is_binary(id), do: Ecto.Hosi.PublicId.read!(id)
  defp wire_id(id), do: id

  defp wire_value([:"hosi/ref", id]) when is_binary(id), do: Ecto.Hosi.PublicId.read!(id)
  defp wire_value(values) when is_list(values), do: Enum.map(values, &wire_value/1)
  defp wire_value(other), do: other
end
