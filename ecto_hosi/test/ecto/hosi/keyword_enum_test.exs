defmodule Ecto.Hosi.KeywordEnumTest do
  use Ecto.Hosi.Case, async: true

  alias Ecto.Hosi.Test.{BadKeywordEnum, BadKeywordEnumName, Gate}

  defp gate!(attrs), do: %Gate{} |> Gate.changeset(attrs) |> Repo.insert!()
  defp names(query), do: query |> Repo.all() |> Enum.sort()

  describe "a hosi_keyword field that is an Ecto.Enum" do
    test "is a keyword in the schema hosigraph is opened with" do
      assert %{type: :keyword} = Ecto.Hosi.Model.build([Gate]).schema[:"gate/state"]
    end

    test "is an atom for Elixir and a keyword in the store" do
      g = gate!(%{name: "a", state: "shut"})

      assert g.state == :shut
      assert Repo.get(Gate, g.id).state == :shut
      assert facts()[{g.id, :"gate/state"}] == [:shut]
    end

    test "the schema default is written as a keyword too" do
      g = Repo.insert!(%Gate{name: "d"})
      assert facts()[{g.id, :"gate/state"}] == [:open]
      assert Repo.get(Gate, g.id).state == :open
    end

    test "update changes the keyword" do
      g = gate!(%{name: "u"})
      {:ok, g} = g |> Gate.changeset(%{state: :gone}) |> Repo.update()

      assert g.state == :gone
      assert facts()[{g.id, :"gate/state"}] == [:gone]
    end
  end

  describe "queries compare the atom the app has, or its string" do
    setup do
      for {name, state} <- [{"a", :open}, {"b", :shut}, {"c", :gone}, {"d", :open}],
          do: gate!(%{name: name, state: state})

      :ok
    end

    test "== and in with parameters" do
      state = :open
      assert names(from(g in Gate, where: g.state == ^state, select: g.name)) == ["a", "d"]

      states = [:shut, :gone]
      assert names(from(g in Gate, where: g.state in ^states, select: g.name)) == ["b", "c"]

      text = "shut"
      assert names(from(g in Gate, where: g.state == ^text, select: g.name)) == ["b"]
    end

    test "get_by and select of the field give atoms" do
      assert %Gate{name: "c", state: :gone} = Repo.get_by(Gate, state: :gone)
      assert names(from(g in Gate, select: g.state)) == [:gone, :open, :open, :shut]
    end

    test "group_by (the hybrid path) reads atoms back" do
      rows =
        from(g in Gate, group_by: g.state, select: {g.state, count(g.id)})
        |> Repo.all()
        |> Enum.sort()

      assert rows == [{:gone, 1}, {:open, 2}, {:shut, 1}]
    end

    test "update_all and insert_all" do
      assert {2, _} = Repo.update_all(from(g in Gate, where: g.state == ^:open), set: [state: :shut])
      assert names(from(g in Gate, where: g.state == ^:shut, select: g.name)) == ["a", "b", "d"]

      Repo.insert_all(Gate, [%{name: "e", state: :gone}])
      assert %Gate{state: :gone} = Repo.get_by(Gate, name: "e")
    end
  end

  test "an enum that dumps a value the keyword's list lacks is refused" do
    assert_raise ArgumentError, ~r/dumps \["c"\]/, fn -> Ecto.Hosi.Model.build([BadKeywordEnum]) end
  end

  test "an enum whose atom writes another name is refused (a query's atom is the keyword)" do
    assert_raise ArgumentError, ~r/its own name/, fn -> Ecto.Hosi.Model.build([BadKeywordEnumName]) end
  end
end
