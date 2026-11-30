defmodule Ecto.Hosi.QueryColumnsTest do
  use ExUnit.Case, async: true

  alias Ecto.Hosi.Backend

  def query_many(pid, [request]) do
    send(pid, {:query, request})
    {:ok, [[]]}
  end

  test "aggregates and :with keep one column per returned value" do
    meta = %{backend: __MODULE__, conn: self()}

    assert {:ok, []} =
             Backend.query(meta, %{
               q: "[:find (count ?e) ?n :with ?other :where [?e :name ?n] [?e :other ?other]]"
             })

    assert_receive {:query, %{columns: [[:raw], [:attr, :name]]}}

    assert {:ok, []} = Backend.query(meta, %{q: "[:find (count ?e) . :where [?e :name ?n]]"})
    assert_receive {:query, %{columns: [[:raw]]}}

    assert {:ok, []} = Backend.query(meta, %{q: "[:find [?n ...] :where [?e :name ?n]]"})
    assert_receive {:query, %{columns: [[:attr, :name]]}}
  end
end
