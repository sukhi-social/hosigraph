defmodule Ecto.Hosi.UnnamedTest do
  # While an erase runs, a query may still find a record whose public id is already gone. That
  # record is being erased: reads leave it out.
  use Ecto.Hosi.Case, async: true

  alias Ecto.Hosi.Test.{Follow, Unnamed}

  setup do
    start_repo(hosi: Unnamed)
    :ok
  end

  test "a query leaves out a record whose id is gone" do
    Repo.insert!(%Follow{from: 1, to: 2})

    assert Repo.all(from(f in Follow, select: f.to)) == [2]
    assert Repo.aggregate(Follow, :count) == 1
  end
end
