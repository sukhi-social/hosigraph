defmodule Ecto.Hosi.OutsideParentTest do
  use Ecto.Hosi.Case, async: true

  alias Ecto.Hosi.Test.{Mark, Outside}

  test "a belongs_to of a parent among the schemas is a reference; of one outside them, a plain value" do
    assert %{type: :ref} = Ecto.Hosi.Schema.build([User, Post])[Ecto.Hosi.Attr.attr("post", :user_id)]
    assert %{type: :long} = Ecto.Hosi.Schema.build([Post])[Ecto.Hosi.Attr.attr("post", :user_id)]
    assert %{type: :string} = Ecto.Hosi.Schema.build([Mark])[Ecto.Hosi.Attr.attr("mark", :owner_id)]
  end

  test "the key of an outside parent is written, read and matched as its own type" do
    owner = "019a0000-0000-7000-8000-000000000001"
    m = Repo.insert!(%Mark{label: "a", owner_id: owner})
    Repo.insert!(%Mark{label: "b", owner_id: "019a0000-0000-7000-8000-000000000002"})

    assert %Mark{owner_id: ^owner} = Repo.get!(Mark, m.id)
    assert [%Mark{label: "a"}] = Repo.all(from(x in Mark, where: x.owner_id == ^owner))
  end

  test "the parent can still be preloaded with a function (another Repo's lookup)" do
    owner = "019a0000-0000-7000-8000-000000000003"
    m = Repo.insert!(%Mark{label: "c", owner_id: owner})
    lookup = fn ids -> for id <- ids, do: %Outside{id: id, name: "n"} end

    assert %Mark{owner: %Outside{id: ^owner}} = Repo.preload(m, owner: lookup)
  end
end
