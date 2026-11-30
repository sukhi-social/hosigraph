defmodule Ecto.Hosi.EngineRefusalsTest do
  # Both engines refuse the same operations. ABI 2 reports some bad entity-id shapes at the protocol edge, while the in-memory stand-in reports them as application errors; an erased public id is also indistinguishable from an unknown one.
  use Ecto.Hosi.Case, async: true

  setup do
    start_repo(schemas: Ecto.Hosi.Test.Social.schemas())
    :ok
  end

  defp backend, do: Application.fetch_env!(:ecto_hosi, Ecto.Hosi.Test.Repo)[:hosi]
  defp write(ops, opts \\ []), do: backend().write(conn(), ops, opts)

  defp conn, do: Ecto.Hosi.Case.conn()

  defp new! do
    public = Integer.to_string(System.unique_integer([:positive]))

    {:ok, %{temps: [[1, id]]}} =
      write([
        [:create, [:tmp, 1], :"ecto-hosi/id", public],
        [:create, [:tmp, 1], :content, "x"]
      ])

    id
  end

  # ABI 2 refuses an integer id at the protocol edge; the in-memory stand-in sees it as a bad entity id.
  defp assert_bad_integer_id(answer) do
    if backend() == Hosi do
      assert {:error, {:protocol, :"bad-args", _}} = answer
    else
      assert {:error, {:app, :"bad-argument", _}} = answer
    end
  end

  test "writes" do
    id = new!()

    assert {:error, {:app, :"bad-argument", "write: no operations"}} = write([])
    bad_write = write([[:create, 1, :content, "y"]])
    assert_bad_integer_id(bad_write)

    if backend() != Hosi do
      assert {:error, {:app, :"bad-argument", message}} = bad_write
      assert message =~ "not a valid entity id"
    end

    assert_bad_integer_id(write([[:create, id, :content, "y"]], when: [[:unset, 1, :content]]))

    assert {:error, {:app, :"write-rejected", _}} =
             write([[:create, id, :"ap/published", "yesterday"]])

    assert {:error, {:app, :"write-rejected", _}} = write([[:create, id, :"ap/uuid", "no"]])

    assert {:ok, _} = write([[:create, id, :"ap/uri", "u:1"]])

    assert {:error, {:app, unique_kind, message}} =
             write([[:create, new!(), :"ap/uri", "u:1"]])

    assert unique_kind in [:"write-rejected", :"unique-violation"]
    assert message =~ "unique"

    # a tuple is the khana's own
    tuple = :"hosi/ap.attributed-to+ap.published"
    assert {:error, {_, _, _}} = write([[:create, id, tuple, 1]])

    backend().erase(conn(), [[:ids, [id]]], [])
    again = write([[:create, id, :content, "again"]])

    if backend() == Hosi do
      # A public id cannot name an erased entity without undoing the erasure.
      assert {:error, {:app, :"write-rejected", message}} = again
      assert message =~ "no entity has"
    else
      assert {:error, {:app, :"bad-argument", message}} = again
      assert message =~ "was erased"
    end

    assert {:ok, [%{} = gone]} = backend().get_entities(conn(), [id])
    assert gone == %{}
  end

  test "highest, highest_in and erase" do
    id = new!()
    refused = fn answer -> assert {:error, {:app, :"bad-argument", _}} = answer end

    refused.(backend().highest(conn(), :"ap/published", 0, []))
    refused.(backend().highest(conn(), :undeclared_here, 1, []))
    refused.(backend().highest(conn(), :"hosi/ap.attributed-to+ap.published", 1, []))
    refused.(backend().highest(conn(), :"ap/published", 1, after: %{val: "x", id: id}))
    refused.(backend().highest_in(conn(), :"ap/published", [id], 1, []))
    refused.(backend().highest_in(conn(), :"hosi/ap.attributed-to+ap.published", ["x"], 1, []))
    assert_bad_integer_id(backend().erase(conn(), [[:ids, [1]]], []))
    assert {:ok, []} = backend().highest(conn(), :"ap/published", 1, [])
  end
end
