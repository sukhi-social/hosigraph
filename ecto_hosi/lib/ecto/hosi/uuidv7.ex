defmodule Ecto.Hosi.UUIDv7 do
  @moduledoc """
  An id that the app sees as UUID text, for a Repo with `ids: :uuidv7`.

      @primary_key {:id, Ecto.Hosi.UUIDv7, read_after_writes: true}
      schema "note" do
        field :author_id, Ecto.Hosi.UUIDv7      # a reference, the same
      end

  The Repo holds the 128-bit integer of the UUID (an id is `:id` to the adapter); the app sees
  `"0190a1b2-…"`, in lower case, as `Ecto.UUID` and PostgreSQL's `uuid` give it. So a row of
  PostgreSQL and a record of hosigraph can have one id.

  The adapter makes a UUIDv7 for a new record. An insert may give its own (a UUID made
  elsewhere, as PostgreSQL's `uuidv7()`); one that is taken is refused.
  """

  use Ecto.Type

  alias Ecto.Hosi.PublicId

  @impl true
  def type, do: :id

  @impl true
  def cast(text) when is_binary(text) do
    case v7(text) do
      {:ok, n} -> {:ok, PublicId.uuid_text(n)}
      :error -> :error
    end
  end

  def cast(_), do: :error

  @impl true
  def load(n) when is_integer(n) and n >= 0, do: {:ok, PublicId.uuid_text(n)}
  def load(_), do: :error

  @impl true
  def dump(text) when is_binary(text), do: v7(text)
  def dump(_), do: :error

  # only a UUIDv7 (version 7, variant 10): another UUID, or a small number written as one, would
  # land among the integer ids of the first kind
  defp v7(text) do
    with {:ok, n} <- PublicId.uuid_integer(text),
         <<_::48, 7::4, _::12, 2::2, _::62>> <- <<n::128>> do
      {:ok, n}
    else
      _ -> :error
    end
  end
end
