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
    case PublicId.uuid_integer(text) do
      {:ok, n} -> {:ok, PublicId.uuid_text(n)}
      :error -> :error
    end
  end

  def cast(_), do: :error

  @impl true
  def load(n) when is_integer(n) and n >= 0, do: {:ok, PublicId.uuid_text(n)}
  def load(_), do: :error

  @impl true
  def dump(text) when is_binary(text) do
    case PublicId.uuid_integer(text) do
      {:ok, n} -> {:ok, n}
      :error -> :error
    end
  end

  def dump(_), do: :error
end
