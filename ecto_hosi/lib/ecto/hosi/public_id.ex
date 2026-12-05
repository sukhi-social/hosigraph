defmodule Ecto.Hosi.PublicId do
  @moduledoc false
  # The public primary ids ecto_hosi chooses for hosigraph. Inside the adapter they are positive
  # integers; on hosigraph's ABI they are strings. They are host ids, not hosigraph's internal
  # HosiId: the adapter never sees the internal numeric entity id.
  #
  # Two kinds, chosen by the Repo's `ids:`:
  #
  #   * `:integer` (the default): time-ordered integers below 2^63, decimal strings on the ABI.
  #   * `:uuidv7`: UUIDv7 (RFC 9562), held as the 128-bit integer they are, UUID text on the ABI.
  #
  # The integer says which it is: a UUIDv7 is at least 2^80 (its first 48 bits are the time), an
  # id of the first kind is below 2^63. So `wire/1` and `read/1` need no setting, and a world can
  # hold both.

  import Bitwise

  @attr :"ecto-hosi/id"

  # from here up an id is a UUID: written as UUID text
  @uuid_floor 1 <<< 64
  @uuid_ceiling 1 <<< 128

  def attr, do: @attr

  @doc "A new id of the kind the Repo says (`:integer` or `:uuidv7`)."
  def new(kind \\ :integer)

  def new(:integer) do
    counter(__MODULE__)
    |> bump(System.system_time(:nanosecond))
  end

  # RFC 9562 §6.2, method 1: the 12 bits after the version count within one millisecond, so the
  # ids one BEAM makes go up; the last 62 bits are random, so two BEAMs do not meet.
  def new(:uuidv7) do
    stamp = counter({__MODULE__, :uuidv7}) |> bump(System.system_time(:millisecond) <<< 12)
    ms = stamp >>> 12
    count = stamp &&& 0xFFF
    <<random::62, _::2>> = :crypto.strong_rand_bytes(8)

    ms <<< 80 ||| 7 <<< 76 ||| count <<< 64 ||| 2 <<< 62 ||| random
  end

  def wire(id) when is_integer(id) and id >= @uuid_floor and id < @uuid_ceiling, do: uuid_text(id)
  def wire(id) when is_integer(id) and id > 1, do: Integer.to_string(id)

  def read(id) when is_integer(id), do: {:ok, id}

  def read(text) when is_binary(text) do
    case Integer.parse(text) do
      {n, ""} when n > 1 ->
        {:ok, n}

      _ ->
        case uuid_integer(text) do
          {:ok, n} when n >= @uuid_floor -> {:ok, n}
          _ -> :error
        end
    end
  end

  def read!(text) do
    case read(text) do
      {:ok, n} ->
        n

      :error ->
        raise ArgumentError,
              "hosigraph answered a public id that is not one of ecto_hosi's: #{inspect(text)}"
    end
  end

  @doc "The UUID text of a 128-bit integer, in lower case."
  def uuid_text(n) when is_integer(n) and n >= 0 and n < @uuid_ceiling do
    hex = n |> Integer.to_string(16) |> String.downcase() |> String.pad_leading(32, "0")
    <<a::binary-8, b::binary-4, c::binary-4, d::binary-4, e::binary-12>> = hex
    Enum.join([a, b, c, d, e], "-")
  end

  @doc "`{:ok, n}`, the 128-bit integer of a UUID text (either case), or `:error`."
  def uuid_integer(
        <<a::binary-8, ?-, b::binary-4, ?-, c::binary-4, ?-, d::binary-4, ?-, e::binary-12>>
      ) do
    hex = a <> b <> c <> d <> e

    if hex =~ ~r/\A[0-9a-fA-F]{32}\z/,
      do: {:ok, String.to_integer(hex, 16)},
      else: :error
  end

  def uuid_integer(_), do: :error

  defp counter(key) do
    case :persistent_term.get(key, nil) do
      nil ->
        ref = :atomics.new(1, signed: true)
        :persistent_term.put(key, ref)
        ref

      ref ->
        ref
    end
  end

  defp bump(ref, now) do
    current = :atomics.get(ref, 1)
    next = max(now, current + 1)

    case :atomics.compare_exchange(ref, 1, current, next) do
      :ok -> next
      _ -> bump(ref, now)
    end
  end
end
