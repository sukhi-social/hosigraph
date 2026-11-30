defmodule Ecto.Hosi.PublicId do
  @moduledoc false
  # The public primary ids ecto_hosi chooses for hosigraph. They are positive, time-ordered
  # integers inside the adapter and decimal strings on hosigraph's ABI. They are host ids, not
  # hosigraph's internal HosiId: the adapter never sees the internal numeric entity id.

  @attr :"ecto-hosi/id"

  def attr, do: @attr

  def new do
    counter()
    |> bump(System.system_time(:nanosecond))
  end

  def wire(id) when is_integer(id) and id > 1, do: Integer.to_string(id)

  def read(id) when is_integer(id), do: {:ok, id}

  def read(text) when is_binary(text) do
    case Integer.parse(text) do
      {n, ""} when n > 1 -> {:ok, n}
      _ -> :error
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

  defp counter do
    case :persistent_term.get(__MODULE__, nil) do
      nil ->
        ref = :atomics.new(1, signed: true)
        :persistent_term.put(__MODULE__, ref)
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
