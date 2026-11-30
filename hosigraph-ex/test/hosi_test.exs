defmodule HosiTest do
  # No database: `open: %{}` opens nothing; the connection answers :ping and :abi, refuses the rest.
  use ExUnit.Case, async: true

  setup do
    {:ok, db} = Hosi.start_link(open: %{})
    %{db: db}
  end

  test "the header and the library agree" do
    assert Hosi.Nif.abi_version() == 2
  end

  test "ping gives back what it was given, through EDN both ways", %{db: db} do
    v = [1, "é", :k, 2.5, true, nil, %{a: [1]}]
    assert Hosi.ping(db, v) == {:ok, v}
  end

  test "abi says what it speaks", %{db: db} do
    assert {:ok, %{name: "hosi", version: 2, ops: [:ping, :abi, :write | _]}} = Hosi.abi(db)
  end

  test "what is not the contract is :protocol, with its kind", %{db: db} do
    assert {:error, {:protocol, _kind, msg}} = Hosi.request(db, :nope)
    assert is_binary(msg)
    assert {:error, {:protocol, _, _}} = Hosi.get_entities(db, [true])
  end

  test "without a database the other operations are refused as :app", %{db: db} do
    assert {:error, {:app, :"bad-argument", _}} = Hosi.stats(db)
    assert {:error, {:app, :"bad-argument", _}} = Hosi.write(db, [])
  end

  test "migration requests are encoded as the contract says", %{db: db} do
    assert {:error, {:app, :"bad-argument", _}} = Hosi.migration_status(db)
    assert {:error, {:app, :"bad-argument", _}} = Hosi.migrate_primary_ids(db)
    assert {:error, {:app, :"bad-argument", _}} = Hosi.migrate_primary_ids(db, ["u1"])
    assert {:error, {:protocol, _, _}} = Hosi.migrate_primary_ids(db, [1])
  end

  test "highest is read as the contract says: a limit that is not a number is :protocol, a place that is not the shape too, one that is reaches the library", %{db: db} do
    assert {:error, {:protocol, _, _}} = Hosi.highest(db, :"note/at", "20")
    assert {:error, {:protocol, _, _}} = Hosi.highest(db, :"note/at", 20, after: %{val: 1})
    assert {:error, {:app, :"bad-argument", _}} = Hosi.highest(db, :"note/at", 20, after: %{val: 1, id: "u2"})
  end

  test "highest_in is read as the contract says: keys that are not a list, or a limit that is not a number, are :protocol; a call that is well formed reaches the library", %{db: db} do
    assert {:error, {:protocol, _, _}} = Hosi.highest_in(db, :"note/by+at", "a", 20)
    assert {:error, {:protocol, _, _}} = Hosi.highest_in(db, :"note/by+at", ["a"], "20")
    assert {:error, {:app, :"bad-argument", _}} = Hosi.highest_in(db, :"note/by+at", ["a"], 20)
    assert {:error, {:app, :"bad-argument", _}} = Hosi.highest_in(db, :"note/by+at", ["a"], 20, after: %{key: "a", val: 1, id: "u2"})
  end

  test "read helpers send the argument shapes the library expects", %{db: db} do
    assert {:error, {:app, :"bad-argument", _}} = Hosi.index_page(db, {:attribute, :"note/at"}, 20)

    assert {:error, {:app, :"bad-argument", _}} =
             Hosi.index_page(db, {:keys, :"note/by+at", ["a"]}, 20, after: %{val: 1, id: "u2"})

    assert {:error, {:protocol, _, _}} =
             Hosi.index_page(db, {:keys, :"note/by+at", "a"}, 20)

    assert {:error, {:app, :"bad-argument", _}} = Hosi.query(db, "[:find ?e :where [?e :note/at ?at]]")
    assert {:error, {:app, :"bad-argument", _}} = Hosi.query_cells(db, "[:find (pull ?e [:note/at]) :where [?e :note/at ?at]]")
  end

  test "write takes when: conditions; a condition that is not the shape is :protocol, one that is reaches the library", %{db: db} do
    # (no database here: a request of the right shape is refused as :app, and that is how we know it got there)
    assert {:error, {:protocol, _, _}} = Hosi.write(db, [[:create, "u1", :a, 2]], when: [[:equals, "u1", :a, 2]])
    assert {:error, {:protocol, _, _}} = Hosi.write(db, [[:create, "u1", :a, 2]], when: [[:holds, [:tmp, 1], :a, 2]])
    assert {:error, {:app, :"bad-argument", _}} =
             Hosi.write(db, [[:create, "u1", :a, 2]], when: [[:holds, "u1", :a, 2], [:lacks, "u1", :b, 3], [:unset, "u1", :c]])
  end

  test "erase, clean and freeze: a request that is not the shape is :protocol, one that is reaches the library", %{db: db} do
    # (no database here: a request of the right shape is refused as :app)
    assert {:error, {:protocol, _, _}} = Hosi.erase(db, [[:everything]])
    assert {:error, {:protocol, _, _}} = Hosi.erase(db, [[:ids, "x"]])
    assert {:error, {:app, :"bad-argument", _}} =
             Hosi.erase(db, [[:ids, ["u1", "u2"]], [:span, "u1", "u9"], [:between, 0, 10], [:"owned-by", [:a], ["u3"]], [:"owned-by-between", [:a], ["u3"], 0, 10]])
    assert {:error, {:app, :"bad-argument", _}} = Hosi.clean(db)
    assert {:error, {:app, :"bad-argument", _}} = Hosi.clean(db, max_chunks: 2)
    assert {:error, {:protocol, _, _}} = Hosi.clean(db, max_chunks: "two")
    assert {:error, {:app, :"bad-argument", _}} = Hosi.freeze(db)
    assert {:error, {:app, :"bad-argument", _}} = Hosi.freeze(db, max_units: 1)
  end

  test "write, write_many, erase and clean wait as long as timeout: says", %{db: db} do
    :sys.suspend(db)

    for call <- [
          fn -> Hosi.write(db, [], timeout: 50) end,
          fn -> Hosi.write_many(db, [], timeout: 50) end,
          fn -> Hosi.erase(db, [], timeout: 50) end,
          fn -> Hosi.clean(db, timeout: 50) end
        ] do
      assert {:timeout, _} = catch_exit(call.())
    end

    :sys.resume(db)
  end

  test "a write can wait longer than the 5 second default", %{db: db} do
    :sys.suspend(db)

    spawn(fn ->
      Process.sleep(5_500)
      :sys.resume(db)
    end)

    # (no database here: being refused as :app is how we know the answer was waited for)
    assert {:error, {:app, :"bad-argument", _}} = Hosi.write(db, [], timeout: 20_000)
  end

  test "an address that is not the shape is said at the first request" do
    {:ok, db} = Hosi.start_link(open: %{dir: 5})
    assert {:error, {:protocol, :"bad-open", msg}} = Hosi.ping(db)
    assert msg =~ ":dir"
    Hosi.stop(db)
  end

  test "many at once are each answered once, to their own caller", %{db: db} do
    results =
      1..500
      |> Task.async_stream(fn i -> {i, Hosi.ping(db, i)} end, max_concurrency: 50, ordered: false)
      |> Enum.map(fn {:ok, r} -> r end)

    assert length(results) == 500
    assert Enum.all?(results, fn {i, r} -> r == {:ok, i} end)
  end

  test "stop closes; a later request finds no process", %{db: db} do
    assert :ok = Hosi.stop(db)
    assert catch_exit(Hosi.ping(db)) |> elem(0) == :noproc
  end

  test "stop answers what is still waiting", %{db: db} do
    parent = self()

    callers =
      for i <- 1..50 do
        spawn_link(fn -> send(parent, {:done, i, catch_exit_or_value(fn -> Hosi.ping(db, i) end)}) end)
      end

    Hosi.stop(db)
    # every caller got an answer or saw the process go; none is left hanging
    for i <- 1..length(callers) do
      assert_receive {:done, ^i, _}, 5_000
    end
  end

  defp catch_exit_or_value(f) do
    try do
      f.()
    catch
      :exit, why -> {:exit, why}
    end
  end

  test "a process killed with its connection does not leave the library with a dangling callback" do
    for _ <- 1..20 do
      {:ok, db} = Hosi.start_link(open: %{})
      Process.unlink(db)
      for i <- 1..20, do: spawn(fn -> catch_exit_or_value(fn -> Hosi.ping(db, i) end) end)
      Process.exit(db, :kill)
    end

    # the library lives on: a fresh connection still answers
    {:ok, db} = Hosi.start_link(open: %{})
    assert Hosi.ping(db, :still) == {:ok, :still}
    Hosi.stop(db)
  end
end
