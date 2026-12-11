defmodule Ecto.Hosi.StartTest do
  # A Repo whose database cannot be opened does not start, and says why.
  use ExUnit.Case, async: true

  import ExUnit.CaptureLog

  alias Ecto.Hosi.Test.Repo

  defp start(opts) do
    Process.flag(:trap_exit, true)
    n = System.unique_integer([:positive])
    dir = Path.join(System.tmp_dir!(), "ecto_hosi_start_#{n}")
    on_exit(fn -> File.rm_rf(dir) end)
    name = :"ecto_hosi_start_#{n}"
    Repo.start_link(Keyword.merge([name: name, conn_name: :"#{name}_conn", dir: dir], opts))
  end

  test "a database that cannot be opened fails the start, with the reason" do
    log =
      capture_log(fn ->
        assert {:error, reason} = start(hosi: Ecto.Hosi.Test.NoOpen)
        assert inspect(reason) =~ "no Datalevin jar"
      end)

    assert log =~ "hosigraph did not open"
    assert log =~ "no Datalevin jar"
  end

  describe "closing" do
    alias Ecto.Hosi.Test.SlowClose

    # a Repo whose connection takes `ms` to close; returns the Repo's supervisor and the connection
    defp start_closing(ms, opts) do
      conn = :"ecto_hosi_close_#{System.unique_integer([:positive])}"
      SlowClose.close(conn, ms, self())
      {:ok, sup} = start([hosi: SlowClose, conn_name: conn] ++ opts)
      {sup, conn}
    end

    test "the Repo waits a minute for hosigraph to close" do
      {sup, conn} = start_closing(0, [])
      assert {:ok, %{shutdown: 60_000}} = :supervisor.get_childspec(sup, conn)
    end

    test "a close is waited for, not cut short" do
      {sup, conn} = start_closing(300, shutdown: 2_000)
      Supervisor.stop(sup, :normal, :infinity)
      assert_received {:closed, ^conn}
    end

    test "`:shutdown` bounds the wait" do
      {sup, conn} = start_closing(1_000, shutdown: 50)
      Supervisor.stop(sup, :normal, :infinity)
      refute_receive {:closed, ^conn}, 1_500
    end
  end

  @tag :real_only
  test "a wrong jar path fails the start" do
    java = System.get_env("HOSI_JAVA", "java")

    capture_log(fn ->
      assert {:error, reason} = start(khana: [jvm: "/nonexistent.jar", java: java])
      assert inspect(reason) =~ "/nonexistent.jar"
    end)
  end
end
