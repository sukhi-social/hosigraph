defmodule Ecto.Hosi.LegacyReplayTest do
  use ExUnit.Case, async: true

  @tag :real_only
  test "Repo open options reach the ABI during legacy recovery" do
    fixture = Path.expand("../../../../hosigraph-abi/test/fixtures/legacy-rc2", __DIR__)
    dir = Path.join(System.tmp_dir!(), "hosi-legacy-#{System.unique_integer([:positive])}")
    on_exit(fn -> File.rm_rf!(dir) end)
    File.cp_r!(fixture, dir)

    schema = %{
      :"legacy/id" => %{type: :string, unique: :value},
      :"legacy/d" => %{type: :double},
      :"legacy/l" => %{type: :long},
      :"legacy/k" => %{type: :keyword}
    }

    khana = Application.fetch_env!(:ecto_hosi, Ecto.Hosi.Test.Repo)[:khana]

    open =
      Ecto.Hosi.Config.open(
        [dir: dir, khana: khana, open: %{schema: schema, config: %{:"legacy-replay" => true}}],
        %{schema: %{}}
      )

    conn = start_supervised!({Hosi, [open: open]})

    case khana do
      # khana-rkt does not replay the coercions of a pre-rc.2 world: it says so, and how to recover it,
      # and cuts nothing from the log
      [racket: _] ->
        assert {:error, {:app, :"schema-refused", message}} =
                 Hosi.request(conn, :verify, nil, 120_000)

        assert message =~ "recover it with a Datalevin backend"

      _ ->
        assert {:ok, []} = Hosi.request(conn, :verify, nil, 120_000)
        assert {:ok, nil} = Hosi.request(conn, :"rebuild-khana", nil, 120_000)
        assert {:ok, []} = Hosi.request(conn, :verify, nil, 120_000)
    end
  end
end
