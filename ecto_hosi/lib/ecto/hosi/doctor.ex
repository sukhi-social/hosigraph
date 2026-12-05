defmodule Ecto.Hosi.Doctor do
  @moduledoc false
  # What `mix hosi.doctor` looks at: that the pieces a Repo needs are there, found by looking and
  # without opening the database. Each check is `{:ok | :fail | :warn, what, detail}`.

  alias Ecto.Hosi.{Config, Model}

  @java 21

  def checks(config) do
    [views(config)] ++ engine(config) ++ [directory(config), lock(config)]
  end

  defp views(config) do
    case Keyword.get(config, :schemas, []) do
      [] ->
        {:warn, "views",
         "the Repo has no :schemas, so nothing can be read or written through Ecto"}

      schemas ->
        model = Model.build(schemas)
        {:ok, "views", "#{map_size(model.views)} view(s), #{map_size(model.attrs)} attribute(s)"}
    end
  rescue
    e in [ArgumentError, UndefinedFunctionError] -> {:fail, "views", Exception.message(e)}
  end

  # libhosi and Datalevin: not asked of a Repo that talks to a stand-in
  defp engine(config) do
    case Keyword.get(config, :hosi, Hosi) do
      Hosi ->
        [libhosi() | datalevin(config)]

      other ->
        [
          {:warn, "libhosi",
           "the Repo uses hosi: #{inspect(other)}, so libhosi and Datalevin are not looked at"}
        ]
    end
  end

  def libhosi do
    path = Path.join(to_string(:code.priv_dir(:hosi)), "hosi_nif.so")

    case Code.ensure_loaded(Hosi.Nif) do
      {:module, nif} ->
        {:ok, "libhosi", "loaded, ABI #{inspect(nif.abi_version())} (#{path})"}

      {:error, reason} ->
        why =
          if File.exists?(path),
            do:
              "#{path} is there but does not load (#{reason}): build it again (mix deps.compile hosi --force)",
            else:
              "#{path} is missing: see hosigraph-ex's README, \"Getting libhosi\" (HOSI_BUILD, HOSI_LIB_DIR)"

        {:fail, "libhosi", why}
    end
  catch
    _kind, reason -> {:fail, "libhosi", "cannot be asked: #{inspect(reason)}"}
  end

  # the khana hosigraph would be given
  defp datalevin(config) do
    case khana(config) do
      [:jvm, java, jar] ->
        [java(java), jar(jar)]

      [:"dtlv-repl", dtlv] ->
        [executable("dtlv", dtlv)]

      [:racket, bundle] ->
        [racket(bundle)]

      nil ->
        [java("java"), jar("datalevin-standalone.jar")]

      other ->
        [{:fail, "Datalevin", "khana #{inspect(other)} is not one hosigraph knows"}]
    end
  rescue
    e in ArgumentError -> [{:fail, "Datalevin", Exception.message(e)}]
  end

  # as the Repo would take it: khana: and open: %{config: %{khana: ...}} that differ are refused at start, so here too
  # (a nested khana: that is there counts, nil too, as it does for Config.open)
  defp khana(config) do
    nested =
      config
      |> Keyword.get(:open, %{})
      |> Map.new()
      |> Map.get(:config, %{})
      |> Map.new()
      |> Map.fetch(:khana)

    case {Config.khana(config), nested} do
      {nil, {:ok, nested}} ->
        nested

      {nil, :error} ->
        nil

      {short, :error} ->
        short

      {same, {:ok, same}} ->
        same

      {short, {:ok, nested}} ->
        raise ArgumentError,
              "the Repo says where \"now\" is kept twice: khana: (#{inspect(short)}) and open: %{config: %{khana: " <>
                "#{inspect(nested)}}} do not agree. Keep one of them"
    end
  end

  defp find(exe) do
    if String.contains?(exe, "/") do
      case File.stat(exe) do
        {:ok, %{type: :regular, mode: mode}} -> if Bitwise.band(mode, 0o111) != 0, do: exe
        _ -> nil
      end
    else
      System.find_executable(exe)
    end
  end

  defp executable(what, exe) do
    case find(exe) do
      nil -> {:fail, what, "no executable at #{inspect(exe)}"}
      path -> {:ok, what, path}
    end
  end

  defp java(java) do
    case find(java) do
      nil ->
        {:fail, "java",
         "no executable at #{inspect(java)}: install JDK #{@java} or newer, or say where: khana: [jvm: jar, java: path]"}

      path ->
        {out, status} = System.cmd(path, ["-version"], stderr_to_stdout: true)

        case Regex.run(~r/version "(\d+)/, out) do
          [_, major] when status == 0 ->
            if String.to_integer(major) >= @java,
              do: {:ok, "java", "#{path} (#{major})"},
              else: {:fail, "java", "#{path} is Java #{major}; Datalevin needs #{@java} or newer"}

          _ ->
            {:warn, "java", "#{path} did not say its version"}
        end
    end
  end

  # what khana-rkt's bundle must hold (khana-rkt/scripts/bundle-racket.sh); whether libhosi has Racket
  # in it is only known when it opens (:backend-missing)
  defp racket(bundle) do
    wanted = [
      "boot/petite.boot",
      "boot/scheme.boot",
      "boot/racket.boot",
      "collects",
      "khana-rkt/khana/embed.rkt"
    ]

    case Enum.reject(wanted, &File.exists?(Path.join(bundle, &1))) do
      # only that the files are there: Racket is booted once per BEAM, with the bundle of the first Repo that opens,
      # so every Repo with racket: must name the same one (another is refused when it opens)
      [] ->
        {:ok, "Racket bundle",
         "#{Path.expand(bundle)} (its files; one Racket per BEAM: every Repo with racket: must name this bundle)"}

      missing ->
        {:fail, "Racket bundle",
         "#{inspect(bundle)} has no #{Enum.join(missing, ", ")}: make it with khana-rkt/scripts/bundle-racket.sh"}
    end
  end

  defp jar(jar) do
    if File.regular?(jar),
      do: {:ok, "Datalevin jar", Path.expand(jar)},
      else:
        {:fail, "Datalevin jar",
         "no file at #{inspect(jar)}: khana: [jvm: \"/path/datalevin-standalone.jar\"]"}
  end

  defp dir(config),
    do: config[:dir] || config |> Keyword.get(:open, %{}) |> Map.new() |> Map.get(:dir)

  defp directory(config) do
    case dir(config) do
      nil ->
        {:fail, "directory", "the Repo has no :dir"}

      dir ->
        case File.stat(dir) do
          {:ok, %{type: :directory, access: access}} when access in [:read_write, :write] ->
            {:ok, "directory", Path.expand(dir)}

          {:ok, %{type: :directory}} ->
            {:fail, "directory", "#{dir} cannot be written to"}

          {:ok, _} ->
            {:fail, "directory", "#{dir} is not a directory"}

          {:error, :enoent} ->
            {:ok, "directory",
             "#{Path.expand(dir)} is not there yet: it is made at the first start"}

          {:error, reason} ->
            {:fail, "directory", "#{dir}: #{:file.format_error(reason)}"}
        end
    end
  end

  # one process opens a database (hosigraph holds `events/lock`); asked with flock(1), where there
  # is one, which takes the lock for a moment and lets go
  defp lock(config) do
    file = dir(config) && Path.join([dir(config), "events", "lock"])

    cond do
      is_nil(file) or not File.exists?(file) ->
        {:ok, "lock", "nothing has opened the database"}

      flock = System.find_executable("flock") ->
        case System.cmd(
               flock,
               ["--nonblock", "--exclusive", "--conflict-exit-code", "75", file, "true"],
               stderr_to_stdout: true
             ) do
          {_, 0} -> {:ok, "lock", "free"}
          {_, 75} -> {:warn, "lock", "held: a process has the database open (only one can)"}
          {out, _} -> {:warn, "lock", "could not be asked: #{String.trim(out)}"}
        end

      true ->
        {:warn, "lock", "not asked (there is no flock command here)"}
    end
  end
end
