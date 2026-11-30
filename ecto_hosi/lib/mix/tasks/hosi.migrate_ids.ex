defmodule Mix.Tasks.Hosi.MigrateIds do
  @shortdoc "Migrates pre-0.3 ecto_hosi integer ids to public primary ids"

  @moduledoc """
  Migrates a database written by ecto_hosi before 0.3. Each live entity that lacks
  `:ecto-hosi/id` keeps its old integer application id as a decimal-string public id, so
  existing Ecto ids do not change.

      mix hosi.migrate_ids                 # the application's Ecto repos
      mix hosi.migrate_ids -r MyApp.Repo

  Run it once after upgrading ecto_hosi, before serving traffic from the old database.
  """

  use Mix.Task

  @impl Mix.Task
  def run(args) do
    for repo <- Mix.Ecto.parse_repo(args) do
      Mix.Ecto.ensure_repo(repo, args)

      if repo.__adapter__() == Ecto.Adapters.Hosi do
        Mix.Task.run("app.start", args)

        case repo.start_link() do
          {:ok, _} -> :ok
          {:error, {:already_started, _}} -> :ok
          {:error, reason} -> Mix.raise("#{inspect(repo)} did not start: #{inspect(reason)}")
        end

        before = repo.migration_status()

        if before.missing == 0 do
          Mix.shell().info("#{inspect(repo)}: already migrated (#{before.entities} entities)")
        else
          after_ = repo.migrate_primary_ids()

          if after_.missing == 0 do
            Mix.shell().info(
              "#{inspect(repo)}: migrated #{before.missing} of #{before.entities} entities"
            )
          else
            Mix.raise(
              "#{inspect(repo)}: #{after_.missing} entities still have no public primary id"
            )
          end
        end
      else
        Mix.shell().info("#{inspect(repo)}: not a hosigraph Repo, skipped")
      end
    end
  end
end
