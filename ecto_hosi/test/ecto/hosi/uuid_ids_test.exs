defmodule Ecto.Hosi.UuidIdsTest do
  # A Repo with `ids: :uuidv7`: its records' ids are UUIDv7, the app sees them as UUID text, and an
  # insert may give its own (one made by PostgreSQL, say).
  use Ecto.Hosi.Case, async: true

  alias Ecto.Changeset
  alias Ecto.Hosi.{PublicId, UUIDv7}
  alias Ecto.Hosi.Test.{Slow, UNote, UPerson, UProfile, UReport}

  @uuid ~r/\A[0-9a-f]{8}-[0-9a-f]{4}-7[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}\z/

  setup do
    start_repo(ids: :uuidv7, schemas: [UPerson, UProfile, UNote, UReport])
    :ok
  end

  defp person!(name), do: Repo.insert!(%UPerson{username: name})

  test "a new record's id is a UUIDv7, and they go up in the order they were made" do
    ids = for name <- ~w(a b c d), do: person!(name).id

    assert Enum.all?(ids, &(&1 =~ @uuid))
    assert ids == Enum.sort(ids)
    assert Repo.get(UPerson, hd(ids)).username == "a"
  end

  test "a reference holds the same UUID, and a query finds by it" do
    ada = person!("ada")
    profile = Repo.insert!(%UProfile{person_id: ada.id, display_name: "Ada"})

    note =
      Repo.insert!(%UNote{author_id: ada.id, content: "hi", published_at: DateTime.utc_now()})

    assert Repo.get(UProfile, profile.id).person_id == ada.id

    assert Repo.all(from(p in UProfile, where: p.person_id == ^ada.id, select: p.id)) == [
             profile.id
           ]

    assert Repo.all(from(n in UNote, where: n.id in ^[note.id], select: n.content)) == ["hi"]
    assert [%{id: id}] = Repo.highest_in(UNote, {:author_id, :published_at}, [ada.id], 5)
    assert id == note.id
  end

  test "ordered by id with a limit, also in a world that holds an id of the first kind" do
    ada = person!("ada")
    at = DateTime.utc_now()
    for c <- ~w(a b c d), do: Repo.insert!(%UNote{author_id: ada.id, content: c, published_at: at})

    newest = from n in UNote, order_by: [desc: n.id], limit: 2, select: n.content
    assert Repo.all(newest) == ["d", "c"]
    oldest = from n in UNote, order_by: n.id, offset: 1, limit: 2, select: n.content
    assert Repo.all(oldest) == ["b", "c"]

    # A note with an integer id, as a world from before ids: :uuidv7 has. Its number is below
    # every UUIDv7's, but its decimal text sorts after their text ("1…" > "0…").
    old = PublicId.new()
    template = Repo.get_by!(UNote, content: "a")
    real? = Application.get_env(:ecto_hosi, Ecto.Hosi.Test.Repo)[:hosi] == Hosi
    model = Ecto.Adapter.lookup_meta(Repo.get_dynamic_repo()).model
    wire = fn id -> if real?, do: PublicId.wire(id), else: id end

    value = fn attr, v ->
      if match?(%{type: :ref}, model.attrs[attr]),
        do: [:ref, wire.(PublicId.read!(v))],
        else: v
    end

    facts =
      for {attr, values} <- Repo.facts(template.id),
          attr == :"hosi/owner" or not String.starts_with?(Atom.to_string(attr), "hosi/"),
          attr != PublicId.attr(),
          v <- values,
          do: [:create, [:tmp, 1], attr, if(attr == :content, do: "old", else: value.(attr, v))]

    direct_write([[:create, [:tmp, 1], PublicId.attr(), wire.(old)] | facts])

    first = from n in UNote, order_by: n.id, limit: 1, select: n.content
    assert Repo.all(first) == ["old"]
    assert Repo.all(newest) == ["d", "c"]
  end

  defp real?, do: Application.get_env(:ecto_hosi, Ecto.Hosi.Test.Repo)[:hosi] == Hosi

  test "the window and the check for integer ids are one call, and a refused one reads as before" do
    start_repo(ids: :uuidv7, hosi: Slow, schemas: [UPerson, UProfile, UNote, UReport])
    ada = person!("ada")
    at = DateTime.utc_now()
    for c <- ~w(a b c d), do: Repo.insert!(%UNote{author_id: ada.id, content: c, published_at: at})

    newest = from n in UNote, order_by: [desc: n.id], limit: 2, select: n.content
    oldest = from n in UNote, order_by: n.id, offset: 1, limit: 2, select: n.content
    assert Repo.all(newest) == ["d", "c"]

    # one call, so both see one snapshot
    if real?() do
      assert Enum.any?(Slow.asked(), fn texts ->
               match?([_, _], texts) and Enum.any?(texts, &(&1 =~ ":order-by [?id :desc] :limit 1]")) and
                 Enum.any?(texts, &(&1 =~ ":order-by"))
             end)
    end

    # an engine that does not know this Datalog
    Slow.refuse(fn texts -> Enum.any?(texts, &(&1 =~ ":order-by")) end)
    assert Repo.all(newest) == ["d", "c"]
    assert Repo.all(oldest) == ["b", "c"]
  end

  test "explain says when Datalog keeps the window" do
    plan = Repo.explain(from n in UNote, order_by: [desc: n.id], limit: 2)

    if real?() do
      assert [%{q: newest}, %{q: page}] = plan.datalog
      assert newest =~ ":order-by [?id :desc] :limit 1]"
      assert page =~ ":order-by [?id :desc] :limit 2 :offset 0]"
      assert Enum.any?(plan.elixir, &(&1 =~ "Datalog orders the ids"))
      assert plan.warnings == []
    else
      assert [%{q: q}] = plan.datalog
      refute q =~ ":order-by"
    end
  end

  test "ids among other conditions are bound on the id attribute, and is_nil is a not" do
    ada = person!("ada")
    at = DateTime.utc_now()

    [a, b, _c] =
      for c <- ~w(a b c), do: Repo.insert!(%UNote{author_id: ada.id, content: c, published_at: at})

    among = from n in UNote, where: n.id in ^[a.id, b.id] and n.content != "a", select: n.content
    assert Repo.all(among) == ["b"]
    one = from n in UNote, where: n.id == ^a.id and n.content == "a", select: n.content
    assert Repo.all(one) == ["a"]

    # (the stand-in has no public ids, so it keeps the old clause)
    if real?() do
      for query <- [among, one] do
        assert [%{q: q}] = Repo.explain(query).datalog
        assert q =~ "[?e :ecto-hosi/id ?p0]"
        refute q =~ "(= ?e"
      end
    end

    assert [%{q: q}] = Repo.explain(from n in UNote, where: is_nil(n.content)).datalog
    assert q =~ "(not [?e :content _])"
  end

  test "a join binds ids among its conditions on the id attribute too" do
    ada = person!("ada")
    at = DateTime.utc_now()

    [a, b] =
      for c <- ~w(a b), do: Repo.insert!(%UNote{author_id: ada.id, content: c, published_at: at})

    joined =
      from n in UNote,
        join: p in UPerson,
        on: p.id == n.author_id,
        where: n.id in ^[a.id, b.id] and p.id == ^ada.id,
        order_by: n.id,
        select: n.content

    assert Repo.all(joined) == ["a", "b"]

    if real?() do
      assert [%{q: q} | _] = Repo.explain(joined).datalog
      assert q =~ ":ecto-hosi/id ?p"
      refute q =~ "(= ?e"
    end
  end

  test "an insert keeps the id it was given, and a taken one is refused" do
    given = UUIDv7.load(PublicId.new(:uuidv7)) |> elem(1)

    assert %UPerson{id: ^given} = Repo.insert!(%UPerson{id: given, username: "pg"})
    assert Repo.get(UPerson, given).username == "pg"

    assert_raise Ecto.Hosi.Error, fn -> Repo.insert(%UPerson{id: given, username: "again"}) end
    assert Repo.get_by(UPerson, username: "again") == nil
  end

  test "on_conflict: :nothing does not pass over a taken id" do
    taken = person!("ada").id

    error =
      assert_raise Ecto.Hosi.Error, fn ->
        Repo.insert(%UPerson{id: taken, username: "bo"}, on_conflict: :nothing)
      end

    assert error.reason == :id_taken
    assert Repo.get_by(UPerson, username: "bo") == nil

    # also when the username is taken as well
    error =
      assert_raise Ecto.Hosi.Error, fn ->
        Repo.insert(%UPerson{id: taken, username: "ada"}, on_conflict: :nothing)
      end

    assert error.reason == :id_taken

    # without a given id, a conflict on the username is still nothing to do
    assert {:ok, _} = Repo.insert(%UPerson{username: "ada"}, on_conflict: :nothing)
  end

  describe "a given id with on_conflict" do
    test "a conflict on the record that has the id is the same insert again" do
      ada = person!("ada")

      assert {:ok, _} =
               Repo.insert(%UPerson{id: ada.id, username: "ada"},
                 on_conflict: :nothing,
                 conflict_target: :username
               )

      assert {:ok, _} =
               Repo.insert(%UPerson{id: ada.id, username: "ada"},
                 on_conflict: {:replace, [:username]},
                 conflict_target: :username
               )

      assert [%{id: id}] = Repo.all(UPerson)
      assert id == ada.id
    end

    test "a conflict on another record is refused, and nothing is written" do
      ada = person!("ada")
      bo = person!("bo")
      free = UUIDv7.load(PublicId.new(:uuidv7)) |> elem(1)

      for id <- [free, bo.id],
          on_conflict <- [:nothing, {:replace, [:username]}] do
        error =
          assert_raise Ecto.Hosi.Error, fn ->
            Repo.insert(%UPerson{id: id, username: "ada"},
              on_conflict: on_conflict,
              conflict_target: :username
            )
          end

        assert error.reason == {:id_differs, ada.id}
      end

      assert Repo.get(UPerson, free) == nil
      assert Repo.get(UPerson, bo.id).username == "bo"
    end

    test "a conflict with a record the view does not show is the unique error, and names no id" do
      # a tombstone keeps the username, and UPerson does not show it
      ada = person!("ada")
      Repo.delete!(ada)
      free = UUIDv7.load(PublicId.new(:uuidv7)) |> elem(1)

      for on_conflict <- [:nothing, {:replace, [:username]}] do
        error =
          assert_raise Ecto.ConstraintError, fn ->
            Repo.insert(%UPerson{id: free, username: "ada"},
              on_conflict: on_conflict,
              conflict_target: :username
            )
          end

        refute Exception.message(error) =~ ada.id
      end

      assert Repo.get(UPerson, free) == nil
    end

    test "without a target, :nothing does not pass over a conflict with another record" do
      person!("ada")
      free = UUIDv7.load(PublicId.new(:uuidv7)) |> elem(1)

      assert_raise Ecto.ConstraintError, fn ->
        Repo.insert(%UPerson{id: free, username: "ada"}, on_conflict: :nothing)
      end

      assert Repo.get(UPerson, free) == nil
    end
  end

  test "insert with conflict_target: [:id] meets the record that has the given id" do
    ada = person!("ada")
    by_id = [conflict_target: [:id]]

    assert {:ok, _} =
             Repo.insert(%UPerson{id: ada.id, username: "ada"}, [on_conflict: :nothing] ++ by_id)

    assert {:ok, _} =
             Repo.insert(
               %UPerson{id: ada.id, username: "ada2"},
               [on_conflict: {:replace, [:username]}] ++ by_id
             )

    assert [%UPerson{username: "ada2"}] = Repo.all(UPerson)

    free = UUIDv7.load(PublicId.new(:uuidv7)) |> elem(1)

    assert {:ok, _} =
             Repo.insert(%UPerson{id: free, username: "bo"}, [on_conflict: :nothing] ++ by_id)

    assert Repo.get(UPerson, free).username == "bo"
  end

  test "a deleted record's id stays taken until an erase" do
    ada = person!("ada")
    gone = Repo.insert!(%UProfile{person_id: ada.id, display_name: "Ada"})
    Repo.delete!(gone)
    assert Repo.get(UProfile, gone.id) == nil

    error =
      assert_raise Ecto.Hosi.Error, fn ->
        Repo.insert(%UProfile{id: gone.id, display_name: "x"})
      end

    assert error.reason == :id_taken

    # also where a conflict could pass the insert over
    error =
      assert_raise Ecto.Hosi.Error, fn ->
        Repo.insert(%UPerson{id: gone.id, username: "ada"}, on_conflict: :nothing)
      end

    assert error.reason == :id_taken

    assert {:error, _step, {:rejected, _}} =
             Repo.write_batch(
               insert:
                 {:p,
                  Changeset.change(%UProfile{id: gone.id, person_id: ada.id}, display_name: "y")}
             )
  end

  test "upper case is the same id" do
    ada = person!("ada")
    assert Repo.get(UPerson, String.upcase(ada.id)).username == "ada"
  end

  test "write_batch keeps a given id, and a new record can point at it" do
    given = UUIDv7.load(PublicId.new(:uuidv7)) |> elem(1)

    assert {:ok, %{person: person, profile: profile}} =
             Repo.write_batch(
               insert: {:person, Changeset.change(%UPerson{id: given}, username: "bo")},
               insert:
                 {:profile, Changeset.change(%UProfile{}, display_name: "Bo"),
                  refs: [person_id: :person]}
             )

    assert person.id == given
    assert profile.person_id == given
    assert Repo.get(UProfile, profile.id).person_id == given
  end

  test "write_batch with a taken id writes nothing" do
    taken = person!("ada").id

    assert {:error, _step, {:rejected, message}} =
             Repo.write_batch(
               insert: {:person, Changeset.change(%UPerson{id: taken}, username: "bo")},
               insert:
                 {:profile, Changeset.change(%UProfile{}, display_name: "Bo"),
                  refs: [person_id: :person]}
             )

    assert message =~ "ecto-hosi/id"
    assert Repo.get_by(UPerson, username: "bo") == nil
    assert Repo.all(UProfile) == []
  end

  test "erase_account takes what the account made, by its UUID, and keeps its tombstone" do
    ada = person!("ada")
    bo = person!("bo")
    mine = Repo.insert!(%UProfile{person_id: ada.id, display_name: "Ada"})
    theirs = Repo.insert!(%UProfile{person_id: bo.id, display_name: "Bo"})

    assert {:ok, %{erased: erased}} = Repo.erase_account(ada)
    assert erased == [mine.id]
    assert Repo.get(UProfile, mine.id) == nil
    assert Repo.get(UProfile, theirs.id).display_name == "Bo"
    assert Repo.get(UPerson, ada.id) == nil
  end

  test "erase_account names what a restrict reference left by its UUID" do
    ada = person!("ada")

    note =
      Repo.insert!(%UNote{author_id: ada.id, content: "hi", published_at: DateTime.utc_now()})

    report = Repo.insert!(%UReport{about_id: note.id})

    assert {:ok, %{erased: [erased], left: [{left, "ureport_about_fk"}]}} =
             Repo.erase_account(ada)

    assert erased == note.id
    assert left == report.id
  end

  test "erase names what it took by its UUID" do
    bo = person!("bo")
    profile = Repo.insert!(%UProfile{person_id: bo.id, display_name: "Bo"})
    assert %{owned: owned} = Repo.erase([[:"owned-by", [Ecto.Hosi.Model.owner()], [bo.id]]])
    assert owned == [profile.id]
  end

  test "an integer Repo still refuses a given id" do
    start_repo(schemas: [UPerson, UProfile, UNote])
    given = UUIDv7.load(PublicId.new(:uuidv7)) |> elem(1)

    assert_raise ArgumentError, ~r/cannot insert or change an id/, fn ->
      Repo.insert(%UPerson{id: given, username: "x"})
    end
  end

  describe "insert_all with given ids" do
    defp free_id, do: UUIDv7.load(PublicId.new(:uuidv7)) |> elem(1)

    test "keeps the ids it was given, beside rows that give none" do
      [a, b] = [free_id(), free_id()]

      assert {3, rows} =
               Repo.insert_all(
                 UPerson,
                 [%{id: a, username: "a"}, %{username: "n"}, %{id: b, username: "b"}],
                 returning: [:id]
               )

      assert [^a, made, ^b] = Enum.map(rows, & &1.id)
      assert made =~ @uuid
      assert Repo.get(UPerson, a).username == "a"
      assert Repo.get(UPerson, b).username == "b"

      # and a reference may point at one
      assert {1, _} =
               Repo.insert_all(UProfile, [%{id: free_id(), person_id: a, display_name: "A"}])

      assert [%{person_id: ^a}] = Repo.all(UProfile)
    end

    test "a taken id is refused as such, and nothing is written" do
      taken = person!("ada").id
      gone = person!("gone")
      Repo.delete!(gone)

      for id <- [taken, gone.id] do
        error =
          assert_raise Ecto.Hosi.Error, fn ->
            Repo.insert_all(UPerson, [%{id: free_id(), username: "x"}, %{id: id, username: "y"}])
          end

        assert error.reason == :id_taken
      end

      assert Repo.get_by(UPerson, username: "x") == nil
      assert Repo.get_by(UPerson, username: "y") == nil
    end

    test "two rows that give one id are refused before the write" do
      id = free_id()

      assert_raise ArgumentError, ~r/give the same id/, fn ->
        Repo.insert_all(UPerson, [%{id: id, username: "a"}, %{id: id, username: "b"}])
      end

      assert Repo.all(UPerson) == []
    end

    test "with on_conflict, the same rules as an insert" do
      ada = person!("ada")
      person!("bo")

      # the record that has the id: the same insert again (nothing to do, or its upsert)
      assert {0, _} =
               Repo.insert_all(UPerson, [%{id: ada.id, username: "ada"}],
                 on_conflict: :nothing,
                 conflict_target: :username
               )

      assert {1, _} =
               Repo.insert_all(UPerson, [%{id: ada.id, username: "ada"}],
                 on_conflict: {:replace, [:username]},
                 conflict_target: :username
               )

      # another record: refused, and nothing is written
      free = free_id()

      for on_conflict <- [:nothing, {:replace, [:username]}] do
        error =
          assert_raise Ecto.Hosi.Error, fn ->
            Repo.insert_all(
              UPerson,
              [%{id: free_id(), username: "cy"}, %{id: free, username: "ada"}],
              on_conflict: on_conflict,
              conflict_target: :username
            )
          end

        assert error.reason == {:id_differs, ada.id}
      end

      # a new row with a given id is claimed as without on_conflict
      assert {1, _} =
               Repo.insert_all(UPerson, [%{id: free, username: "dee"}],
                 on_conflict: :nothing,
                 conflict_target: :username
               )

      assert Repo.get(UPerson, free).username == "dee"
      assert Repo.get_by(UPerson, username: "cy") == nil
      assert Repo.aggregate(UPerson, :count) == 3

      # :nothing without a target does not pass over a unique broken by a row with its own id
      assert_raise Ecto.Hosi.Error, fn ->
        Repo.insert_all(UPerson, [%{id: free_id(), username: "bo"}], on_conflict: :nothing)
      end
    end

    test "rows with one conflict key come to the same, in either order" do
      ada = person!("ada")
      other = free_id()
      opts = [on_conflict: :nothing, conflict_target: :username]

      # the row that gives ada's id is the same insert again, before or after the row that gives none
      for rows <- [
            [%{username: "ada"}, %{id: ada.id, username: "ada"}],
            [%{id: ada.id, username: "ada"}, %{username: "ada"}]
          ] do
        assert {0, nil} = Repo.insert_all(UPerson, rows, opts)
      end

      # another id is refused in either order
      for rows <- [
            [%{username: "ada"}, %{id: other, username: "ada"}],
            [%{id: other, username: "ada"}, %{username: "ada"}]
          ] do
        error = assert_raise Ecto.Hosi.Error, fn -> Repo.insert_all(UPerson, rows, opts) end
        assert error.reason == {:id_differs, ada.id}
      end

      # a new record that the first row makes will not have the id the later row gives
      assert_raise ArgumentError, ~r/will not have/, fn ->
        Repo.insert_all(UPerson, [%{username: "bo"}, %{id: other, username: "bo"}], opts)
      end

      assert Repo.aggregate(UPerson, :count) == 1
    end

    test "a row skipped for a record the view does not show leaves a later id to its claim" do
      # a tombstone keeps the username and its id, and UPerson does not show it
      ada = person!("ada")
      Repo.delete!(ada)

      error =
        assert_raise Ecto.Hosi.Error, fn ->
          Repo.insert_all(UPerson, [%{username: "ada"}, %{id: ada.id, username: "ada"}],
            on_conflict: :nothing,
            conflict_target: :username
          )
        end

      assert error.reason == :id_taken
      assert Repo.all(UPerson) == []
    end

    test "conflict_target: [:id] meets the record that has the given id" do
      ada = person!("ada")
      gone = person!("gone")
      Repo.delete!(gone)
      free = free_id()
      by_id = [conflict_target: [:id]]

      # the record that has it: nothing to do, or its upsert
      assert {0, nil} =
               Repo.insert_all(
                 UPerson,
                 [%{id: ada.id, username: "ada"}],
                 [on_conflict: :nothing] ++ by_id
               )

      assert {1, _} =
               Repo.insert_all(
                 UPerson,
                 [%{id: ada.id, username: "ada2"}],
                 [on_conflict: {:replace, [:username]}] ++ by_id
               )

      assert Repo.get(UPerson, ada.id).username == "ada2"

      # a free id is a new record
      assert {1, _} =
               Repo.insert_all(
                 UPerson,
                 [%{id: free, username: "bo"}],
                 [on_conflict: :nothing] ++ by_id
               )

      assert Repo.get(UPerson, free).username == "bo"

      # a tombstone's id is taken
      error =
        assert_raise Ecto.Hosi.Error, fn ->
          Repo.insert_all(
            UPerson,
            [%{id: gone.id, username: "cy"}],
            [on_conflict: :nothing] ++ by_id
          )
        end

      assert error.reason == :id_taken
      assert Repo.aggregate(UPerson, :count) == 2
    end

    test "an integer Repo still refuses them" do
      start_repo(schemas: [UPerson, UProfile, UNote])

      assert_raise ArgumentError, ~r/cannot insert or change an id/, fn ->
        Repo.insert_all(UPerson, [%{id: free_id(), username: "x"}])
      end
    end
  end

  describe "facts, history and erase_account by UUID text" do
    test "take the id as the app sees it, in any case" do
      ada = person!("ada")
      profile = Repo.insert!(%UProfile{person_id: ada.id, display_name: "Ada"})

      for id <- [profile.id, String.upcase(profile.id)] do
        assert Repo.facts(id) == Repo.facts(profile)
        assert Repo.history(id) != []
      end

      assert {:ok, %{erased: [erased]}} = Repo.erase_account(String.upcase(ada.id))
      assert erased == profile.id
      assert Repo.get(UPerson, ada.id) == nil
    end

    test "answer references as UUID text" do
      ada = person!("ada")
      profile = Repo.insert!(%UProfile{person_id: ada.id, display_name: "Ada"})

      facts = Repo.facts(profile.id)
      assert facts[Ecto.Hosi.Model.owner()] == [ada.id]
      assert Enum.count(facts, fn {_attr, values} -> values == [ada.id] end) == 2

      refs = for %{val: v} <- Repo.history(profile.id), v == ada.id, do: v
      assert length(refs) == 2

      # by field, too, an attribute that is not a field
      assert [%{value: owner}] = Repo.history(profile)[Ecto.Hosi.Model.owner()]
      assert owner == ada.id
    end

    # the khana makes the tuple of a hosi_tuple, and the stand-in keeps none
    @tag :real_only
    test "answer a reference that is a member of a tuple as UUID text" do
      ada = person!("ada")

      note =
        Repo.insert!(%UNote{author_id: ada.id, content: "hi", published_at: DateTime.utc_now()})

      author = ada.id
      tuple = :"hosi/ap.attributed-to+ap.published"
      assert [[^author, at]] = Repo.facts(note.id)[tuple]
      assert is_integer(at)
    end

    test "take back the UUID text an id of the first kind is shown as" do
      # a world may hold both kinds; this Repo shows an integer id as UUID text (Backend.app_id)
      n = PublicId.new()
      text = PublicId.uuid_text(n)

      assert Repo.facts(text) == Repo.facts(n)
      assert Repo.history(text) == Repo.history(n)
      assert Repo.erase_account(text) == {:error, :stale}
    end

    test "refuse text that is not a UUIDv7, and text on an integer Repo" do
      assert_raise ArgumentError, ~r/its id as UUID text/, fn -> Repo.facts("nope") end

      assert_raise ArgumentError, ~r/its id as UUID text/, fn ->
        Repo.erase_account("0190a1b2-0000-4000-8000-000000000000")
      end

      start_repo(schemas: [UPerson, UProfile, UNote])

      assert_raise ArgumentError, ~r/struct or its integer id/, fn ->
        Repo.facts("0190a1b2-0000-7000-8000-000000000000")
      end
    end
  end

  describe "PublicId" do
    test "a UUIDv7 is held as its integer, and written as UUID text" do
      id = PublicId.new(:uuidv7)
      text = PublicId.wire(id)

      assert text =~ @uuid
      assert PublicId.read!(text) == id
      assert PublicId.read!(String.upcase(text)) == id
    end

    test "the first kind of id is still a decimal string" do
      id = PublicId.new()
      assert PublicId.wire(id) == Integer.to_string(id)
      assert PublicId.read!(Integer.to_string(id)) == id
    end

    test "UUIDv7s made one after another go up, also within a millisecond" do
      ids = for _ <- 1..2_000, do: PublicId.new(:uuidv7)
      assert ids == Enum.sort(ids)
      assert ids == Enum.uniq(ids)
    end

    test "what is not an id is refused" do
      assert PublicId.read("1") == :error
      assert PublicId.read("0190a1b2-0000-7000-8000-00000000000g") == :error
      assert PublicId.read("+190a1b2-0000-7000-8000-000000000000") == :error
      assert UUIDv7.cast("nope") == :error
    end

    test "the type takes only a UUIDv7" do
      v7 = "0190a1b2-0000-7000-8000-000000000000"
      assert {:ok, ^v7} = UUIDv7.cast(v7)
      assert {:ok, _} = UUIDv7.dump(v7)

      # a v4, a wrong variant, and a small number written as a UUID
      for text <- [
            "0190a1b2-0000-4000-8000-000000000000",
            "0190a1b2-0000-7000-c000-000000000000",
            "00000000-0000-0000-0000-000000000001"
          ] do
        assert UUIDv7.cast(text) == :error
        assert UUIDv7.dump(text) == :error
      end
    end
  end
end
