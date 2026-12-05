real? = System.get_env("HOSI_REAL") == "1"

base = [
  dir: System.tmp_dir!() |> Path.join("ecto_hosi_test_dir"),
  schemas: [
    Ecto.Hosi.Test.User,
    Ecto.Hosi.Test.Post,
    Ecto.Hosi.Test.Follow,
    Ecto.Hosi.Test.Doc,
    Ecto.Hosi.Test.Pair,
    Ecto.Hosi.Test.Team,
    Ecto.Hosi.Test.Member,
    Ecto.Hosi.Test.Item,
    Ecto.Hosi.Test.Note,
    Ecto.Hosi.Test.Seat,
    Ecto.Hosi.Test.Entry,
    Ecto.Hosi.Test.Ticket,
    Ecto.Hosi.Test.Link,
    Ecto.Hosi.Test.Crate,
    Ecto.Hosi.Test.Parcel
  ]
]

config =
  if real? do
    # a real hosigraph with a real Datalevin: HOSI_DTLV=/path/to/dtlv HOSI_REAL=1 mix test
    # or, with a JDK 21 and the standalone jar: HOSI_JAR=/path/to/datalevin-standalone.jar HOSI_REAL=1 mix test
    # or, with a libhosi that has khana-rkt in it: HOSI_RACKET=/path/to/bundle HOSI_REAL=1 mix test
    khana =
      case {System.get_env("HOSI_RACKET"), System.get_env("HOSI_JAR")} do
        {nil, nil} -> [dtlv: System.fetch_env!("HOSI_DTLV")]
        {nil, jar} -> [jvm: jar, java: System.get_env("HOSI_JAVA", "java")]
        {bundle, _} -> [racket: bundle]
      end

    base ++ [hosi: Hosi, khana: khana]
  else
    base ++ [hosi: Ecto.Hosi.Fake]
  end

Application.put_env(:ecto_hosi, Ecto.Hosi.Test.Repo, config)

# tests that look inside the stand-in only run on it; tests that need hosigraph's (missing) rules input
# can be left out with `--exclude needs_rules_door`
ExUnit.configure(exclude: if(real?, do: [:fake_only], else: [:real_only]))

# On the real engine every test starts a JVM, and with several tests starting theirs at once, that alone
# can pass ExUnit's 60 seconds on a busy machine.  `timeout:` of the Repo, which some tests check, is not this.
ExUnit.start(timeout: if(real?, do: 180_000, else: 60_000))
