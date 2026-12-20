# sara/bridge

The sara rules called from Haskell: **Haskell keeps the facts, sara decides.** A trial: the hosigraph library
does not use it.

`Main.hs` folds 20,000 random logs with a Haskell `Map` and the rules of `../hosi/impl/cell.sara`, and whole
inside sara (`FoldLog.sara`), and compares both with the spec's fold, one event at a time (written again in
`Main.hs`, not taken from the library). It also calls from 8 threads and looks for values left alive.

`run.sh` generates `gen/` (not committed) with `sara2c --lib`; see its first lines, and
`.github/workflows/sara.yml` for the cotta and saralib-std commits it is checked with. sara's `Int` is
Haskell's `Integer`. A call costs about 170 ns.
