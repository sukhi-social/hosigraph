# hosigraph, as a Lean model

A small model of hosigraph's architecture (events, the khana, sealing, erase, readers, backends, sharing, public
ids), with its contracts as theorems.  It is not the code: it is what the code means, written down where it can be
checked.  About 470 lines; every theorem proved, no `sorry` (only Lean's standard axioms).

    lake build            # Lean 4.35.0 and Mathlib v4.35.0 (lake fetches it; `lake exe cache get` for its build)

| module | what it says |
|---|---|
| `Basic` | an operation `OpOf R`, over the kind of id `R`; `Op = OpOf EId` |
| `Khana` | the khana is `fold` of the events, one `step` each |
| `Events` | the world is sealed chunks plus the tail; `events_sealTail`: sealing keeps the events; `erase` moves the generation |
| `Hosi` | the one invariant `khana = fold (take folded events)`, kept by a write, an uncertain write, a catch-up, a rebuild and a seal; `catchUp_truth`; `write_needs_caughtUp` (a counterexample) |
| `Reader` | `cut_consistent`: a reader that takes the khana at F and reads events later, up to F, sees one moment, as long as the generation is unchanged; `erase_does_not_grow` |
| `Backend` | a backend is a record of functions with one law; `view_fold` and `agree` hold for every backend, with no case on which |
| `Sharing` | the sharing mode from the world's mark: `mark_writer_never_refused`; from each writer's config: `config_writer_refused` |
| `PublicId` | `khana_forgets`: resolving a public id through the khana loses the history of an entity whose identity was deleted; resolving through the events is stable (`resolvesHist_grows`) |
| `Refusal` | the khana refuses, the log is cut back: `cut_does_not_grow` (and the generation does not say so), `cut_keeps_readers` |

## Is the architecture clean?

What came out clean, in that the proofs are a few lines and say no more than the design does:

* **The khana is a fold.**  Every recovery path (catch-up, rebuild) ends at `fold events`, and they are equal
  (`catchUp_eq_rebuild`).  The one number `folded`, kept in the khana's own transaction, is the whole contract
  between the truth and the cache; an uncertain write needs nothing more than "leave it behind".
* **Sealing is invisible.**  `events_sealTail` is `simp`.
* **Readers need no lock.**  Append-only plus a generation that only an erase moves is exactly what a reader
  needs (`Steps.grows_of_gen`, `cut_consistent`): read the khana, take its `folded` as the cut, read the events
  up to it whenever, check the generation.  This is the plan in `docs/khana-rkt-main.md`, and it is sound.
* **Backends are interchangeable** by one law (`view_apply`); nothing above them cases on which one it is.
* **Sharing from a mark** makes "a writer refused because of a reader" impossible by construction.

What did not, in that the model had to say something the design does not want to say:

* **The khana decides what the truth may hold** (`Refusal`).  The log is written first, then the khana checks
  (unique identities, the schema) and may refuse, and the refused batch is cut back out of the log.  So the
  events are not simply the truth: they are the truth the cache accepted, and the log is not append-only.  It is
  safe for readers only because what is cut is always past `folded` (`cut_keeps_readers`); a reader that read the
  tail past its cut could see an event that is then taken back, with no generation to tell it.  A check that
  needs only the events (or a check before the log) would make the events the truth on their own.
* **Writes need a catch-up first** (`write_needs_caughtUp`).  The code keeps that (`hNeedsRecovery`,
  `ensureKhanaLocked`), but as a flag every write path must remember; the model's `write` would rather take
  "caught up" as an argument.
* **Public ids are resolved through the khana** (`khana_forgets`).  A question about history (the truth) depends
  on the present (the cache): once an identity is deleted, its entity's history cannot be found by its public id.
  Resolving from the events is monotone and needs no khana.
* **Two copies of the operation types** (the public API's and `Raw`'s).  In the model it is one type over the
  kind of id (`OpOf R`) and a `map`; the code could do the same.
* **Erase is the one place that breaks append-only**, and it pays for it with the generation, pins and retries.
  The model shows that this is the only cost it has (`Steps.grows_of_gen`); it is well placed.
