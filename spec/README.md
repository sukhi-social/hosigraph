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

## The four, designed (`Hosigraph/Design`)

Each of the four above, made so that the model no longer has to say it.  About 280 lines, all proved.

| module | the fix | what is proved |
|---|---|---|
| `Ready` (2) | two types: `Live` (the khana may be behind) and `Ready` (it has every event); only a `Ready` is written, and `catchUp` is the one way to it.  In Haskell, a newtype over the handle that only the catch-up makes. | `Ready.khana_eq`: in a `Ready`, the khana is `fold events` |
| `Check` (1) | a rule is a predicate on the events so far; a rule on the present (`Check`) is one, answered by a caught-up khana.  Check first, on a `Ready`, then log; the khana's own transaction never refuses (only fails, and is caught up). | `Write.grows`: the log only grows, no cut; `Write.lawful`: every logged event was allowed when written |
| `Registry` (3) | a second fold of the events, public id → the entity it was first given to, never forgotten; the rule `idOnce`: a public id is never given to another entity, even after a delete.  It can live in the khana's store under the same `folded`. | `registry_iff`: it finds exactly what the events say; `registry_grows`: once found, found in every later world |
| `Ids` (4) | one `OpOf R`: the public API speaks `OpOf PubId`, the store `OpOf EId`; to the store is `traverse registry`, back is `map`. | functor laws; `traverse_some`; `resolveOp_back`: the round trip gives back the public operation |

What it would take in the code: (1) the uniqueness and schema checks move in front of the log append, done on
the caught-up khana under the events lock, and the cut-back paths go; the backend's own unique constraint stays
only as an assertion.  (2) `ensureKhanaLocked` becomes the constructor of a `Ready` handle that every write takes.
(3) a registry table in the khana, filled by the same fold, and history resolving through it; public ids are
never reused.  (4) the public `Op` types and `Raw`'s become one type over the id.

## The holes (`Hosigraph/Hole`)

Read again, the proofs show shapes the architecture leaves open on purpose: not gaps in the logic, but places
where anything with the right shape fits, and the contracts hold for it with no new proof.  Some are already
filled in the code, each on its own; one is waiting.

| hole | its shape | what holds for any filler | filled by | waiting |
|---|---|---|---|---|
| `Fold` (1) | a state, a start, a step | the `folded` invariant, the uncertain write, `catchUp_truth`, the reader's `cut_consistent`, once; two fillers are one (`prod_run`) | the khana, the registry | a words/full-text index, counts: anything kept ready beside the khana, in its transaction |
| `Summary` (2) | each event to a monoid, multiplied | cut the events anywhere and multiply the pieces (`run_flatten`: what sealing is); every summary is a fold; commutative: any order (`run_perm`, `run_reverse`) | which entities a chunk speaks of (`seen`, what the chunk filter approximates); Backfill.hs's newest-first fold relies on this shape without saying so | filled since: **the khana itself** (`Lww`, below) |
| `Mask` (3) | the world as two things that only grow: the log, and the erased ids (Erase.hs's `EraseSet`) | no step shrinks it; a reader's cut is (F, the erase set it read), and is consistent with no generation (`cut_consistent`); a newer erase set only takes away (`later_sublist`) | Erase.hs (the set), readers asking it first | the generation, then needed only for files rewritten in the clean-up, not for the logic |

### The khana, filling Hole 2 (`Hosigraph/Hole/Lww.lean`)

The khana as last-writer-wins.  Per fact (e, a, v) it keeps two numbers, each only ever raised: the stamp of its
last event (2·seq + 1 for a create, 2·seq for a delete) and the seq of its last create.  Two such khanas join by
the larger of each: a commutative monoid, each event one element.  A fact holds when its last event is a create
and, for a one-valued attribute, its last create is the newest of (e, a).

* `lww_correct`: for every log, this khana says exactly what Spec.Khana's fold says.
* from Hole 2, with no further proof: `khana_any_order` (the stamped events in any order), `khana_chunks` (chunks
  folded alone, grouped and ordered any way, joined), `khana_backfill` (newest first), `khana_halves` (two halves
  side by side, joined: a parallel rebuild).

What the store would keep: per (e, a, v) the stamp of the last event, and per (e, a) of a one-valued attribute
the value with the newest create; a write is "take the larger" and never needs to read the old fact first.  Not
proved here: merging two *different* worlds, which needs seqs unique across them (a seq with the world's name).

## Fewer principles (`Hosigraph/Few.lean`)

Read as mathematics, everything above comes from two principles:

    P1  The history is a list of events, and it only grows: a write appends.  (Erasing is an event too.)
    P2  Every view is a summary: each event gives an element of a monoid; the view is their product.

Growing is then being a prefix, which in a list is being a factor (`w <+: w'` is `∃ z, w' = w ++ z`), and the one
fact used everywhere is that a summary turns `++` into `*` (`Summary.run_append`).

| was | now |
|---|---|
| `Fold`, the khana, the registry, a backend's state | one summary each, into the monoid of changes of the state (`foldl_eq`, `khana_summary`, `registry_summary`); `Fold.run_append` is `fold_append` |
| `Backend`'s law and `view_fold` | a map of folds (`map_run`, `backend_answers`) |
| `Fold.prod` | `Summary.pair`, the product monoid |
| Hosi's invariant, `catchUp_truth`, the uncertain write | `catchUp_truth`: the folded part times the rest is the whole; `uncertain_keeps` |
| Reader's `Grows`, the generation, `cut_consistent` | a reader holds a factor (`reader_factor`); a cut reads the same after any growth (`cut_consistent`); nothing shrinks, so no generation |
| Mask's two-part world, `later_sublist` | erase is an event; the erased set is a commutative summary (`erasedS`, `erased_grows`); a view under erasure is a summary again (`mask_run`, `seeAt_eq`); `later_sublist` |
| Design 1's `Lawful`, Refusal's cut-back | a rule is a fold (`lawfulF`, `lawful_iff`); the log never shrinks, so there is nothing to cut back |
| Lww | already a commutative summary (Hole 2) |

Not consequences, and not meant to be: what the khana says (`step`, the cardinalities), the sharing table, the rule
`idOnce`.  Those are choices; P1 and P2 say how any such choice is kept, read and rebuilt.  The counterexamples
(`write_needs_caughtUp`, `erase_does_not_grow`, `khana_forgets`) stay: they show what breaks when a view is kept
apart from P1 (a khana not caught up, a world that shrinks, a view asked for history it does not keep).
