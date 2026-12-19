# The khana in sara

`khana.sara` is `Hosigraph/Impl/Khana.lean` written in [sara](https://github.com/sara-panna/sara-lang): per fact
(e | a | v) one cell of two numbers, the stamp of its last event (2·seq + 1 for a create, 2·seq for a delete) and
the seq of its last create, joined by the larger of each. `holds` is the Lean `holds`.

`tests/khana.sara` checks it against the plain fold (each event applied in order, Spec's `step`): in order,
backwards, split in two halves and joined either way round, and split into every other event and joined. All six
give the same answer. The events include a create, a delete and a create again of one fact, and two values of a
one-valued attribute.

This is a transcription to read and run, not a proof: the proofs are the Lean ones.

```sh
COTTA=path/to/cotta sh spec/sara/run.sh   # cotta built with `dune build`
```

`sara2c` compiles the test to C with the same output.
