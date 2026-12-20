# Scripts

Run them from the top of the repository.

| Script | What it does |
|---|---|
| `khana-rs.sh` | builds the Rust khana and writes its place into `cabal.project.local`. Run before `cabal build` |
| `release.sh` | checks that the tree is ready for a release; tags and pushes only when asked (`--help` text is at its top) |
| `build-ghc.sh` | builds with plain `ghc`, without cabal. Not run to the end; use cabal |
| `bench.hs` | the numbers in [Measurements](../docs/guide/measurements.md); built with `build-ghc.sh bench` |
| `bench-primary-id.hs` | what host ids cost (`cabal run hosigraph-bench-primary-id`) |
| `bench-rkt-reads.hs` | khana-rkt's readers (built with `-f khana-racket`) |

The header of each file says how to use it.
