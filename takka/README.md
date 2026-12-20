# Takka

The **words** that [hosigraph](../README.md) and [Datalevin](https://github.com/datalevin/datalevin) use when they talk to each other.
It is written in Haskell alone: no C, and no database inside.
日本語: [README.ja.md](README.ja.md)

The name, takka, is Pali for "reasoning, logic" (the same root as Sanskrit tarka). It comes from the logic of Datalog.

| Module | Inside |
|---|---|
| `Takka.Types` | values (`Value`), keywords, the schema (`Schema`), datoms |
| `Takka.Edn` | reading and writing EDN |
| `Takka.Syntax` | the shapes of Datalog queries and pull patterns (`Query`, `Input`, `Cell`, `Pulled`, …), and reading them from EDN |

## What used to live here

At first, takka was a small Datalog database built in Haskell on dlmdb (Datalevin's fork of LMDB).
It was how hosigraph kept its khana inside the process.
It has been taken out, and the khana is no longer kept in takka (see [where "now" lives](../docs/guide/khana.md)). The code and its tests (76 of them) are in the git history (commit `2aee1d7`).
