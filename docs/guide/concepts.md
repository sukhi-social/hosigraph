# Concepts

Five ideas. The rest of the documents use these words and no others for them.

## A fact

A **fact** says one thing about one thing: *this person's name is "Frege"*.
It has three parts: an **entity** (the thing), an **attribute** (`person/name`) and a **value** (`"Frege"`).
An entity is just everything you have said about one id.

## An event

Every change is an **event**: a `Create` or a `Delete` of one fact.
Events are only added, never edited. **The events are the truth.**

## "Now": the khana

To ask "what is true now?" you do not want to replay every event each time.
So hosigraph keeps a database of the current facts, called the **khana**. It is built by **folding** the events (applying them in order).

The khana is only a copy. If you lose it, or stop trusting it, throw it away. The events build it again.

So there are two ways to read:

| You ask about | It comes from | Call |
|---|---|---|
| **now** | the khana | `getEntity`, `query` |
| **the past** | the events of one id | `history` |

## Where the events live

A new event goes into the **tail log** (one append-only file). `seal` freezes the tail log into **chunks** (files that never change).

```
 write ──► events/tail.log ──seal──► events/chunks/<name>/{chunk.hosi, mphf.idx, filter.bin}
                │                                  │      (events/manifest lists the chunks)
                └───────────── fold ───────────────┴──────────► the khana (now)
```

A **world** is one such directory: the events, and the khana beside them.

What hosigraph promises first: **write, seal, restart, and get the same answers.**
The tests stop the system in 5 places and check the result. They also test a khana that is behind the events, and one that is ahead of them.

## Words you will meet

| Word | Meaning |
|---|---|
| **Datalog** | the query language. You say the pattern you want: `[:find ?n :where [?e :person/name ?n]]` reads "find every name". `?e` and `?n` are blanks to fill in. |
| **EDN** | the way Clojure writes data: `{:op :abi}`. Queries and the C interface use it. |
| **Datalevin** | a Datalog database, a separate program. It is one of the places a khana can live. See [where "now" lives](khana.md). |
| **khana backend** | the program part that keeps the khana. You choose one: see [where "now" is kept](khana.md). |
| **C interface** | the way other languages call hosigraph, through the shared library `libhosi`. Some headings call it the "C door". |
| **seq** | the number each event gets, in order |
| **seal** | freeze the tail log into chunks |
| **schema** | the attributes and their types, which you give when you open a world |
| **host id**, **public id** | the id *your* program chooses for an entity. See [ids](writing.md#host-ids-and-uuids). |
| **ABI**, **FFI** | the way a program in one language calls a library written in another |

## What the names mean

| Name | Meaning |
|---|---|
| **hosi** (星, "star") | One fact. |
| **graph** | The links between facts (subject, predicate, object). |
| **khana** (刹那, setsuna) | Pali for "a moment" (Sanskrit: kṣaṇa). In hosigraph, it is **"now"**: the events folded into one moment. The design document calls it the **core material** (芯材). |
| **Events** | The part that holds the truth: the tail log, the chunks, the manifest, and "find the events of one ID". The name is a placeholder (`Sky` was another candidate). |
| **Probe** | The check for a point lookup. It is a pun: `Hosi` + `Khana` sounds like "hoshi kana", "is it a star?" |

Next: [Getting started](getting-started.md).
