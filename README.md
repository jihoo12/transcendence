# Transcendence

**Which worlds can answer which questions if every finite part eventually settles?**

A record is a complete set of yes-or-no answers. A world can watch estimates
of a record change and eventually settle on every finite set of questions.
It may have no way to tell when this has happened. The central example is one
computable experiment whose rows all converge to existing records. Every
finite group of rows has a common world that can answer them. For every
world, some row remains beyond its reach.

[Read the paper (PDF)](paper/finite-observations.pdf) ·
[Paper source](paper/finite-observations.typ) ·
[Axioms, draft 0.4](Tokens.md) ·
[All 35 notes](INDEX.md)

## The classification

Fix the ordinary hereditarily finite sets as questions. Identify two worlds
when each can answer the other's record. The resulting orders of access are
exactly the **join semilattices** with a least element, at most continuum
many elements, and a countable subset with no common upper bound.

One family of records and one computable experiment work for all these
orders. For instance, give the independent generating records increasing
numerical ranks, or give each its own singleton label. The first choice
can give a chain. The second gives the finite sets of generators ordered by
inclusion. All the answers to individual questions stay fixed.

The proof varies a primitive access relation. Restricting that relation to
Turing reducibility would be a different classification problem.
[Note 31](Orders.md) gives the proof and studies countable access cones.

## Reading paths

| Start with a question | Read |
| --- | --- |
| Where does incompleteness enter? | [Simultaneous splitting](Incompleteness.md) and [effective observations](Ambiguity.md) |
| How do the records arise? | [Perfect tree construction](PerfectIdeal.md) and [two levels of access](TwoLevels.md) |
| What can a limiting name represent? | [Finite evidence and observation](Tokens.md) and [comprehension tests](Tests.md) |
| Which missing answers can a diagonal produce? | [Row permutations](Permutations.md), [recognition](Recognition.md) and [revision costs](Costs.md) |

The notes are a research log. Earlier drafts use different primitives.
[The index](INDEX.md) records the progression and remaining questions.
The paper uses ordinary ZFC as its metatheory. The mutual interpretations
with second-order arithmetic are separate arguments in the notes.

## Verification

Run these commands at the repository root with Lean 4 via
[Elan](https://github.com/leanprover/elan) and Python 3.10 or newer.

```sh
./check.sh
```

The script checks 31 standalone files against the version in
[lean-toolchain](lean-toolchain), using only Lean's standard library.
It also runs two finite simulations. To check just the algebra of the
classification, run [`lean Orders.lean`](Orders.lean).

[Orders.lean](Orders.lean) assumes the support properties and checks how
labels induce the order. [Contexts.lean](Contexts.lean) checks abstract
finite evidence, stabilization and induction transfer. The existence of
the generic family, computability arguments and theory interpretations
are mathematical proofs in prose. The simulations illustrate finite
instances only.

To rebuild the paper with Typst 0.15.1, run
`typst compile paper/finite-observations.typ`. It uses bundled fonts
and requires no downloaded packages.

## Status and license

Working draft by Jihoo, written with OpenAI Codex. The notes cite the
classical results they use. The arguments have not been peer reviewed
and no claim of priority is made.

Copyright 2026 Jihoo. The original text and code in this repository are
licensed under the [Apache License 2.0](LICENSE).
