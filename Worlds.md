# World extension by bounds on observation

Research note 10 · First axiomatic draft · [Index](INDEX.md)

**Question.** How much mathematics follows if each world can be extended
to one that can put a finite bound on the next distinction, wherever
distinctions can continue indefinitely?

**Answer.** For the precise axiom below, over recursive comprehension
the resulting theory is equivalent to Π¹₁ comprehension. In standard
worlds with correct path existence the least model consists of the reals
obtainable from finitely many hyperjumps. It has a natural interpretation
of part of set theory, developed in [Coded sets](CodedSets.md).
This is a formulation in a familiar foundation, with a strength comparison.
It does not claim priority for the underlying principles.

## 1. The language and the axiom

Use classical second-order arithmetic with numbers and sets of numbers
(reals), with the base axioms RCA₀. These include elementary arithmetic,
induction for Σ⁰₁ formulas and comprehension for Δ⁰₁ formulas, with set
parameters. Use the usual finite-string and pairing codes. Identify a
world with an information parameter A. It makes all reals Turing computable
from A available. An extension preserves this information by computing A.
These are explicit choices for this draft. No transitive set universe
or standardness of a model is assumed by the formal axiom.

A binary tree T is a prefix-closed set of finite binary strings. An
observation is a prefix σ. A move from σ selects two incompatible proper
extensions in T. A **witness** for σ is a set P of nodes of T containing
σ such that every node of P has a move with both endpoints in P. It need
not include intermediate nodes. Write Live(T,σ) for existence of a witness.
This is a Σ¹₁ formula. In the ordinary model it means the cylinder at σ
meets the perfect kernel. Repeated splitting produces a perfect subset,
and conversely the prefixes of a perfect subset supply a witness.

A total function b on the natural numbers bounds a witness when each node
τ in it admits such a move with both endpoints of length at most b(|τ|).
The bound measures how much more data may be needed to distinguish two
continuations. It need not identify either continuation.

**World extension axiom (WE).** For every binary tree T there exists a
strictly increasing b with b(n) > n such that every live σ in T has a
witness bounded by b.

    ∀ T tree  ∃ b bound  ∀ σ
        (∃ P Witness(T,σ,P) → ∃ Q BoundedWitness(T,σ,Q,b)).

Only b is shared across σ. A sequence of the witnesses is not requested.
There is no condition on dead prefixes. Requiring a bounded witness for
the whole future of each live prefix avoids silently using induction on
set-quantified formulas in the weak base.

The single input tree can package all tests relative to a world A. Fix
the universal tree U_A whose branches consist of the all-zero stream
and the tags 0ᵉ1 followed by a stream in the e-th A-effectively closed
class. Use a decidable tree code by checking only finite violations seen
by the length of the current suffix. Every tag has its own clock, and
all strings of zeros are allowed. This is uniform in A. With b for U_A
the new parameter B = A ⊕ graph(b) preserves A. Section 4 proves that
it is strictly stronger. No elementarity of an embedding is intended by
the word “extension.”

## 2. Strength over RCA₀

**Theorem.** The following are equivalent over RCA₀.

1. WE for every binary tree.
2. WE only for the single uniform family U_A, for all parameters A.
3. Π¹₁-CA₀, the scheme of comprehension for formulas with a universal
   block of set quantifiers and an arithmetic matrix.

The family version is equivalent to the unrestricted version because
an arbitrary tree T is computable in T and hence appears as a tag of U_T.
Restrict a witness to extensions of that tag and subtract its fixed length
from the bound at the corresponding lengths. With finite-time tree codes,
a transient extra node outside T may be present. It has a finite bound
on descendant length once its exclusion is seen, so it cannot lie in a
witness. Conversely the full tagged copy of T is present. The tag for
this reduction has a fixed program, independent of T.

**From comprehension to WE.** Comprehension forms the set of all live
nodes by taking a complement. Each live node has two incompatible live
extensions by its witness. For each length n, inspect the finitely many
live nodes of that length and maximize the least successful search depths,
including n+1 as a default. Increase the bounds recursively to make them
strictly increasing. The set of live nodes is itself a bounded witness
for each of its members.

**From WE to arithmetic comprehension.** Given A, put one tagged component
at 0ᵉ1 for each program e, with tag length d = e+1. At suffix coordinate
k (starting at zero) force bit 0 unless program e on input e with oracle
A has halted by step k. After halting, either bit is allowed. Include the
all-zero stream. This is a decidable tree relative to A. If the program
halts, the tag is live: it has a full binary tail after the forced zeros.
A bounded witness must already split at that tag by length b(d).
Thus the program must halt by step b(d). A run halting by that time
certainly halts. This gives a bounded decision for A′, uniformly in A,b.
Existence of each relative Turing jump yields ACA₀. The same argument
works in the corresponding tag of U_A.

**Recovering the live set.** With arithmetic comprehension available,
let Pass(σ) mean that for every k there exists a full height-k splitting
diagram rooted at σ obeying the bound. The height-zero diagram has no
moves. The test at each finite height is decidable relative to T,b:
iterating b bounds all string lengths. The set Pass exists by ACA₀.

A bounded witness implies Pass by induction on k with that fixed witness
as a set parameter. Conversely, there are only finitely many eligible
pairs at σ. If every pair failed on at least one side at some depth,
the maximum of those finitely many failure depths would refute Pass(σ)
at the next depth. Thus a passing node has a pair of passing children.
Pass is a witness itself, since a passing node admits a move in T. This
proves Live = Pass. In particular, deciding all live nodes uniformly uses
at most the jump of T ⊕ graph(b). We have not inferred a Turing reduction
to b alone from existence of the bound.

**From live nodes to Π¹₁ comprehension.** For an arbitrary uniformly
A-computable family of trees on finite sequences of naturals, combine
the following binary components in one tagged tree. Encode each natural k
by k zeros and a one, followed by a free bit. A completed list must be a
node of the given tree. Allow unfinished blocks. The empty list is allowed.

An infinite path gives a witness in its component by varying the free
bits. In the other direction a witness allows a recursive construction:
at each move choose a child adding a fresh delimiter and completing its
free bit, taking extra moves if needed. Indeed from a block boundary at
most one of two incompatible extensions consists solely of zeros, and
any pending free bit is completed on further extension. Equivalently,
among strings with a bounded number of delimiters there cannot be a
perfect splitting diagram of arbitrary height along every continuation.
For a direct algorithm, keep the prefix through the most recent completed
block. Starting at the current witness node, first finish a pending free
bit if present, then take a move adding a 1 in the unfinished zero run,
and one more move if its free bit is still pending. Each choice is a
search using the witness. Reading the resulting unbounded list gives a
path. Thus Live at the tag decides ill-foundedness. By the recursive-tree
normal form for Σ¹₁ formulas over ACA₀ this supplies Σ¹₁ comprehension,
equivalently Π¹₁ comprehension by complements.

The proof is a specialization of classical reverse mathematics around
the perfect kernel. Compare [Simpson, theorem I.9.4](https://sgslogic.net/t20/sosoa/chapter1.pdf#page=44)
and [Cipriani, Marcone and Valenti](https://arxiv.org/abs/2210.15556).
No claim is made that this formulation by bounds first occurs here.

## 3. Does one bound really suffice for all observations?

In the standard model define H(A) to be the hyperjump, using the set of
well-founded A-recursive tree indices in a fixed total family. Let ≤ₕ
denote hyperarithmetic reducibility. A β-model has the standard integers
and is correct about path existence for its tree parameters. This
correctness is essential in the following semantic comparisons.

For U_A, the support of the perfect kernel is decidable from A ⊕ H(A)
by its Σ¹₁ definition. The maximizing construction therefore computes
one bound from A ⊕ H(A). Conversely, for **every** bound b for U_A,

    H(A) ≤ₜ (A ⊕ graph(b))′,       H(A) ≤ₕ A ⊕ graph(b).

This follows from Pass and the tagged reduction. Thus b and the support
need not be identified as the same object. The bound grants access to
the support after arithmetic comprehension.

## 4. Connection to ordinal height and the previous six axioms

For a parameter A write M_A = L_{ω₁^A}[A], the least admissible level
relative to A. By [note 09](Horizon.md), for A ∈ M_B the following
conditions are equivalent.

* ω₁^A < ω₁^B.
* H(A) belongs to M_B.
* Some bound for U_A belongs to M_B.

For the last equivalence use §3 and closure of M_B under arithmetic
comprehension on its real parameters. In particular the direct extension
B = A ⊕ graph(b) strictly increases the ordinal height. A finite Turing
jump could never achieve this. The statement is external to the formal
language of WE.

The geometric axioms in [note 04](Fixed.md) and internal evaluation in
[note 05](Internal.md) provide examples of observation systems. They are
not assumed to imply WE. One can put U_A into a silent fiber by the
interleaving and universal evaluator of note 09. The new axiom quantifies
over codes for trees and their bounds. It is not merely density of
alternative physical worlds.

## 5. Least correct model and a limit it misses

Start from X₀ = ∅ and let Xₙ₊₁ = H(Xₙ). Define

    S = {Y | Y ≤ₕ Xₙ for some finite n}.

By [Simpson, remark I.5.4](https://sgslogic.net/t20/sosoa/chapter1.pdf#page=27)
this is the minimum β-model of Π¹₁-CA₀, hence of the present draft.
Minimality is among β-models. No minimality among arbitrary nonstandard
models is asserted.

Every finite hyperjump is present. Their uniform join is absent: if it
were hyperarithmetic in Xₙ, so would its (n+1)-st column, contradicting
the strictness of the hyperjump. More strongly there is no real in S
coding an infinite sequence of WE extensions starting at ∅. For such
a sequence Bₙ, induction using §4 gives ω₁^(Bₙ) ≥ ω₁^(Xₙ) by hyperjump
monotonicity under ≤ₕ. A direct proof is Xₙ ≤ₕ Bₙ by induction: Xₙ ∈ M_{Bₙ₊₁}
and ω₁^(Xₙ) ≤ ω₁^(Bₙ) < ω₁^(Bₙ₊₁), so §4 gives Xₙ₊₁ ∈ M_{Bₙ₊₁}.
A single code hyperarithmetic in Xₖ would bound every column by Xₖ,
which fails at k+1. Thus

    “Every world has a successor”
    does not entail
    “One world contains an infinite record of successive extensions.”

Here an extension means a parameter computing the previous parameter and
a valid bound for its universal tree. The statement about one real uses
coded columns, not an external sequence. All of S embeds as reals in the
full standard model, where countable sequences of these choices do exist.

## 6. Proof status and next question

Run [`lean Split.lean`](Split.lean) with Lean 4.36.0. The finite-menu recovery argument
is checked for an abstract binary splitting rule, in both the local and
whole-witness versions. Lean is used in its standard metatheory. This
does not formally verify a proof inside RCA₀. The coding, weak-base
strength, admissible-set comparison and β-model arguments are paper
proofs. See [Coded sets](CodedSets.md) for the set interpretation.

[Note 11](CodedSets.md) analyzes the recorded-chain question in β-models.
[Note 12](Bounds.md) shows that the jump in the general recovery bound
cannot always be omitted.
