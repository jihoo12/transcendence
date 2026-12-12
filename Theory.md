# Observation, extension and collection

Research note 16 · Axiomatic draft 0.2 · [Index](INDEX.md)

Imagine that every finite question about a record has an answer. There
is still a question about the whole record. Could a distinction survive
arbitrarily many rounds of further distinctions, with both answers always
leaving that possibility open?

For example, put a 1 somewhere on an otherwise blank tape, or leave the
entire tape blank. Every finite observation of the blank tape permits
another answer later. Once a 1 appears there is only one continuation.
Removing the isolated tapes leaves the blank tape alone, and a second
round removes it too. If any number of 1s are allowed, every tape survives
every round. The blank tape has identical individual bits in both examples.
The difference lies in the space of alternatives.

We give two rules for adding information. The first bounds how long we
must wait for sustainable distinctions. The second collects solutions to
countably many problems asking for the disappearance of a marked point.
The second implies the first. Its significance for sets is that it supplies
exactly the missing bounded collection rule in a specified graph universe.

## 1. Language and background

Use classical two-sorted arithmetic. Numbers index positions, programs
and finite strings. A real is a set of numbers, read as an infinite binary
sequence. A computable pairing function lets a real Z store columns Z[n]
with bit i of column n given by Z(⟨n,i⟩). Functions on numbers are coded by their graphs.

Our base RCA₀ includes elementary arithmetic, induction for existential
number formulas with bounded matrix and comprehension for predicates with
equivalent existential and universal number definitions. Real parameters
are allowed. ACA₀ adds sets defined using arbitrary number quantifiers.
A Π¹₁ predicate has a universal real block followed by a number formula,
Σ¹₁ uses an existential block, and Σ¹₂ starts with an existential real
block followed by a Π¹₁ condition. A comprehension scheme forms the set of
numbers satisfying a predicate. Δ¹₂ comprehension requires Σ¹₂ definitions
of both the predicate and its complement.

A world A supplies the reals computable using A as oracle. B extends A
when it computes A. For any new answer Z we can keep A by taking the
interleaved real A ⊕ Z. The quantifiers of an axiom range over the ambient
model, which may have many worlds. Requiring Z to be computable in A
would change the theory.

## 2. Sustainable observation

A binary tree is a prefix-closed set of finite bit strings. A prefix s is
live if it belongs to a set of tree nodes in which each node has two
incompatible longer extensions in the set. Call such a set a witness.
The live nodes describe non-exhaustion under repeated branching. We do
not postulate that any particular input must be live.

In ordinary Cantor space the perfect kernel of a closed set is its largest
closed subset without isolated points. A live cylinder meets this kernel.
Indeed, iterating the two choices gives a closed copy of Cantor space.
Conversely prefixes meeting the kernel give the required witness. This
topological explanation uses ordinary external mathematics. The formula
for liveness only quantifies over coded witnesses.

**WE.** For each binary tree there is a strictly increasing function b with
b(k) > k such that each live node has a witness in which each node of
length k splits by length b(k). All nodes of the same length share a
deadline. Different starting nodes may use different witnesses.

[The proof in note 10](Worlds.md) gives RCA₀ + WE = Π¹₁-CA₀. For a
universal input relative to A, the deadlines together with A compute
the ordinary jump A′. A further jump of the joined information suffices
to answer all A-recursive tree well-foundedness questions. In general
that extra jump cannot be dropped, as [note 12](Bounds.md) shows.
Thus a universal input forces a strict extension even though a particular
trivial tree might need no extra information.

## 3. A single additional sentence

A table A accepts triples (n,s,t) with s binary and t a finite list of
natural numbers of the same length. At request n and proposed solution X
include the empty list in T(A,n,X). Include a nonempty t if for every
1 ≤ k ≤ length(t) the table accepts (n,X restricted to k,t restricted to k).

    Vanish(A,n,X)  ⇔  ∀ g : ℕ → ℕ  ∃ k > 0  (g restricted to k ∉ T(A,n,X)).

To see the mark, write blanks and markers of two colors. Ignore initial
blanks. After the first marker each successive marker finishes a number,
the number of intervening blanks. Require each completed list to be in T.
The first rejected list rules out a record by a finite test. Encode the
three symbols by 00, 01, 10. The mark is the all-blank record.

If g is a path, start arbitrarily late and use its gaps, freely varying
colors. Together with the mark these records form a closed set without
isolated points. If there is no path, each record has finitely many markers,
so the space is countable and has empty perfect kernel. This proves the
ordinary reading of Vanish as disappearance from the kernel. See
[note 09](Horizon.md). The sentence below uses the displayed path formula
even in models that miss external paths.

**Collection of disappearing marks (CM).**

    ∀ A ((∀ n ∃ X Vanish(A,n,X)) → ∃ Z ∀ n Vanish(A,n,Z[n])).

One may choose a different X for each request. There is no obligation to
decide which requests succeed when the premise fails. A fixed enumeration
of already designated X's would make the choice trivial.

## 4. Calibration over RCA₀

**Theorem.** CM is equivalent over the base to countable Π¹₁ choice,
countable Σ¹₂ choice and Δ¹₂ comprehension. In particular WE is redundant
in the stronger draft.

1. CM gives ACA₀. Fix an oracle H. On request n read X(0) as a claim
   about whether program n on input n halts relative to H. For a claim
   of halting accept a nonempty node at length k if the program has not
   halted by step k. For a claim of divergence accept it if the program
   has halted by step t(0). These bounded tests give a table in the base.
   A wrong claim gives a path, constant with a sufficiently large value
   in the second case. A correct claim gives none. Excluded middle gives
   a solution separately for each n. The first bits of the resulting
   columns give the jump of H. Closure under jump gives ACA₀.
2. Over ACA₀ the tree normal form writes the negation of any Π¹₁
   predicate P(n,X) as existence of a path through a tree recursive in
   n,X and fixed parameters. In detail, pack the existential real and
   Skolem functions for existential number quantifiers into g. Universal
   number tests on g must all succeed. Least witnesses for the finite
   quantifier pattern exist by arithmetic comprehension with the given
   real. At length k simulate the first k tests for k steps, deferring
   queries beyond the supplied prefixes of g and X. Reject on any
   witnessed failure. Each actual failure is eventually seen. This
   gives a single table with Vanish equivalent to P. CM now gives
   countable Π¹₁ choice. The converse uses Vanish directly.
3. A leading existential real can be paired into the answer. This gives
   Σ¹₂ choice. For complementary Σ¹₂ definitions choose a bit and a
   certificate for the indicated side at each n. Reading the bits gives
   Δ¹₂ comprehension, which includes Π¹₁ comprehension.
4. For the converse use the classical coanalytic uniformization theorem
   formalizable in Π¹₁-CA₀. Uniformize the total Π¹₁ relation on pairs
   (n,X) to a Π¹₁ subrelation giving exactly one X per n. Each bit value
   now has a Σ¹₂ definition by existentially quantifying that X.
   Δ¹₂ comprehension collects all the bits.

For the background results see [Simpson, §§I.6, I.11 and the discussion
of VI.2 and VII.6](https://sgslogic.net/t20/sosoa/chapter1.pdf).
The strength comparison uses established choice and uniformization
theorems. The proposed formulation is the finite table and its marked
observation semantics.

## 5. Which set theory does this buy?

Let S be a β-model of RCA₀. Its numbers are standard and it is correct
about existence of paths through trees of natural-number strings it
codes. Equivalently one can use correctness for analytic sentences with
parameters here. To pass from path correctness to arithmetic comprehension
first reflect an external jump together with halting times for its positive
bits via a recursive tree of finite guesses. Check negative bits for k
steps at stage k. Then apply the normal form above.

For each S-coded well-founded directed graph on a subset of the natural
numbers, interpret a node as the set of values of its children. Take all
these values as V(S), with ordinary membership. This is a transitive
universe whose subsets of ω are exactly S.

**Semantic theorem.** For every such S,

    S satisfies CM   ⇔   V(S) satisfies Kripke–Platek set theory with infinity.

Here KP includes separation and collection for formulas whose quantifiers
are bounded by sets. Collection says that if every member of a given set
has a witness, a single set suffices to contain some witness for each.

For the forward implication §4 supplies the hypothesis of
[note 15](Admissibility.md). To recall the mechanism, a bounded test on
graph values uses an exact equality table for the combined graph. A
witness graph with a correct table is subject to a Π¹₁ condition including
well-foundedness. Choose such graphs simultaneously for the children of
a root and attach their witness roots below a fresh node.

For the reverse implication the weaker initial assumption on S suffices.
For each well-founded graph the actual equality relation on nodes obeys
the arithmetic equations matching children in both directions. Existence
of a solution is analytic and reflects to S. Induction on the well-founded
graph gives uniqueness. This works for any available combined graph,
including all descendants of a collecting set. Thus equality and bounded
tests can be used as in [note 11](CodedSets.md) without initially assuming
Π¹₁ comprehension. For each successful request, rank T(A,n,X) by the
initial segments of its Kleene–Brouwer well-order. These graphs are
arithmetically available. Verification of X and the ordinal ranking is
bounded with ω and its arithmetic operations supplied as set parameters.
KP collects the certificates. Using the equality table, search the
collecting graph for the first valid certificate per n and read its X
by arithmetic comprehension. This gives CM.

The hypothesis on S matters. In a β-model even countably many positive
path choices with an arithmetic verification can be bundled externally
and reflected by a single analytic sentence. A family of well-foundedness
tests has no such immediate argument. [Note 15](Admissibility.md) gives
a β-model satisfying WE and failing CM. Moreover V(S) lacks a power set
of ω, since each nonempty set there is internally enumerable and diagonal
subsets exist. The graph interpretation therefore stops short of ZFC.

A close precedent is [Sato, Lemma 57 and Corollary 58](https://home.inf.unibe.ch/ltg/publications/2015/sat15b.pdf#page=29).
[Remark 62](https://home.inf.unibe.ch/ltg/publications/2015/sat15b.pdf#page=31)
discusses Simpson's mutual interpretation with a set theory denoted
KPβᵣ. Our equivalence concerns ordinary KP in one specified V(S) for
each externally correct S. It establishes no equiconsistency claim for
unrestricted models.

## 6. Status

These are paper proofs. [Graphs.lean](Graphs.lean) and
[Collection.lean](Collection.lean) check component arguments from the
preceding notes. Neither the reversal nor the interpretation in this
draft has been formalized end to end. [Note 17](Density.md) tests which
parts survive if requests are finite observations of one shared space.
