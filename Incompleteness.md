# What remains undecided after infinitely many observations?

Research note 01 · 2026-12-12 · [Index](INDEX.md)

Fix a consistent computably enumerable (c.e.) classical first-order theory
T extending Robinson arithmetic Q in the language of arithmetic. An observation
is a sentence. A world is a complete consistent extension of T. Different
worlds can disagree about arithmetic, so this is about provability across
extensions, with no assumption of truth in the standard natural numbers.

**Main result of this note.** Suppose the observations p₀,p₁,… are computable
and their feasible finite answer strings can be enumerated effectively. One
can compute a single sentence r such that every feasible infinite answer
sequence is compatible both with r and with ¬r. In fact one can add an entire
computable sequence of freely assignable bits over every such sequence.

This is a corollary of Mostowski's simultaneous incompleteness theorem and
compactness. No priority claim is made. The quantifier order matters. We get
one r before anyone chooses an infinite branch.

## 1. Two kinds of diagonal argument

For rows fᵢ : J → Y, schedule a set of rows at each column j. If every row
is scheduled somewhere and d(j) avoids the values of all rows scheduled
there, then d differs from every row. Proof: use a scheduled column for that
row. The substance lies in constructing d in the desired class.

* **Cantor.** For f : I → (I → Prop), schedule just j at j and take
  d(j) = ¬fⱼ(j). No proposition is equivalent to its negation. Thus no list
  indexed by I covers all predicates on I. This also works for empty I.
* **Natural growth.** For fᵢ : ℕ → ℕ schedule i ≤ j and take
  d(j) = 1 + max { fᵢ(j) | i ≤ j }. This beats each row at every later
  column. It uses strict successor. It would be circular to claim that this
  construction explains why the naturals have no largest element.
* **Arithmetic.** A proof search can give a partial Boolean answer. Flipping
  every answer need not yield a total computable function. Instead one
  constructs a sentence whose first reported answer would force its opposite.
  Here the escape is an unanswered question in the original language.

The first two share a literal array lemma. The third requires a syntactic
fixed point and effective proof checking. Treating a common intuition as a
single foundation would hide those assumptions.

## 2. The simultaneous step

Let S₀,S₁,… be uniformly c.e. consistent extensions of Q. They can disagree
with one another. We need a sentence independent of each Sᵢ.

For a sentence code x enumerate all proofs in all Sᵢ, with certificates for
enumerated axioms. Give each event a unique natural number by coding its
index, sign, proof and certificates. Let P(x,t) report a proof of x and
N(x,t) a proof of its negation. Use disjoint event codes and primitive
recursive tests represented numeralwise in Q. By the diagonal lemma choose
r with

    Q ⊢ r ↔ ∃t ( N(⌜r⌝,t) ∧ ∀u ≤ t ¬P(⌜r⌝,u) ).

Suppose a first event concerning r exists.

* If it is negative at t, Q verifies the witness and all earlier checks,
  so Q proves r. This contradicts consistency of the reporting theory.
* If it is positive at u, Q refutes each earlier negative event. For any
  candidate t at least u, the positive event at u defeats the bounded clause.
  Thus Q proves ¬r, again contradicting the reporting theory.

For precision in weak Q, write u ≤ t as ∃z (z + u = t). For each fixed
standard numeral k, Q proves that a variable is one of 0,…,k−1 or has the
form z + k, by finitely many predecessor steps. It also proves that u ≤ k
restricts u to the first k+1 numerals. No induction inside Q is required.
We never take the union of the Sᵢ as a consistent theory. The construction
is uniform in the proof enumerator. This is the Mostowski argument in the
setting needed here.

## 3. A common independent sentence over every branch

Write pᵢ¹ = pᵢ and pᵢ⁰ = ¬pᵢ. For a finite binary string s define

    Tₛ = T + { pᵢˢ⁽ⁱ⁾ | i < length(s) }.
    V = { s | Tₛ is consistent }.

Inconsistency is c.e. by proof search. Thus the extra hypothesis that V is
c.e. is equivalent here to decidability of V. A sequence is feasible if all
its prefixes are in V. By compactness this means it occurs in a world.

Enumerate Tₛ for s in V. Apply §2 once to this entire family. For every
feasible s, both Tₛ + r and Tₛ + ¬r are consistent by the deduction theorem.
Fix any feasible infinite a, even a noncomputable one. A contradiction after
adjoining r to all its answers would use only finitely many answers, hence
already contradict some prefix result. The same holds for ¬r. Extend both
theories to complete consistent worlds by the Lindenbaum lemma.

**Iteration.** After obtaining r₀,…,rₖ₋₁, enumerate all Tₛ with s in V
and all 2ᵏ assignments to these k sentences. Each theory is consistent by
induction. Apply §2 again. Compactness now gives, for every feasible a and
every b in {0,1}^ℕ, a world answering p by a and r by b. In particular each
original answer sequence has continuum many completions. There are at most
continuum many because the language is countable. The algorithm uses an
enumerator for V. It need not recognize whether a proposed input satisfies
the hypotheses.

**Special case.** Start with pᵢ all tautologies. The iteration produces a
computable independent sequence. Feed that sequence back in as p. Now V is
the full binary tree. Even after specifying every bit of this infinite
independent sequence, the same new question remains open across all branches.

## 4. The parity experiment inside arithmetic

Take n ≥ 1 of the new r bits. Let E and O assert even and odd parity,
respectively, using finite Boolean combinations. For any feasible a, both
T plus all answers a plus E and its odd counterpart are consistent. They
are incompatible with one another. Nevertheless, on any proper subset of
the n designated bits they permit exactly the same answer patterns. Fix
all but one bit arbitrarily, then choose the last bit to give the desired
parity. This remains true after fixing the entire old observation sequence.

For n = 3 the two lists are 000, 011, 101, 110 and 001, 010, 100, 111.
A single unrestricted query E separates the classes. The dimension therefore
depends on the permitted coordinates.

**A limit that fails.** Two different closed subsets of binary sequence
space cannot have identical projections on every finite prefix. A point
outside a closed set has a finite prefix cylinder disjoint from it. Model
classes given by first-order axioms project to closed answer sets by
compactness. So infinite parity invisible to every finite prefix cannot
separate two different such projected sets. Section 3 gives two classes
with the *same* projection and different worlds above each point. There is
no conflict. For nonclosed sets, eventually-zero and eventually-one streams
give disjoint examples with identical finite projections.

## 5. Why effectiveness matters

List all sentences as observations. Each infinite feasible pattern determines
a unique world. The list is computable, but its feasible prefix tree cannot
be c.e. by §3. Even restricting attention to independent observations does
not remove the issue if their enumeration can be noncomputable.

**Maximal independent family.** Scan all sentences, retaining a sentence
exactly when every finite assignment to the enlarged family remains consistent
over T. At each finite step this uses finitely many consistency questions,
so a halting oracle suffices. Every rejected sentence has a permanent finite
witness to rejection. The resulting family is maximal and infinite, since
§2 splits any finite independent family. No single new sentence splits
every branch. This does not say that every branch is complete.

**Lower bound.** From any enumeration of a maximal independent family one
can compute a separator of the theorems and refutations of T. Given φ,
dovetail proof searches over all finite signed assignments to the enumerated
sentences until one extension proves φ or ¬φ. Maximality ensures success
(otherwise φ could be freely added, and members themselves are decided by
a one-bit assignment). Consistency of every assignment ensures agreement
with T wherever T decides φ. Different witnesses can disagree for other φ.
The separator need not be deductively closed. Such a separator cannot be
computable: apply the diagonal lemma to the negation of its numeralwise
represented positive test in Q. Either computed answer forces the opposite
proof in Q. This independently rules out a computable maximal enumeration.

### Exact oracle bound

For each fixed T as above, the following are equivalent for an oracle A.

1. A computes an enumeration of a maximal independent family over T.
2. A computes a separator for the theorems and refutations of T.
3. A computes a binary diagonally noncomputable function d. For a standard
   acceptable numbering of partial computable functions, d(e) differs from
   ϕₑ(e) whenever the latter halts.
4. A computes a complete consistent extension C of T.

These are PA degrees. This derivation does not settle priority in the
literature. The lower bound above proves 1 → 2.

**2 → 3.** Let Hₑ say that machine e on input e halts with output 1,
using a deterministic computation predicate with no steps after halting.
If it actually outputs 1, Q proves Hₑ. If it outputs 0, Q proves ¬Hₑ by
checking the finite run and excluding later first halts, exactly as in §2
(use the first-event formula with output 0 blocking output 1). Apply the
separator to Hₑ and complement its bit. Other outputs impose no restriction
on a binary d.

**3 → 4.** Scan sentences φ in order. Given the finite decisions so far,
compute an index e of a program ignoring its input that searches for a
contradiction over T plus those decisions and either signed choice for φ.
It outputs the first inconsistent choice's bit. At most one choice is bad.
Therefore choosing d(e) preserves consistency whether or not the program
halts. The resulting complete answer sequence computes C.

**4 → 1, with a prescribed complete branch.** Maintain an independent list
q₀,…,qₙ₋₁ all belonging to C. Let B be their conjunction (initially true).
For the next sentence φₙ in a list of all sentences, let L be its sign in C.
Use §2 to find a sentence splitting all current finite cells. Orient its
sign R to belong to C. Set

    qₙ = R ∧ (B → L).

Outside the all-positive cell, qₙ agrees with R, hence splits every such
cell. Inside B, C witnesses the positive answer, and the consistent cell
B ∧ ¬R witnesses the negative answer. Independence is preserved. The
all-positive branch now forces L. Thus its only completion is C. Any
candidate additional sentence occurs as some φₙ and already has one of its
signs forced on a finite cell, precluding independence. This proves
maximality. In fact the enumeration and C compute each other since the
positive branch decides every sentence by proof search.

**Stronger variant.** Use d from 3 to choose an admissible sign Lₛ of φₙ
over each old cell s together with the positive splitter R. Replace
(B → L) by the conjunction of (cellₛ → Lₛ) over all old cells. The same
two witnesses work cell by cell. For every sentence, every cell at its
stage has a subcell deciding it. Schedule each sentence infinitely often.
Every bit stream taking the positive answer infinitely often then determines
a unique completion. This illustrates how strongly the conclusion of §3
can fail without effective enumeration of the observations.

**Sharper boundary.** Suppose even one finite cell B has unique completions
on every stream through it. For each φ, some finite level below B decides
φ on every subcell. Otherwise the finitely branching tree of undecided
subcells has an infinite branch, on which both signs remain consistent by
compactness. Search for this level by dovetailing finite proof certificates.
Independence guarantees every subcell is consistent. Thus T+B proves φ
exactly when all signs at that level are positive. The enumeration computes
the theorem set of T+B, with B hardcoded. It therefore computes the halting
problem: this c.e. theorem set computes a binary DNC function by 2 → 3, so
apply the c.e. PA-degree completeness theorem (survey below, theorem 3.18).

Conversely a halting oracle can split every cell by the next sentence
whenever both signs are consistent there and use a fresh independent
sentence otherwise. Combine the local splitters by a finite disjunction
of their conjunctions with their cells. Every stream then has a unique
completion. Thus below the halting degree in the sense of not computing
the halting problem, ambiguous streams must be dense. In the stronger
variant they are also at most countable. For such an oracle the ambiguous
set is therefore countably infinite and dense, while the uniquely resolved
streams include every stream with infinitely many ones.

**Next question.** Which countable dense sets of exceptional streams can be
prescribed by a given PA oracle that does not compute the halting problem?
This question is a direction for literature review, with no claim of novelty.

## 6. Verification and sources

Run [`lean Escape.lean`](Escape.lean) with Lean 4.36.0 and its standard library.
The file proves the scheduled array lemma, Cantor, eventual domination,
unique parity completion, the local cell refinement step, the abstract first-event contradiction, and the
compactness implication given its hypotheses. Arithmetic coding, the
diagonal lemma, logical compactness and the oracle arguments remain paper
proofs. No new foundational axiom is assumed.

* [Lawvere, Diagonal Arguments and Cartesian Closed Categories](https://www.its.caltech.edu/~matilde/LawvereDiagonalArgCartesianClosedCats.pdf)
  and [Yanofsky, A Universal Approach](https://arxiv.org/abs/math/0305282)
  provide the fixed-point background.
* [Karimi and Salehi, Diagonalizing by Fixed-Points, theorem 5.1](https://arxiv.org/pdf/1303.0730#page=11)
  gives the eventual domination example.
* [Gödel's Incompleteness Theorems, §§2–3](https://plato.stanford.edu/entries/goedel-incompleteness/)
  covers the arithmetic assumptions and diagonal lemma.
* [Kurahashi and Visser, Pour-El's Landscape, p. 368](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/9886CF7A2DB55213D7EAF0B7B72D1615/S107989862400026Xa.pdf/pourels_landscape.pdf#page=7)
  discusses Mostowski's simultaneous theorem and related notions.
* [Hierarchical Incompleteness Results, p. 635](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/CA58D32AAC05DA9CE5285ED318CDC596/S1755020321000307a.pdf/div-class-title-hierarchical-incompleteness-results-for-arithmetically-definable-extensions-of-fragments-of-arithmetic-div.pdf#page=12)
  discusses independent formulas and simultaneous independence.
* [Survey on reverse mathematics and computability, p. 33](https://www.math.uchicago.edu/~drh/Papers/Papers/rm.pdf#page=33)
  reviews PA degrees, binary DNC functions and separators.
