# Can a world describe its own ordinal limit?

Research note 09 · [Previous note](Ordinal.md) · [Index](INDEX.md)

**Answer in the model below.** Yes as a definable condition on natural
numbers. No as a single internal set collecting all its answers. One
computable observer system works for all public streams A. Within each
fiber, asking whether particular marked observers survive every derivative
has exactly the degree of the hyperjump of A.

This conclusion depends on a choice of what counts as an internal set.
The six observation axioms alone do not specify a set-theoretic universe.
The hyperjump and admissibility results used here are classical. The
construction connects them to the marked points of our observer model.

## 1. Which world, which language?

Retain the product model of [note 05](Internal.md). A is a public binary
stream. For this note the sets available to the observer are those in

    α_A = ω₁^A,       M_A = L_{α_A}[A].

Here α_A is the supremum of the order types of A-computable well-orders.
M_A is the least admissible level above ω relative to A, a transitive
model of Kripke–Platek set theory with infinity. Its reals are precisely
the sets of integers hyperarithmetic in A. See [Chan, Harrison-Trainor
and Marks, §2](https://arxiv.org/pdf/1712.00847#page=3).

Inside M_A the formula “ξ is an ordinal” ranges over all ξ < α_A.
The ordinal α_A itself is not an element. No set of ordinals in M_A
is cofinal in α_A, since taking its union and successor would give an
internal upper bound. In particular no program with oracle A computes
a well-order of type α_A. These statements allow definitions quantifying
over all internal ordinals. They do not give a name for the height as
an internal ordinal.

A crucial distinction is between a tree code (a real coding finite
strings) and the set of all its external infinite paths. We use tree
codes throughout. M_A need not contain the latter set or all its paths.

## 2. A single point tests a whole tree

Let T be a tree of finite sequences of natural numbers, with the empty
node included. It can branch infinitely. Construct a closed space P(T)
of streams over three symbols, blank, marker 0 and marker 1.

* Ignore the initial blanks. The first marker starts the record.
* Each later marker completes one natural number, the number of blanks
  since the preceding marker. Require each completed finite list to lie in T.
* A marker's bit is free. Blanks may continue forever, even after the last
  possible extension. The all-blank record r always belongs.

For computable T, violations have finite computable witnesses. Encode the
symbols by 00, 01 and 10 to obtain a closed binary presentation. The
marked point r becomes the computable all-zero stream.

Let K(P) be the perfect kernel. In a closed subspace of Cantor space it
is the greatest fixed point of the relative derivative D. Equivalently it
is the union of the subsets without isolated points. Every such subset
survives by transfinite induction, and the stabilized derivative itself
is such a subset.

**Marked-point lemma.**

    r ∈ K(P(T))    ⇔    T has an infinite path.

If a path exists, encode it with infinitely many markers. The union of
all valid infinitely marked records with r has no isolated points.
Flip a sufficiently late marker bit to get a neighbor of an infinite
record. Delay the initial marker to get neighbors of r.

Conversely, if there is no path, every valid record has only finitely
many markers. There are countably many, so there is no nonempty perfect
kernel. A direct alternative proof takes a subset with no isolated points,
then repeatedly freezes a longer prefix containing a fresh marker.
If the current record has only blanks beyond the frozen prefix, choose a
different record agreeing there. Its tail must contain a marker. The
limit is valid by closedness and has infinitely many markers, yielding
a path. This is the proof used in Lean.

The use of trees on natural numbers matters. For finitely branching
binary trees, mere path existence reduces to existence of nodes at every
finite depth and would not give the required complexity.

## 3. One computable evaluator and all public streams

Use an effective family Tₑᴬ of trees on natural numbers with uniformly
A-decidable finite membership, whose well-founded index set WF(A) is a
standard complete Π¹₁(A) set. For example use primitive recursive tree
tests with oracle A, closing under the prefix condition and retaining
the empty node. Completeness follows from the recursive-tree normal
form for analytic predicates. We take WF(A) as the real representing
the hyperjump of A. The complement IF(A) has the same Turing degree.

For every A take the tagged union

    V_A = {000…} ∪ ⋃ₑ 0ᵉ1 P(Tₑᴬ),      rₑ = 0ᵉ1 000… .

Here P is in binary code. The tags are clopen relative to the union, so
the kernel on a tag is exactly the kernel of its copy. By the lemma,

    R_A = {e | rₑ ∈ K(V_A)} = IF(A).

Thus even the answers about this fixed computable list of points compute
the hyperjump. No assumption about supplying arbitrary real inputs is
needed. For comparison, the usual kernel support code (prefixes whose
cylinders meet the kernel) has the same degree: hitting a clopen region
is equivalent to there being a binary splitting system of extendible
strings in that region, an analytic predicate. Conversely rₑ belongs
exactly when its tag meets the kernel by the same lemma.

To include the exact stabilization example of [note 08](Ordinal.md),
put V_A in the 0-tag and the universal A-effectively closed class U_A
of that note in the 1-tag. Write Z_A for the combined class. Prefix
the marked points by 0. The relative Kreisel bound and the universal
tag give stabilization exactly at α_A. Its marked-point answers stay
unchanged. Only derivatives *inside the fixed public fiber* are used.

**Uniform implementation.** Interleave each point of Z_A with zeros at
all even positions of the hidden stream. Call the resulting fiber B_A.
The relation z ∈ B_A is effectively closed jointly in (A,z): all tree
violations, including those in the universal tag, have finite witnesses
using finitely many oracle bits. Every B_A contains the zero stream.

At step n check that hidden bit 2n is zero and simulate n steps of the
exclusion test for Z_A on the odd bits with oracle A. On the first failure
run the n-th clopen test on the target. If there is no failure, stay
silent. Every n occurs in each fiber by using all-zero odd bits and
placing the first even 1 at position 2n. Finite evidence, universality
and density of total observers follow. The evaluator is computable as
a partial operation. Its finite code does not contain a hyperjump oracle.
We have used one evaluator, not a separately hardcoded one for each A.

## 4. Internal definition versus internal set

Let C_A be the finite-string code of B_A and let bₑ be the interleaved
marked point. Both are available in M_A. For each internal ordinal ξ,
M_A can construct the tree of prefixes meeting D^ξ(B_A). The procedure
is absolute between M_A and the external universe:

1. Start from an A-computable binary tree for the effectively closed
   class, pruning by existence of extensions to every finite length.
2. Given the pruned tree for a closed set, keep a cylinder precisely if
   it contains infinitely many paths. In tree terms, for every k there
   are k pairwise incompatible extensions in the pruned tree. Compactness
   makes this equivalent to containing a nonisolated point.
3. At a limit take the intersection of the preceding pruned trees.
   Compactness inside each cylinder justifies the intersection rule.

These steps use bounded set quantifiers over codes and ω. Admissible
recursion along any internal ordinal produces the corresponding sequence
of codes. External induction verifies the same codes, without assuming
that M_A contains all external paths. The initial tree can be obtained
by rejecting a length-n string when an exclusion is witnessed within n
steps using only that prefix.

Define the internal condition Φ(e) to mean that there is **no** ordinal
ξ and valid stage computation through ξ in which some prefix of bₑ is
absent from the final code. Its negation has a set-sized witness verified
by bounded quantifiers, so Φ is Π₁ over M_A. From stabilization at α_A
and intersection at the limit,

    M_A ⊨ Φ(e)    ⇔    e ∈ R_A.

Yet R_A does not belong to M_A. Its complement is the hyperjump, which
is not hyperarithmetic in A. In particular the whole sequence of marked
answers and the kernel support code are unavailable as reals of M_A.
This does not violate separation in KP. The separation scheme for bounded
formulas does not assemble an arbitrary Π₁ definition. Compare the
[admissibility and hyperjump discussion in Lutz and Walsh](https://arxiv.org/abs/1909.10603).

**A witness gap.** Some marked point survives every internal stage,
but M_A contains no perfect binary splitting system witnessing survival
in its tag. Indeed existence of such a system is Σ₁ over M_A, with
bounded checks on its tree code. A witnessed system is externally sound.
If it witnessed every positive case then Φ would have both Σ₁ and Π₁
definitions over M_A. By Δ₁ separation its extension R_A would be in M_A,
a contradiction. Here the tag construction ensures that a perfect subset
anywhere in the tag is equivalent to survival of its marked point.
The familiar external equivalence of these tests cannot simply be assumed
inside the smaller universe.

## 5. How much stronger must a world be?

Suppose A belongs to M_B, so that the second universe can already use
the original parameter. Then

    R_A ∈ M_B    ⇔    ω₁^A < ω₁^B.

For sufficiency, α_A is now an internal ordinal of M_B. Run the same
tree recursion through that ordinal. Reading all marked answers from the
resulting code is arithmetic. For necessity, if M_B contains R_A it also
contains WF(A). With A and WF(A) one can decide which program indices
give total A-computable well-orders: this is a Π¹₁(A) condition. Form
their ordinal sum in increasing index order, skipping other indices.
This real codes an actual well-order of type at least α_A. Its code is
hyperarithmetic in B, so its type is strictly below ω₁^B by effective
boundedness. This argument is the relative horizon comparison underlying
Spector's theorem. It concerns hyperarithmetic access, not necessarily
direct computation by B alone.

In particular, changing A to A′ raises its Turing degree but leaves α_A
unchanged. The uniform join of all finite jumps also leaves it unchanged:
both are hyperarithmetic in A and compute A. Supplying WF(A) together
with A strictly raises the ordinal bound. None of this lets the larger
universe collect *its own* answer set R_B.

## 6. Scope and verification

Run [`lean Horizon.lean`](Horizon.lean) with Lean 4.36.0. It proves the marked-point
criterion for a closed stream class stable under initial padding and
marker-bit changes, including the infinite-marker extraction by a limit
of prefixes. It also checks the greatest-fixed-point statement. The
decoder from marker gaps to tree paths, effective universality, admissible
recursion, separation and degree arguments are paper proofs.

The connection of perfect kernels with Π¹₁ comprehension is established
prior work. See [Cipriani, Marcone and Valenti](https://arxiv.org/abs/2210.15556).
For the derivative bound see [Cenzer and Remmel, theorem 4.1.4](https://people.clas.ufl.edu/cenzer/files/Closed-Sets-Book-2017.pdf#page=127).
No claim of priority is made for the marked-point presentation.
