# Individual ordinal codes without a bounding world

Research note 21 · [Translation lemma](Closure.md) · [Index](INDEX.md)

**Theorem (paper proof in ZFC).** There is a countable Turing ideal M
with the following properties.

1. M omits 0′ and contains no diagonally nonrecursive function, even
   with arbitrary natural outputs. It fails weak König's lemma.
2. M ⊊ J(M) = Def(M). The larger ideal is a β-model of full second-order
   arithmetic, even satisfying comprehension with a predicate for M.
3. A fixed parameter-free formula P(n,X) over M has a solution for every
   n. Its solutions are real codes for genuine well-orders. For every
   B in M there is an n for which **no** solution is computable from B.

Property 3 rules out even nonuniform individual reductions to a common
world. Thus all definable numerical experiments of [note 19](Limits.md)
can succeed while full Dense fails. The same example refutes the converse
to the arithmetic experiment result for any class of predicates that
can express this P and its last-marker coding. We make no inference here
about the much smaller Σ⁰₃ fragment.

The ordinal obstruction is the classical Feferman–Levy one described in
[note 20](Closure.md). The extra construction interleaves collapses with
coding by eventually constant rows, keeping the lower worlds weak.
This is an application of standard forcing methods. No novelty claim
is made for the general method or the exact combination.

## 1. Where the two ideals come from

Work first by set forcing over L. Write κᵢ for the ith infinite cardinal
of L, starting at ω, and λ = supᵢ κᵢ. Use an ω-length finite-support
iteration, in blocks i = 1,2,… . Let V₀ = L. At block i do the following.

* Force with finite partial functions from ω to κᵢ ordered by extension.
  The generic union is onto. Call the resulting intermediate universe Uᵢ.
* In Uᵢ take the finite-support product of Qᵣ over all pairs (r,j)
  with r a real of Uᵢ and j a natural number. Each pair has a separate
  coordinate. Call the extension Vᵢ.

A condition of Qᵣ gives finitely many bits of a binary matrix and locks
finitely many rows. A lock (e,t) prescribes bit r(e) at every position
s ≥ t in row e. Require consistency, at most one lock per row, and
preservation of all existing commitments under extension. Every bit
can be decided and every row eventually locked by dense requirements.
Write Y for any resulting coordinate matrix. Its row limits recover r,
so r ≤ₜ Y′ by the elementary limit argument of note 19.

Each Qᵣ is countable. The product has the countable chain condition.
From uncountably many finite supports take an uncountable Δ-system
and thin to a fixed assignment on its finite root. Two remaining
conditions are compatible. At the start of block i the first uncountable
cardinal is κᵢ. The collapse has size κᵢ, hence preserves cardinals
above κᵢ by the chain condition at κᵢ₊₁. The product preserves them too.
By induction ω₁ of Vᵢ is κᵢ₊₁, with all higher L-cardinals preserved.
No assertion about the final extension's ω₁ is needed.

In the full generic extension put

    N = union of the reals of the finite stages Vᵢ,
    M = all reals computable from finite joins of coordinate matrices Y.

The empty join is allowed. Every finite join occurs at a finite stage.
Since that stage is closed under ordinary jump, J(M) ⊆ N. Conversely
each real of Vᵢ is a coordinate index in Uᵢ₊₁. Its coding matrix proves
N ⊆ J(M).

N is β-correct. A tree coded at a finite stage has there either a path
or an ordinal ranking, and both witnesses remain valid in the full
extension. This argument also gives correctness for well-order codes.

## 2. Why the lower ideal stays weak

Fix a computable tree T on natural-number strings with no computable
path. Induct on blocks to show that no finite join of matrices computes
a path. Let H join the older coordinates of such a tuple. In Uᵢ it
still computes no path, since the computations and numbers are unchanged.
The new coordinates constitute a finite product generic over Uᵢ.
This applies to every finite tuple of distinct indices of that product,
even if the tuple is selected later. Its finite list of indices already
belongs to Uᵢ.

Fix one program and an initial condition of this finite product. Its
locked rows constrain infinitely many bits, but only finitely many row
numbers, thresholds and constant values occur. Hardwire these integers.
Compatibility of extra finite bit assignments is decidable without the
index reals. Use only bit extensions during the following search.

* If some extension secures an output prefix outside T, retain it.
* Otherwise, if some extension blocks all finite convergences at an
  input, retain that extension.
* If neither happens, use H to search for nested finite bit assignments
  securing longer and longer output prefixes. Each search terminates,
  and every resulting prefix belongs to T. This computes a path in H,
  a contradiction.

Failure secured by either of the first two cases persists under further
locks. In the second case any later convergence would use just finitely
many bits already compatible with the retained assignment. Thus a dense
set of conditions defeats this program. Genericity proves the induction.

Take T to require that output e differ from program e on e whenever
that computation converges, testing for k steps at length k. This gives
the claim about diagonally nonrecursive functions. Restriction to binary
values gives an infinite computable binary tree without a path in M.
The halting set could compute a diagonally nonrecursive function, so
0′ is absent.

## 3. Why definitions cannot escape the finite stages

Fix a definition over M with real parameters in M and choose a finite
stage Vᵢ containing their generating tuples. Work over Vᵢ with the
remaining iteration. The name for M is invariant under the following
tail symmetries.

* At a collapse permute the domain ω of the finite functions.
* At a coding product permute the natural copy numbers j simultaneously
  for every r. Earlier automorphisms act on the names for r as well.

Use the canonical names for the iterands, or their equivalent presentation
by all names forced to be conditions. Each earlier automorphism lifts to
later coordinates by transport of names. The product includes **all**
current reals as indices. The family of coordinate matrices as a set is
preserved, so its finite-join ideal is preserved. Already fixed generators
and the chosen parameters have constant tail names.

For clarity, any two tail conditions p,q can be made compatible by
moving p with such automorphisms. Proceed through their finitely many
active coordinates. Having obtained a common extension on the preceding
segment, strengthen it to decide the two finite sets of domain integers
or copy numbers in use at the next coordinate. A ground permutation
moves the first set off the second. Lift this move through the remaining
names and take the union at this coordinate. Strengthenings on earlier
segments are harmless since later moves fix them. This proves weak
homogeneity for the invariant statements at issue.

For each numeral n no two tail conditions can force opposite answers
to the given definition. Otherwise moving the first to be compatible
with the second preserves its assertion about M, a contradiction.
Decisions are dense. Therefore the top tail condition decides the
answer. Separation using the forcing relation in Vᵢ gives the entire
defined real in Vᵢ. We have proved Def(M) ⊆ N. The reverse inclusion
is J(M) ⊆ Def(M). By [note 20](Closure.md), (N,M) satisfies full
comprehension in the expanded language.

## 4. A definable scale of requests

Within N, well-order codes represent exactly the ordinals below λ.
Every smaller ordinal becomes countable at a finite stage. Every code
appears at a finite stage where it is already a well-order if genuine,
so its order type lies below that stage's ω₁.

Here are details on the definability of the scale. On these codes define
a countable ordinal δ to be an L-cardinal if there is no bijection in
a coded constructible level between a smaller ordinal and δ. Quantify
over well-founded extensional countable structures coding levels L_γ
for γ < λ. One concrete verification uses a coded hierarchy through γ,
with the empty base, unions at limits, and precisely the definable
subsets with finite parameters at successor steps. Include satisfaction
tables for the countable structures, checked by the recursive clauses
for finite formulas. Equality, membership, the bijection and the
isomorphisms identifying ordinal codes can all be checked on these
countable diagrams. Well-foundedness is evaluated in N. Induction on
the true well-orders and on formula syntax gives soundness. Conversely
for each γ < λ the level and its construction become countable at a
finite stage, where the diagrams and their tables exist.

This test sees every required counterexample to cardinality. For an
infinite noncardinal δ < λ of L-cardinality μ, a constructible bijection
from μ to δ has hereditary size at most μ in L. It belongs to L at a
level below μ⁺ by condensation, using H_{μ⁺} = L_{μ⁺} in L. In brief,
take an elementary hull of size μ in a sufficiently large constructible
level containing the transitive closure of the bijection pointwise.
Its transitive collapse fixes the bijection and is a constructible
level of size at most μ. See [these notes on the constructible universe,
§5](https://www.logic.univie.ac.at/~vfischer/padillamontani.pdf#page=23).
Here μ⁺ < λ. Genuine L-cardinals admit no constructible counterexample.

Consequently a single formula R(n,X) in N can ask that X code the nth
infinite L-cardinal in this scale, with index 0 for ω. For instance
count the infinite cardinal initial segments strictly below the coded
order, using a finite list of exactly n positions and checking that it
exhausts them. Translate this formula to M by the pair interpretation
of [note 20](Closure.md), using the input X itself as the named real.
Call the resulting formula P(n,X). This step prevents a spurious
well-order test caused by missing paths in M.

## 5. Getting actual codes in M

If a well-order of infinite type α has a code computable from B′,
it has a code computable from B. Here is the elementary argument.
Present the order on ω and approximate its comparison bits by a
B-computable array converging pointwise. Build a B-computable tree of
finite descending lists decorated with proposed stabilization times for
successive comparisons. At length k check each comparison at all times
from its proposed threshold through k, with empty intervals allowed.
Check the same conditions for prefixes. An infinite path would give
a true descending sequence.

Every true finite descending list embeds coherently in this tree by
using the least correct stabilization time for each comparison. Thus
the tree has rank at least α, since a list ending at an element of
position ξ has rank at least ξ by induction. The Kleene–Brouwer order
with descendants first is a B-computable well-order of type at least α.
If it is longer, cut at the element in position α. Its finite integer
code may be hardwired. This is an existence argument for each order
separately. No uniform procedure to find the cut is asserted.

Each κₙ has a code in N = J(M). Applying the argument to its particular
B gives a code in M. Hence every request has a solution. But for any
B in M choose i with B in Vᵢ. Every B-computable well-order has type
strictly below κᵢ₊₁. Request i+1 defeats this B. In fact even a common
bound in N would fail.

## 6. Returning from the forcing extension

The properties in the opening theorem are stated without external
cardinal constants. First take a countable elementary substructure of
the two-sorted M in the forcing extension. Its number sort remains
standard. The scheme J(M) = Def(M) is expressible one formula at a
time by asking for an oracle and index computing its truth bits from
the jump. The common-bound failure uses the fixed translated P.
The interpretation by pairs implies that the smaller jump ideal is
elementary in N, so it remains β-correct by elementarity for path
existence together with correctness of N.

Existence of such a countable example is Σ¹₂. Existentially give an
enumeration of the real domain and satisfaction tables for the countable
structures. The jump ideal can be enumerated using all valid pairs,
using a default zero real for invalid pairs. Its enumeration can be
checked arithmetically. The schemes and satisfaction clauses are
arithmetic in these codes. Correctness for tree paths adds a universal
real quantifier over external paths. Genuine well-foundedness of the
answers can likewise be required universally. [Shoenfield absoluteness,
Theorem 3.1](https://www.cs.auckland.ac.nz/~nies/Students/Grochowicz_Hons_2025.pdf#page=13)
transfers the existence statement back to L and then to the ambient
universe. The ordinal labels in a countable copy are internal to its
test. They need not denote the external constructible cardinals.

## 7. Scope

[Names.lean](Names.lean) isolates the logical translation, and
[Ceilings.lean](Ceilings.lean) checks the stage obstruction and the
compatibility argument behind invariant decisions abstractly. The
forcing construction, rank comparison, absoluteness, model existence
and descriptive complexity of the statement are paper proofs.

## 8. Sharpening the complexity to Π¹₂

The exact ordinal test in §4 is convenient for exposition. A weaker
test gives the same obstruction with an explicit quantifier bound.
Use a binary relation X on ω and impose the following requirements in N.

* X well-orders ω.
* For each ordinary integer k < n, the initial segment below the
  element labelled k has infinite order type and that type is an
  L-cardinal according to §4.

The labels refer to the domain integers, independent of their positions
in the order. These n initial segments have distinct types, forcing the
whole type to be at least κₙ. Conversely start with the code of κₙ from
§5. By a finite permutation put the elements at positions κ₀,…,κₙ₋₁
at labels 0,…,n−1. The resulting order is still computable in the same
world, since all the selected labels are integers and n is finite.
At n = 0 infinitude of the whole order follows from its domain ω.

Here is the quantifier audit. Failure of well-ordering has an existential
real witness or is arithmetic. Failure of infinitude of an indicated
segment is arithmetic. For a noncardinal segment, guess k < n and one
real coding a level diagram as in §4 together with a bijection in the
level between a smaller ordinal and the indicated type. Include an
isomorphism of the segment to its ordinal in the diagram. Concretely,
one can include the level order, a single extensional membership graph,
the domains for each level, and satisfaction tables for those domains.
Require the empty base and unions at limits. At each successor require
that every represented set is a subset of the previous domain defined
there by a formula with finite parameters, and that each such definition
is represented. Require the graph domain to be exhausted by the levels.
The syntax tables, these clauses, extensionality and verification of the
bijection and isomorphism are all arithmetic. Well-foundedness of the
level order and membership graph costs one universal real block. The
witnessing level can always be enlarged below λ to include the ordinal
and bijection. Thus failure has form Σ¹₂, and the test has form Π¹₂ in N.

The test uses no predicate for M. Translating universal and existential
real variables into jump names as in [note 20](Closure.md) keeps the
same real blocks. Pack each index and oracle into one real by a unary
tag and tail. The validity guards and substituted bits are arithmetic.
Every required name is available by closure under finite prefixing.
Use X directly for the input relation. The resulting P*(n,X) is Π¹₂
over M. This is a fixed formula, so the countable transfer of §6 applies
to it as well.

Finally encode P* by the last-marker scheme of [note 17](Density.md).
Require a well-formed stream and impose the translated test on the
decoded tail. The unique parse, including the last marker, is arithmetic
in the stream. To preserve the quantifier blocks one may substitute each
tail bit by its arithmetic definition directly, with the format test as
a separate conjunct. Every prefix extends to a valid stream. A dense
array would compute an individual answer at each n by hardwiring the
finite decoding offset for a column hitting tag n. This contradicts §5.
Thus **one parameter-free Π¹₂ Dense instance fails** in M. In N the
untranslated version also fails, while Π¹₁ Dense holds there by full
comprehension and [note 16, §4](Theory.md). We have not established
Π¹₁ Dense for the lower ideal M.
