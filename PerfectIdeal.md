# An arithmetic definition of a lower world system

Research note 23 · [Independent columns](Columns.md) · [Index](INDEX.md)

There is a short route to the column gap of note 22. It gives a uniform
expansion of an **arbitrary** upper model and a computable experiment,
without collapsing cardinals or iterating forcing.

**Attribution.** The starting construction is due to Hirschfeldt,
Jockusch and Schupp, abbreviated HJS below. See [*Coarse computability, the density metric, Hausdorff
distances between Turing degrees, perfect trees, and reverse mathematics*, Propositions 3.21–3.22](https://www.math.uchicago.edu/~drh/Papers/Papers/metric.pdf#page=18)
and [Theorem 7.24](https://www.math.uchicago.edu/~drh/Papers/Papers/metric.pdf#page=55).
They obtain a proper jump-cofinal ideal from paths through a perfect
tree, and give stronger bounds for building trees with mutually generic
paths. We use the elementary 0′ case. The missing column in §2 is a
direct consequence. Our focus is the interpretation in an arbitrary
upper model, the elimination of the lower predicate in §3, and the
observation experiment. [Sung's preprint](https://arxiv.org/abs/2608.25925)
also studies the jump operator on ideals and uniformity of limit joins.

## 1. Construction inside the upper structure

Work in a two-sorted model N of ACA₀. All finite objects and all program
indices below are internal. Write K for the ordinary halting set in N.
A tuple of streams is 1-generic if for every computably enumerable open
set in its finite product space, it belongs to that open set or has a
basic neighborhood disjoint from it. Equivalently its interleaved join
is 1-generic.

Build a splitting map T on binary strings computable in K. Start at
the empty stem. At stage s there is one stem for each label of length
s. Process every ordered tuple of distinct labels of positive arity at
most s and every index e ≤ s. Ask K if some extension of these stems
meets the eth c.e. open set in that arity. If so, find such a finite
extension and lengthen the stems accordingly. Otherwise the present
product cylinder avoids the open set. Further extensions preserve every
decision. Pad to a common length and split each stem into two incompatible
proper extensions for the next level. Use deterministic searches and
orders of processing. The initial stem of each label is T of that label.

Let F(X) be the union of the stems with labels along X. One computes
F(X) from K and X, and X from K and F(X) by following the incompatible
successors. All distinct finite tuples of outputs are 1-generic. Indeed
their input labels separate at a common level, and later stages handle
each open set. Arithmetic induction suffices to find a common level
even for internally finite tuples.

Define M by the following condition on B in N.

    There is a coded finite tuple of inputs whose F-outputs
    have a join computing B.

The empty join is computable. Tuples are single real codes with a
numerical length. Arbitrary external tuples are never quantified over.
Concatenation and composition give a Turing ideal. Every X in N is
computable from F(X)′ because that jump computes both K and F(X).
Thus J(M) = N. Here and below this equality uses the upper model's
jump and notion of total program.

## 2. A fixed experiment with no common bound

Let Uⱼ = F(0ʲ1 followed by zeros). The array U belongs to N and is
computable in K by a single index independent of N.

No path in a tuple of distinct outputs is computable from the remaining
ones. Otherwise the tuple avoids the c.e. open set of finite evidence
that the purported reduction disagrees with that coordinate. Genericity
gives a product cylinder of avoidance. Take a position beyond the fixed
bits of the coordinate and fix a convergent run on the other coordinates
there. The opposite bit gives a contradiction.

Each column Uⱼ therefore belongs to M but no B in M computes them all.
If k outputs suffice for B, at least one of the first k+1 specified
inputs is absent. Equality of the inputs is arithmetic, so the finite
pigeonhole argument applies internally.

In fact M contains no diagonally nonrecursive function. If a 1-generic
join computes such a function, the open set of finite evidence of
agreement at some input e with program e on e is avoided on a whole
cylinder. For each e separately search for any extension of its fixed
stem giving convergence at e. Totality on the original join ensures
success, and the outputs give a computable diagonally nonrecursive
function, impossible at its own index. Consequently 0′ is absent and
weak König's lemma fails by the binary diagonal tree in
[note 18](Low.md). This argument uses a pointwise diagonal test. It
does not assert avoidance of arbitrary classes of paths.

Simulate the fixed K-program for U for t steps with the stage-t halting
approximation, defaulting to zero. This gives a **computable** matrix
A(j,i,t) whose rows converge to Uⱼ(i). In the lower structure the
parameter-free test

    ∀ i ∀ s ∃ t ≥ s   A(j,i,t) = X(i)

has exactly one solution at each j. The absence of a common bound
therefore needs no externally supplied parameter in the example of
[note 22, §3](Columns.md). In particular the corresponding last-marker
class witnesses failure of both Σ⁰₃ and Π⁰₃ Dense without real parameters.

## 3. Eliminating the existential real in the definition of M

The preceding definition is visibly Σ¹₁. For the 1-generic tree one can
use an arithmetic definition instead. The key point is that the essential
support of a computation can be recovered from its answer together with K.

**Lemma.** Suppose a finite tuple of distinct outputs G computes B,
and no proper subtuple of G computes B. Then G ≤ₜ B ⊕ K.

For an empty tuple this is immediate. Otherwise choose an index e with
Φₑ on G equal to B. Choose pairwise disjoint cylinders isolating the
coordinates of G from each other. Consider candidates H with each
coordinate in the image of F and in its appointed cylinder. Impose
the following further test.

    For every finite tuple of prefixes p of H and every n,
    some extension q of p gives an e-run producing B restricted to n.

Crucially, q ranges over unrestricted finite bit extensions, with no
requirement to remain in the perfect tree. Given p and the finite answer
string, existence of q is c.e., hence decided by K. The candidate class
is effectively closed relative to B ⊕ K. The image of F itself is
effectively closed in K by the finite levels of the splitting map.
Clearly G passes.

Suppose another candidate H differs. The cylinders ensure shared
coordinates have identical positions. Let D be the shared subtuple.
Use the join of the distinct coordinates of the union of G and H.
The c.e. open event that the two projected e-runs disagree at any
input does not hold. A finite wrong run on H would contradict its
prefix test, since the actual run on G computes B. By joint genericity,
fix a finite product neighborhood of the union forbidding every such
conflict, even off the tree.

Keep D fixed. If for every input all convergent e-runs on the G side
above these stems give the same value, search with D for a convergence
on each input, varying the other coordinates freely. Success is guaranteed
by G, and uniqueness recovers B. This contradicts minimality because H
differs and D omits a coordinate. Thus on one input two such extensions
give different outputs. Both runs depend on only a finite part of D.
Fix that part in the H neighborhood as well. Any further H extension
converging on this input would conflict with one of the G extensions,
since the nonshared coordinates are disjoint. This contradicts the
candidate test on H.

The closed class is therefore a singleton. A singleton effectively closed
in an oracle on a finite product of Cantor spaces is computable in that
oracle. At each step wait for a finite level witnessing the death of
all but one choice. Infinite surviving alternatives would give another
path by weak König's lemma in N. This proves the lemma.

Given any witness tuple for M(B), remove repetitions and take a subtuple
of least size that still computes B. The search is among subtuples of
one given tuple and uses only arithmetic induction. The lemma yields
the following equivalent test.

* Guess a numerical arity and an index computing a tuple from B ⊕ K.
* Verify total binary output in the image of F in each coordinate.
* Verify that a second index computes B from the tuple.

These checks are arithmetic (at most Σ⁰₃ relative to K including the
initial guesses). The converse uses arithmetic comprehension to obtain
the tuple and its input labels. The fixed K can be removed by its
arithmetic definition. In particular the lower predicate can be used in
arithmetic comprehension without introducing a new real quantifier.

## 4. Consequences and formal status

In every upper model of ACA₀ this gives a definable expansion by a
predicate for M satisfying jump coverage and the column gap. The lower
structure has the same numbers, is closed under Turing computation and
finite joins, and satisfies RCA₀. Its induction for number formulas
follows from the upper structure. With full upper comprehension it also
has induction for formulas with lower real quantifiers, by relativization.

Because the definition of M is arithmetic, any upper scheme stable
under substitution of arithmetic formulas retains its stated real
quantifier complexity with the predicate allowed. For full upper
comprehension the simpler Σ¹₁ definition suffices. This gives the
conservative expansion used in [note 24](TwoLevels.md). The definable
example does not require every model of the proposed axioms to have
an arithmetically definable lower domain.

[Essential.lean](Essential.lean) isolates the conflict argument and
minimality in the uniqueness proof. The perfect tree, computability of
the candidate class, extraction by compactness, induction strength and
model expansion remain paper proofs.
