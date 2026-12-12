# Observers inside the world

Research note 05 · [Previous note](Fixed.md) · [Index](INDEX.md)

**Main result.** An observer can evaluate itself. Universal evaluation with
finite evidence nevertheless forces an observer that answers no question
about any target, in every public fiber. One such observer per fiber is
topologically attainable. In the arithmetic construction of note 04 the
exact threshold for attaining one with all other observers total is PA
degree. Below it every computable public stream has continuum many observers
without a self-answer. For evaluators that are always total or silent,
these are precisely the silent observers.

The topology, diagonal argument and computability tools are classical.
This note presents a derivation for the axioms below without claiming
priority. The results concern a mathematical evaluator, not human cognition.

## 1. Two additional axioms and an optional regularity condition

Keep the four axioms of [note 04](Fixed.md). Let C be binary stream space,
W the compact world space, q the public map, and F(x) its fiber. We can
work in coordinates W = C × C with q(x,z) = x for the topological proofs.
Those coordinates need not be computable in the arithmetic presentation.

Add one partial operation E(o,w) with values 0 and 1. Both arguments are
worlds. The first is acting as an observer and the second as its target.
Write ⊥ for absence of an answer. It is not a third Boolean truth value.

* **Finite evidence.** If E(o,w) gives a bit, some finite test answers
  about o and w force that bit throughout the corresponding rectangle.
  Equivalently each bit has open preimage. No evidence for ⊥ is required.
* **Universality within each public fiber.** For every x and every clopen
  Boolean test f on W there is o in F(x) with E(o,w) = f(w) for all w.

The second axiom is strong. It allows hidden information to specify which
test an observer implements. It does not require one individual to know
every answer. We sometimes additionally require that observers answering
all targets be dense in each F(x).

Define the closed set B of silent observers by

    B = { o | for every w, E(o,w) = ⊥ }.

Its complement is open because one affirmative instance of answering,
of either sign, persists locally with the target fixed. This is a different
object from the ambiguity set of note 02, which lived in public answer space.

## 2. Two independent obstructions

**Self-prediction.** No clopen test g can agree with every defined
self-answer E(o,o). Otherwise take an observer c implementing the test
w ↦ 1 − g(w). Substitution of c gives g(c) = 1 − g(c). This uses only
the existence of the required code. In particular, if all self-answers
were defined, finite evidence would make the diagonal a clopen test,
which is impossible. Moreover, some observer lies in the closures of
both self-answer regions. If those two compact closures were disjoint,
a clopen separator would extend the diagonal.

**Silence on all targets.** Fix x. For each n take an observer (x,zₙ)
implementing the n-th hidden bit of the target. Choose a cluster point
z of the sequence of codes with arbitrarily late occurrences in each
neighborhood. If (x,z) answered b at any target (y,t), finite evidence
would fix this answer for nearby codes and targets. Choose a nearby zₙ
with n larger than all prescribed prefix indices. Change the n-th hidden
target bit to 1 − b. The answer is forced to be b by the neighborhood
and 1 − b by the code. Thus (x,z) belongs to B.

The second proof never evaluates the observer on itself. It works even
with separate code and target spaces, and only needs the coordinate tests.
Consequently allowing failure exclusively on the diagonal cannot suffice.

## 3. Sharp examples and a classification

Enumerate all clopen tests f₀,f₁,… . There are countably many by compactness
and the countable cylinder basis. In (x,z) use the number of zeros before
the first 1 of z as the index. Apply that test to the target. On the
all-zero hidden stream leave every answer undefined. Every index occurs in
every fiber and a finite prefix certifies it. Thus

    B = C × {000…}.

All other observers answer every target. If the constant 0 and 1 tests
each recur infinitely often, both self-answers occur arbitrarily close to
each silent observer, and precisely these observers are in both closures.

**Exact topological prescription with dense total observers.** A set B
is realizable under the two axioms and the optional density condition
iff B is closed and every B ∩ F(x) is nonempty and nowhere dense in F(x).

Necessity follows from §2 and density. For sufficiency let U₀ = W. Given a
clopen neighborhood Uₙ of B, the open set Uₙ minus B meets every fiber by
the two slice conditions. Cover it by clopen subsets. Their public images
are open by note 04 and cover C. Choose finitely many whose images cover C,
and let Vₙ be their union. Choose Uₙ₊₁ clopen around B inside Uₙ minus Vₙ,
also inside the union of length-(n+1) world cylinders meeting B. Such a
choice exists by compactness and the clopen basis. Thus ⋂ Uₙ = B. Every
layer Uₙ minus Uₙ₊₁ meets every fiber. On layer n run fₙ and on B return
no answer. Total observers are exactly the complement of B.

This connects with [note 03](Higher.md). Set B = C × L, where L is the
interleaved copy of any nonempty closed K from that note, with zeros in
even positions. Silence can have any of those derivative profiles inside
each fiber, from a singleton through Kω to a perfect set. The construction
is topological and gives no uniform algorithm for arbitrary closed B.

## 4. The exact arithmetic threshold

Use the specific computable q and reserve r of [note 04, §3](Fixed.md)
on complete consistent extensions of a consistent c.e. T extending Robinson
Q. The tests φ₀,φ₁,… enumerate the arithmetic sentences. A level-n cell
fixes qᵢ, rᵢ and φᵢ for i < n. Every occupied cell permits either next
public bit together with either next reserve bit. Unspecified later bits
can be freely continued by compactness.

Call E **A-effective** if its two bit regions are unions of basic finite
test rectangles enumerated with oracle A. The rectangles must be sound
and opposite signs cannot overlap on actual worlds. In particular this
does not demand a decision procedure for silence.

For this q, the following conditions on an oracle A are equivalent.

1. A has PA degree, meaning it computes a binary diagonally noncomputable
   function.
2. Some A-effective evaluator satisfying the two axioms has exactly one
   silent observer in each fiber and is total elsewhere.
3. Some A-effective evaluator satisfying the two axioms has at most
   countably many observers **without a self-answer** in at least one
   A-computable public fiber.

### Lower bound, 3 implies 1

Let N consist of observers o with E(o,o) undefined. For fixed A-computable
x the class N ∩ F(x) is nonempty by §2 since B is contained in N. It is
effectively closed relative to A. Indeed consistency of sentence answers
is effectively closed by proof search, q is computable, and each enumerated
rectangle U × V with a bit answer excludes U ∩ V from N.

A nonempty countable closed
subset has an isolated point, since otherwise binary splitting gives
continuum many points. Hardcode an isolating prefix. At each next bit,
search in parallel for a finite cover of either child cylinder by the
enumerated exclusions. The empty child is eventually recognized by
compactness. This computes a complete consistent extension of T from A,
so A has PA degree by [note 01, §5](Incompleteness.md). In fact when A lacks PA degree, no such point
can be isolated, so N ∩ F(x) is itself a nonempty derivative fixed point.

The same argument applies to B if B is effectively closed relative to A.
This holds when every observer is either total or silent, since then B = N.
In general, projecting U × V onto the observer requires knowing whether
V contains an actual complete consistent extension. That need not be c.e.
The proof does not establish a continuum lower bound on B alone for
arbitrary partial evaluators.

### Construction, 1 implies 2

First compute a continuous section s(x) of q with oracle A. At stage n
fix qₙ = xₙ, set rₙ = 0, and choose a consistent sign of φₙ over the
previous finite cell with those two bits. The cell before the sign choice
is consistent by joint splitting. Use binary DNC on a program ignoring
its input that reports the first inconsistent sign found by proof search.
Its description contains only finite choices made so far. The chosen bit
is therefore safe. At the limit every sentence is decided consistently,
giving one world s(x). Each decision through stage n depends on at most
the first n+1 public bits. Its finite truth table is A-computable.

For observer o with x = q(o), take the **first** n at which the pair
(rₙ,φₙ) of o differs from that of s(x). Use n as the index of the sentence
to ask of the target. A finite rectangle certifies every returned bit and
the rectangles can be enumerated in A. Each n occurs over each x: follow
s(x) through all earlier stages, choose rₙ = 1 with the prescribed public
bit, then continue the public stream. Only s(x) has no first difference.
Every other observer is total. The singleton is nowhere dense in its
perfect fiber. This proves 2, which immediately implies 3.

### A computable example

Read the first 1 in the reserve r alone and use its index as the target
sentence. The silent class is exactly r = 000…, effectively closed. Every
fiber contains every index by joint splitting. Total observers are dense
because a sufficiently late reserve bit can be changed while fixing the
public stream and any finite list of earlier sentences. In each computable
public fiber the silent class is nonempty with no isolated point, hence
has continuum size and is fixed by D. This contrasts with the singleton
possible using a PA oracle. Full bijective hidden coordinates still require
the halting problem by note 04.

## 5. Remaining question

Can a computable partial evaluator concentrate complete silence on a
singleton per public fiber by allowing many additional observers to miss
their self-answer? The proof of §4 leaves this case open in this note.
Any such construction would have to exploit the gap between B and N.

## 6. Verification and context

Run [`lean Observer.lean`](Observer.lean) using Lean 4.36.0. It proves the binary-stream
cluster lemma, universal silence in every fiber from hidden-coordinate
codes and a weakened stability hypothesis, the diagonal obstruction, and
the unary construction's stability, coverage and unique silent point.
The Lean unary evaluator is noncomputable as an Option-valued total
function. Its defined outputs have finite witnesses. The closed-set
classification and arithmetic arguments are paper proofs.

For related frameworks see [Yanofsky on diagonal arguments](https://arxiv.org/abs/math/0305282)
and [Pauly on represented spaces](https://arxiv.org/abs/1204.3763).
For effectively closed sets see [Cenzer and Remmel, chapter V](https://people.clas.ufl.edu/cenzer/files/book4.pdf#page=131).
The isolated-path computation here uses compact binary space. The PA-degree
reductions used above are given in note 01.
