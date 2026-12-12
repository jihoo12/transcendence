# Higher derivatives of ambiguity

Research note 03 · 2026-12-12 · [Previous note](Ambiguity.md)

**Result.** One independent sequence of arithmetic questions can have
strictly decreasing ambiguity sets at every finite stage. Even the set of
ambiguous answers and the cardinality of every fiber together fail to
determine the second stage. The construction below also gives a first
limit stage and a stable perfect example.

The derivative used here is the classical Cantor–Bendixson derivative.
The application to observations is a choice of model. No priority claim
or new foundational axiom is needed.

## 1. What can be iterated?

Fix the theory T of [note 01](Incompleteness.md). A world is a complete consistent
extension of T. A basic neighborhood fixes finitely many sentence answers.
An independent question sequence q sends worlds to binary streams. Write
F(x) for the closed set of worlds giving answers x. Every x occurs.

The first ambiguity set E consists of x with at least two worlds. It is
a set of answers, so applying the original operation to E would require
a new observation map. Moreover the eventually-zero streams are dense
and have no isolated points. Removing isolated streams would leave that
example unchanged.

Instead, inside each fiber let D remove worlds isolated by finitely many
additional sentence answers. Thus w survives if for every finite test list
another compatible world agrees with w on the entire list. Equivalently,
no single additional sentence true in w singles it out, since a finite
list can be conjoined. This definition allows the isolating test to depend
on w. It does not supply an algorithm for finding the actual world.

    F⁰(x)       = F(x)
    Fᵅ⁺¹(x)     = D(Fᵅ(x))
    F^λ(x)     = intersection of earlier fibers at a limit ordinal
    E_α         = { x | F^α(x) contains at least two worlds }

E₀ is the previous ambiguity set. In the earlier informal notation ∂q is
E₀ and ∂²q is E₁. We retain the fiber for the next step, even when only
one world remains. At limits we test multiplicity after intersection.

## 2. Finite depths with identical cardinalities

Let Kₘ be the binary streams containing at most m ones. This set is closed.
A stream with exactly m ones becomes isolated after its last one, including
the empty prefix when m = 0. With fewer ones, flipping any one sufficiently
late bit keeps the result in Kₘ and changes the stream. Hence

    D(Kₘ₊₁) = Kₘ,     K₀ = {000…},     D(K₀) = ∅.

Each Kₘ for m ≥ 1 is countably infinite, by coding finite subsets of the
naturals. Full binary space C has D(C) = C. Here is the calculation for
one answer x whose fiber has the specified shape.

| Initial shape | After one step | After two | After three | After four |
| --- | --- | --- | --- | --- |
| K₁ | singleton | empty | empty | empty |
| K₂ | K₁ | singleton | empty | empty |
| K₃ | K₂ | K₁ | singleton | empty |
| C | C | C | C | C |

In K₂, pinpointing both ones isolates a world. After these worlds disappear,
pinpointing one suffices to isolate every remaining nonzero world. The all-zero
world is the last survivor. This computation is invariant under homeomorphisms
because isolation is defined by neighborhoods.

## 3. Realizing these fibers by arithmetic questions

First work with binary streams as codes for worlds. For each output prefix
p that is empty or ends in 1, choose a nonempty closed shape K(p) in C.
The output p followed by zeros forever will have precisely this shape.

Embed K(p) in C by putting its bits in odd positions and zeros in even
positions, indexing from zero. The image L is closed with empty interior.
Enumerate in length-lexicographic order the minimal prefixes h₀,h₁,… whose
cylinders miss L. They are prefix-free and partition the complement of L
into cylinders. There are infinitely many, since L is nonempty and has
empty interior. Starting at p with the still unread code, do the following.

* If the code belongs to L, the output continues with zeros forever.
* If it starts with hⱼ, output j zeros and a one, consume hⱼ, and repeat
  at the longer prefix with the remaining code.

No infinite membership decision is needed for a finite answer. Test h₀
for the next bit, then h₁ after a miss, and so on. Each test is clopen.
After a match restart with the new list. Any finite answer prefix thus
depends on finitely many code bits.

For infinitely many output ones, concatenate the forced code words.
Each consumes at least one bit, so there is exactly one input. For finitely
many ones, the forced finite concatenation is followed by an arbitrary
member of the final L. Prefixing a fixed word and interleaving zeros give
a homeomorphism from K(p) to this fiber. This proves surjectivity and
identifies every fiber, including the all-zero output.

**Transfer to arithmetic.** Enumerate all arithmetic sentences. At a finite
cell ask the first sentence still admitting both signs consistently. Such
a sentence exists by incompleteness for finite extensions of T. Every
branch decides every sentence, because the least undecided index strictly
increases. Conversely every code occurs by compactness, and a world determines
its branch. This identifies the world space homeomorphically with C. A finite
code cylinder is a conjunction of signed sentences along its branch. Each
output bit of the decoder therefore corresponds to a finite disjunction
of such conjunctions. These sentences form q and surjectivity proves
independence.

The halting oracle suffices to construct this arithmetic coding: it decides
inconsistency of each finite extension by ordinary proof search. For all
explicit examples here the prefix trees of K(p) are uniformly decidable,
so enumerating minimal forbidden prefixes needs no additional oracle.
Arbitrary closed shapes in the topological statement carry no such
effectivity guarantee. No lower bound on this construction's oracle is claimed.

## 4. A hierarchy inside one system

Let Z be the eventually-zero outputs. Choosing K₁ for every p and choosing
K₂ for every p give two systems with the same E₀ = Z and identical fiber
cardinalities everywhere. Their E₁ sets are respectively empty and Z.

Now set K(p) = Kₘ with m equal to one plus the number of ones in p.
For this single q we obtain at every finite stage n

    Eₙ = { x in Z | x contains at least n ones }.

Every inclusion Eₙ₊₁ ⊊ Eₙ is strict, witnessed by a stream with exactly n
ones. Every Eₙ is countable, dense and fair-coin null. Their intersection
is empty. No fixed finite stage settles all streams, and each stream
individually settles at a finite stage.

**A real limit step.** Put Kω = {000…} ∪ ⋃ⱼ 0ʲ1 Kⱼ, with juxtaposition
denoting prefixing. Each indicated copy is clopen relative to Kω. The
only possible accumulation outside the copies is the included all-zero
point. At finite step n the copies j ≥ n have become copies of Kⱼ₋ₙ,
and the all-zero point survives because infinitely many copies remain
arbitrarily close. At ω only that point survives. At ω+1 nothing remains.
Using Kω at every p gives Eₙ = Z for each finite n but Eω = ∅. This is
why intersecting the earlier Eₙ would give the wrong limit answer.

By contrast, choosing C at every p leaves E_α = Z at every ordinal stage.
The earlier continuum-size result alone did not establish that its specific
fibers were perfect. The present construction guarantees that property.

## 5. Reproduction and scope

* Run [`lean Derivative.lean`](Derivative.lean) with Lean 4.36.0. It checks the one-step
  formula, all finite iterates through exhaustion, and stability of C.
* Run `python3 decoder.py` for the constant Kₘ examples. It tests 7,680
  round trips and 1,280 prefix comparisons. The j-th minimal forbidden
  prefix has length at most 2j+1 because the prefixes of 2i zeros followed
  by 1 are forbidden minimally for every i. Thus 2n−1 input bits suffice
  for n positive-length output steps, summing the bounds over blocks.
  The decoder consumes abstract codes, with no arithmetic oracle.
* The realization argument, arithmetic transfer and limit computation
  are paper proofs. These results concern the topology of completions.
  They do not iterate Gödel's theorem or measure proof-theoretic strength.

For the standard derivative and perfect kernel see [Cenzer and Remmel,
Effectively Closed Sets](https://people.clas.ufl.edu/cenzer/files/book4.pdf#page=125).
The [classical classification of countable compact metric spaces](https://arxiv.org/abs/1803.00400)
places these example shapes in a broader setting.

**Next question.** Which oracle strength is required to realize exactly K₁
on Z and singletons elsewhere? Note 02 supplies a PA-degree lower bound
from maximality. The arithmetic coding here gives a halting-oracle upper
bound. This note does not establish whether a PA oracle unable to compute
the halting problem suffices.
