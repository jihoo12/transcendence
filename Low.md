# Strict extension, compact choice and low solutions

Research note 18 · [Density](Density.md) · [Index](INDEX.md)

Write D₂ for Dense restricted to Σ⁰₂ predicates with real parameters.
An instance describes a countable union of effectively closed sets
relative to its parameters. If every finite prefix extends to a member,
one real must code a dense sequence of members. In an ω-model the premise
asks for extensions in that model.

**Results over RCA₀, separated by ω-models.**

* D₂ implies that every world has a strict extension. Even WKL₀ plus
  strict extension fails to imply D₂.
* D₂ fails to imply WKL₀. Yet WKL₀ and D₂ together have a model all of
  whose reals are low.
* Dense for either Σ⁰₃ or Π⁰₃ predicates rules out any such low model.
  Every world then has an extension high relative to it.

The first implication is the first-discovery diagonal in
[note 17, §3](Density.md). The second bullet's nonimplication follows
from the full Dense model omitting a computable tree's paths there.
Below are the other arguments, all in ordinary external mathematics.

## 1. A single dense set defeating compact families

Use tag e, the cylinder starting with e zeros and a 1, to index a pair
(K,Φ) of an effectively closed class of binary oracles and a partial
oracle program producing an array. All such pairs occur. For oracle Y
dovetail the computations of Φ on Y and settle on the first column
discovered to have tag e. Let Ψₑ on Y read this column, remaining
undefined until the discovery.

Let Qₑ consist of binary X such that for some Y in K, every convergent
bit computation of Ψₑ on Y agrees with X. This is uniformly effectively
closed. The relation on (X,Y) is effectively closed. To enumerate a
cylinder excluded from its projection, search for a finite cover of the
cylinder times the entire Y space by basic open violations. Compactness
ensures success whenever the cylinder is disjoint. No totality check
enters the definition.

Within tag e enumerate without repetitions the eventually zero points
a₀,a₁,… there, uniformly in e. Keep X in this tag exactly when

    X ∉ Qₑ  or  ∃i ∃j < i (X = aᵢ and aⱼ ∈ Qₑ).

Let D be the union of these kept sets, with no untagged point. It is
Σ⁰₂. Within each tag at most one canonical point is lost, namely the
first aᵢ in Qₑ if any. Hence D is dense even using only computable
members. The rule also has a useful dichotomy.

1. If Qₑ contains no canonical point, every member of Qₑ is rejected.
2. Otherwise a particular computable point in Qₑ is rejected.

The second case gives a computable constant for a closed restriction.
An arbitrary missed point would not suffice.

**Avoidance theorem.** Every nonempty effectively closed class K has a
member computing no dense sequence in D.

For each program Φ refine the current nonempty effectively closed class
K to another of the same kind. If some Y gives a partial or nonbinary
array, require divergence at one input or fix a finite run with a bad
output. If some total binary array misses a cylinder, require that no
hit there is ever discovered. Each is a nonempty effectively closed
restriction yielding failure, possibly through partiality.

Otherwise every Y gives a total dense array. Use the tag indexing this
current pair (K,Φ). Qₑ is exactly the nonempty image of its selected
column. In case 1 above every Y already fails. In case 2 restrict K to
oracles whose selected column agrees wherever defined with the missed
computable point. This restriction is effectively closed and nonempty.
Totality on K makes agreement actual equality. Every remaining array
has a column outside D.

Iterate for all programs. Compactness gives a member of the intersection.
The refinements need not be found effectively. All later tags can still
name their current class by an ordinary integer index.

## 2. A model with paths and strict extensions

Start the avoidance theorem at the nonempty effectively closed class of
arrays from [note 17, §5](Density.md). To recall the construction, let
Hᵢ join the columns before i. Column i specifies a direction for each
pair of program and node. If a search with Hᵢ first certifies finite
height of one child, the direction must avoid that child. This forces
paths for all infinite Hᵢ-computable binary trees in Hᵢ₊₁. The rule is
closed even on malformed programs and can be met column by column.

For a resulting avoiding array Y take the union of the lower Turing
cones of the Hᵢ. This is a model of WKL₀. Every real in it is computable
in Y. It sees D as dense by computable witnesses, and membership is
absolute by arithmeticity. A dense sequence in D would contradict
avoidance. Finally WKL₀ already supplies strict extension. Relative to
any A, take the tree whose strings at length k disagree at e < k with
the binary output of program e on e relative to A whenever witnessed
within k steps. No path is computable in A.

In particular the same fixed D defeats even a proposed reduction that
takes a path from one computable infinite binary tree and computes a
solution from every possible path, allowing the program to vary with
the path.

## 3. Low solutions always exist externally

Write A′ for the halting set relative to A. A real B is low over A if
(A ⊕ B)′ ≤ₜ A′. A real low over the computable sets is called low.

**Low solution theorem.** If a Σ⁰₂(A) class is dense externally, there
is a dense sequence Z of its members low over A.

We use the uniform form of the low basis argument. See [Brattka,
Hendtlass and Kreuzer, §8](https://arxiv.org/pdf/1501.00433#page=21)
for the computational study of the classical low basis theorem.
Here is the precise subroutine needed. For a nonempty effectively closed
class relative to H, use H′ to refine it successively. At index e try
requiring divergence of program e on e with oracle H ⊕ X. Emptiness
of the refined closed class is semidecidable in H by compactness. Keep
the refinement if possible, otherwise convergence is forced throughout.
Thus the successive decisions compute (H ⊕ X)′ in H′ for any X in the
intersection. Compactness gives existence and the jump computes X.
The indices for these computations are uniform in the class index.

Build the array Z with finitely many locked columns and finitely many
other bit constraints at each stage. Maintain H equal to A joined with
the locked columns, carrying an index for H′ in A′. Initially H = A.

* At step e ask H′ whether any finite compatible assignment to unlocked
  bits makes program e on e converge in A ⊕ Z. Lock the finite bits
  of such a run if possible. Otherwise divergence is permanent. This
  records one bit of the final jump.
* Complete the least unlocked column consistent with its finite bits,
  and a fresh column in the next prescribed cylinder. For each, first
  extend the constraints to a prefix. Write the target as a uniform
  union of effectively closed components relative to A. Search with A′
  for a component nonempty under that prefix. Density guarantees one.
  Use the subroutine relative to the current H to lock an actual member
  and update the index for the new H′ in A′ by composition.

All finite stage records are computable in A′, including the indices
used at subsequent stages. Every column is eventually locked and all
cylinders are met. The recorded decisions give the jump bound. Merely
joining countably many low columns would give no such bound.

For the ω-model, start at the computable degree and repeatedly extend
by these solutions or by low paths through available infinite binary
trees. Schedule each instance with parameters available at any stage,
using the external density test to decide which instances to serve.
An internally dense arithmetic instance is externally dense, so none
needed in the union is missed. Transitivity of the jump bounds keeps
all finite stages low. The union of their lower cones satisfies WKL₀
and D₂. This construction and §2 use different choices of paths.

## 4. One more number quantifier

Fix A. In tag e require a stream eventually constant at the truth bit
of e ∈ A″. Every cylinder has an eventually constant computable witness,
although the choices need not be uniformly computable. The test is a
Boolean combination of Σ⁰₂ predicates, since membership in A″ is Σ⁰₂(A)
and being eventually constant at a specified bit is Σ⁰₂. Thus both
Σ⁰₃ and Π⁰₃ presentations work, including the arithmetic tag test
(the first 1 can be located by a bounded check at any proposed position,
and its existence required separately).

For a dense array Z in the class, locate the first column in each tag.
Its eventual bit is computable using Z′ by asking at each position if
there is any later change. Hence A″ ≤ₜ Z′. The extension A ⊕ Z is high
over A. By [Martin's theorem, Theorem 41.1](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf#page=109)
in relativized form it computes a function eventually dominating every
A-computable total function. This remains compatible with omission of
the halting set by [note 17](Density.md). Nothing here requires that
the model contain Z′.

## 5. Verification boundary

[Compact.lean](Compact.lean) checks the keep rule, density, the missed
point argument and the dichotomy needed for an effective restriction.
The representations, compactness arguments, recursion theory and model
constructions are paper proofs. The classical low basis and high degree
results are background. No priority claim is made for the two applications
to dense sequences.

[Note 19](Limits.md) isolates the eventual-bit argument as a principle
about information accessible after a single jump.
