# Observing the absence of an answer

Research note 06 · [Internal observers](Internal.md) · [Index](INDEX.md)

**Result.** One fixed evaluator satisfying the six axioms can generate every
finite Turing jump using a new operation that detects missing self-answers.
The detector cannot itself be a finite test. A second evaluator satisfies
the same axioms but answers on every computable input. For that evaluator
the jump becomes available exactly at PA degrees. The key is which points
on the boundary of silence the input oracle can describe.

We work in the explicit product model W = C × C, where C is binary stream
space and q(x,z) = x. We use the ordinary computable coordinates of this
model. The noncomputable change of coordinates in [note 04](Fixed.md)
would not preserve statements about computable names of arithmetic worlds.

## 1. A detector changes the rules

For a partial evaluator E from [note 05](Internal.md), set

    H(o) = 1 if E(o,o) answers either bit, 0 otherwise.
    S(o) = 1 − H(o).

In particular an answer of 0 counts as an answer. Write U for the open set
where H = 1. A detector for arbitrary pairs would yield H by repeating the
input, so it suffices to study the diagonal.

**No finite detector.** Suppose H were clopen. On U take the complement
of the self-answer, and elsewhere return an arbitrary constant. This is a
clopen test by finite evidence and the assumed clopen partition. A universal
code evaluating it at itself must answer and contradict its own value.
Hence neither H nor S is clopen. A total observer satisfying finite evidence
can never implement this detector on all worlds, even with an auxiliary
fixed oracle.

We therefore add a *typed* operation from one level to the next. The upper
level may query S on lower-level inputs. We do not assert that S is an old
finite test, or that a level may decide its own halting problem. The new
rule is additional structure beyond the six axioms.

## 2. One fixed evaluator yields a jump

Use the unary evaluator of note 05. The first 1 of z selects a clopen
test, and z = 000… gives no answer. Thus H(x,z) = 1 iff some bit of z is
1. Fix the public stream to all zeros. Given an oracle stream A and a
program index e, define

    z(A,e)(t) = 1 iff machine e with oracle A on input e first halts at step t.

Every bit requires only a bounded simulation. Each map A ↦ z(A,e) is
computable and continuous. All these names are total, including when the
machine never halts. The exact equation is

    J(A)(e) = H(000…, z(A,e)) = 1 − S(000…, z(A,e)).

Here J(A) is the characteristic stream of the ordinary Turing jump A′.
In the other direction, on any A-computable stream given by a total program
index, searching for a 1 is an A-oracle computation. A′ decides if that
search terminates. Thus one layer of queries on A-computable names has
exactly the power of A′, relative to A. The underlying evaluator and the
public stream never change.

**Why the input convention matters.** A fixed program index describing a
stream allows a jump oracle to reason about the computation producing it.
A fixed oracle such as 0′ cannot decide whether an arbitrary black-box
stream is all zeros by reading finitely many bits of it. On a run accepting
all zeros, changing one unread bit defeats the result. These statements
concern different inputs.

## 3. Finite stages and the first limit

Define A₀ = 000… and Aₙ₊₁ = J(Aₙ). At each successor allow the detector on
streams computed with the preceding oracle. Aₙ is recoverable from Aₙ₊₁
by asking about programs that halt just when a chosen bit of Aₙ is 1.
If Aₙ computed its own jump, a program could halt on input i exactly when
the proposed decider says that program i diverges on i. At its own index
this is impossible. Therefore

    A₀ <ₜ A₁ <ₜ A₂ <ₜ … .

At the first limit explicitly supply the uniform join

    Aω(⟨n,e⟩) = Aₙ(e),

using any computable pairing with computable inverse. This is a new limit
rule. It gives simultaneous access to all finite levels. No finite Aₙ
computes Aω, since it contains Aₙ₊₁. The same evaluator gives J(Aω)
strictly above Aω. A mere collection of separate finite algorithms without
uniform access does not supply this rule. Repeating the same decision on
the same fixed input also does not raise its degree.

## 4. When does the detector give a jump?

Let E have effectively open bit regions in W × W. Then U is effectively
open by substitution. For oracle A, inputs are indices of A-programs
promised to compute a total world, using interleaving to code W by C.
Only correctness on those indices is required. No validity test for names
is part of the problem.

**Boundary criterion.** If there is an A-computable point p outside U
with every prefix meeting U, deciding H on these names is A′-complete
relative to A. If U is dense, exactly one of two cases occurs.

* There is an A-computable point outside U, and the problem gives A′.
* There is none, and the constant 1 algorithm is correct on every valid name.

For the upper bound, search for a finite witness of membership in U.
For the lower bound, for each t find an A-computable uₜ in U sharing
the first t bits with p. Enumerate cylinders for U until one is compatible
with that prefix and complete the longer prefix by zeros. This works
uniformly because we are using the full product presentation.

For program e, the bit at position n of a new stream is computed as follows.

    Simulate e with oracle A on e through step n.
    If no halt is seen, output p(n).
    If the first halt was at t ≤ n, output uₜ(n).

If the program never halts the stream is p. If the first halt is at t,
the earlier bits already match uₜ, so the entire stream is uₜ. All
constructed names are total. This is a single-query reduction using
a fixed A-index for p. The density assumption holds in particular when
total observers are dense in each public fiber. No dichotomy is claimed
for arbitrary nondense U.

## 5. A second evaluator with a PA threshold

Fix an ordinary effective list ψᵢ of partial Boolean programs. Let

    K = { z | for every i, ψᵢ(i) does not halt with answer z(i) }.

The list here is fixed and unrelativized even when inputs use oracle A.
K is nonempty by diagonal choice and effectively closed by enumerating
violations. No computable stream belongs to K, since a program computing it
would agree at its own index. In particular K has empty interior. An oracle
computes a member exactly when it has PA degree, by the binary DNC
characterization. See [the survey preceding theorem 3.18](https://www.math.uchicago.edu/~drh/Papers/Papers/rm.pdf#page=33).

Construct an evaluator silent exactly on C × K. Enumerate the complement
of K by cylinders. At each step subtract the finitely many cylinders
already accepted and decompose the remainder into finitely many disjoint
cylinders, discarding empty pieces. This gives a computable enumeration of
disjoint nonempty pieces covering the complement. There are infinitely
many pieces, since otherwise K would be nonempty clopen and contain a
computable stream. Assign the j-th piece to the j-th clopen test of W
in a computable exhaustive list. Wait for the hidden stream to enter one
of the pieces, then run the assigned test on the target.

Every test has a code in each public fiber, defined answers have finite
evidence, and total observers are dense in every fiber. H is 0 exactly
on C × K. Applying §4 gives the following comparison.

| Inputs named using A | Unary evaluator | Evaluator silent on C × K |
| --- | --- | --- |
| A does not have PA degree | A′ | Always answers |
| A has PA degree | A′ | A′ |

The entries A′ denote the cost of deciding whether a self-answer exists
on valid names relative to A. For example, starting with computable names,
the second evaluator supplies no new information at any finite round
of this rule. Starting with 0′ suffices to enter the jumping regime,
since 0′ computes a member of K. Thus the six axioms and even density of
total observers do not force a nontrivial effective hierarchy.

## 6. A possible seventh axiom

For an effectively presented product model one can require **an accessible
boundary point**. There exists a computable world with no self-answer
such that every finite neighborhood contains a self-answering world.
This is sufficient for the jump at every oracle level, since the same
point remains computable relative to any A. Under density it is also
necessary for the first jump on computable names. The two models show
that this extra condition is independent of the first six in this class.
It depends on a computable presentation. It is not an intrinsic topological
axiom and is separate from the rule granting a detector to the next level.

## 7. Transfer to actual arithmetic worlds

Use the *computable* public sequence q and reserve r of
[note 04, §3](Fixed.md), and the evaluator of [note 05](Internal.md)
that reads the first 1 of r. Keep q identically zero throughout. A name
for a world now computes its complete sentence answers, not a code in
a product homeomorphism.

**Threshold for entering the model.** If A is not of PA degree there
are no A-computable worlds, by the separator argument in note 01.
This is an empty input promise, unlike the second model of §5.
If A has PA degree, fix a binary DNC function computable from A. We
can lift *any* A-computable reserve stream z uniformly to an A-computable
world with q = 000… and r = z.

Indeed, at step n choose qₙ = 0 and rₙ = z(n). Their joint feasibility
over the earlier occupied cell is guaranteed by the construction of q,r.
For φₙ choose a consistent sign by applying the fixed DNC function to
the index of an ordinary program reporting the first contradictory sign.
Only finitely many already chosen bits are hardcoded into this ordinary
program. At most one sign can be contradictory. Every stage preserves
consistency and the limit decides every sentence. The index transformation
is uniform once the DNC procedure is fixed. It does not require testing
the consistency of an arbitrary cell.

Apply this lift to z(A,e) from §2. The resulting world self-answers
exactly when e halts relative to A. Conversely, from a valid A-name we
can search for a 1 of r, giving the A′ upper bound. Thus the precise
cost is A′ on this single public fiber for every PA oracle A, even
one that cannot compute the halting problem. The lift selects one
world for each reserve stream. It does not give the bijection of note 04.

Here the first level can start from any PA oracle A. All later jumps
still compute that oracle, so the lift remains available at every finite
stage and at the uniform join. No computable change of coordinates or
extra truth assumption about arithmetic worlds was used.

## 8. Verification and background

Run [`lean Jump.lean`](Jump.lean) with Lean 4.36.0. It proves the impossibility of a
local detector, the exact stream-splicing reduction given nearby witnesses
and a unique halting event, the abstract diagonal contradiction, and the
existence of a binary diagonal avoider and the fact that no total row
of the given program list is one. It does not formalize a universal machine, effective cylinder
enumeration, oracle degrees or transfinite recursion. Those are paper
arguments. No software here claims to execute a halting oracle.

The jump and hierarchy are classical. See [Computability II, Post's
theorem](https://www.mat.univie.ac.at/~panagiotopoulos/Computability%20II.pdf#page=20)
and [Cenzer and Remmel on effectively closed classes](https://people.clas.ufl.edu/cenzer/files/Closed-Sets-Book-2017.pdf#page=70).
The application to these observer axioms is a derivation, with no claim
of priority.
