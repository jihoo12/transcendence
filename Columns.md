# A joined answer can exist above every available bound

Research note 22 · [Two requirements](Closure.md) · [Index](INDEX.md)

**Result.** In a countable example, the upper structure (J(M),M)
satisfies full comprehension and countable choice with the predicate
for M. Yet a single W in J(M) has every column in M without any B in M
computing all the columns even with separate indices.

Thus the second requirement of [note 20, §5](Closure.md) can fail while
the first holds. The example settles the arithmetic converse left open
in [note 19](Limits.md). All definable numerical experiments succeed,
including every arithmetic one. Both Σ⁰₃ Dense and Π⁰₃ Dense can fail.
The failed instance uses a real parameter.

[Note 23](PerfectIdeal.md) obtains the same separation from the older
perfect-tree construction of Hirschfeldt, Jockusch and Schupp. It also
removes the real parameter and gives a conservative expansion. The
iteration below is a separate route to the example.

## 1. Replacing the ordinal obstruction by independent columns

Use just the matrix products of [note 21, §1](Collapse.md), omitting
the collapses. Over a ZFC ground take a finite-support iteration of
length ω₁. At each stage include a copy of Qᵣ for every current real r
and every copy number j. As before M is the lower ideal of finite joins
of coordinate matrices. Denote by N all reals of the final extension.

For detail on preservation, each product is ccc by the finite-root
argument in note 21. A successor of a ccc iteration by a forced ccc
poset stays ccc. Indeed from an uncountable antichain of pairs some
first-stage condition must force uncountably many first components into
the generic filter. Otherwise the indices occurring would be forced
bounded below ω₁, with one ground bound by ccc, contradicting that each
first component forces its own index to occur. The corresponding second
components would form an uncountable antichain. At a limit, thin an
uncountable family of finite supports to a Δ-system. Take an earlier
stage above the finite root. Two projections there are compatible by
ccc and the remaining supports are disjoint, so the two conditions
are compatible. This proves ccc throughout.

For any real take countably many maximal antichains deciding its bits.
They are countable and all their conditions occur below a common stage
by regularity of ω₁. Thus every real appears before the end. At the
next available product it is coded by the limits of a matrix. Hence
N = J(M). Since N comprises all reals of this extension and M is a set
there, (N,M) has full comprehension and countable choice for arbitrary
formulas by ambient separation and choice. In particular Def(M) = N.
The tree avoidance proof of note 21 still applies, since each finite
tuple has a last block. So M still omits 0′ and fails WKL₀.

## 2. A column outside each finite join

Take the matrices Yⱼ of the first product indexed by the constant zero
real and copy number j. Let W have these matrices as its columns, using
a computable flattening of each matrix. W belongs to N. We claim that
for every finite list of coordinate matrices, its join H cannot
compute any Yⱼ whose coordinate is absent from that list.

First consider just the first product. Fix the finite list and a missing
j. Conditional on the listed coordinates, the missing coordinate is
generic for its own factor by finite product factorization. No real of
the intermediate extension can equal that matrix. Given any condition
and proposed real, take a fresh unlocked row and set one unused bit to
the opposite value. This is dense. In particular the join of the list
does not compute Yⱼ.

At a later block suppose the join H of earlier entries does not compute
C = Yⱼ. For any finite tuple of new coordinates the generic join with H
still does not compute C. Given a program and condition, search for a
finite compatible bit extension yielding a wrong output. If one exists
keep it. If none exists and every input admits a convergent finite
extension, H computes C by searching for any convergence on each input.
This uses only the finitely many lock constants as in [note 21, §2](Collapse.md).
Thus in the remaining case divergence at one input is permanent.
The dense requirements belong to the preceding extension, which contains
C and H. Induct through the finitely many represented blocks, skipping
all others. Turing reducibility between fixed reals is absolute here.

Every B in M is below such a finite join. Choosing a missing j proves
the assertion. No collection failure in the upper structure is involved.

## 3. A low-complexity formula for a unique answer

Select in M a coding matrix A whose limits encode W, available by the
next product following the first. Write A(n,i,t) for its bit at time t
in row ⟨n,i⟩. For each n ask for X satisfying

    ∀ i ∀ s ∃ t ≥ s   A(n,i,t) = X(i).

This Π⁰₂ test says each proposed bit occurs arbitrarily late. Because
every row converges, the unique answer is Yₙ. These are individually
in M. By §2 there is no common bound in M. Uniqueness therefore does
not rescue the common-bound principle, even though the entire graph
of answers is definable and belongs to J(M).

Encode this family as one dense class. Start with a tag 0ⁿ1 and parse
subsequent pairs. Require a last 11 and then only 00 and 01, whose
second bits satisfy the displayed test. Earlier pairs are free. Every
prefix can be finished using an individual answer. A dense array would
compute each Yₙ with a separate finite offset, which is impossible.

For the Σ⁰₃ presentation guess the tag and last marker positions,
then check a Π⁰₁ format condition and the Π⁰₂ answer condition. For
the Π⁰₃ presentation require existence of a correct parse (Σ⁰₂) and
universally require the answer test at every correct parse. In fact
the latter universal clause alone is Π⁰₂, since an incorrect parse has
a finite violation. Their conjunction is expressible in both classes.
The instance does not contradict [note 17, §3](Density.md) for Π⁰₂
Dense. The existence of a last marker adds a separate requirement.

## 4. Countable transfer and scope

Take a countable elementary substructure of (N,M) containing W and A,
in the language marking the lower ideal. All its integers remain
standard. Its lower domain M₀ and upper domain N₀ satisfy N₀ = J(M₀).
The containment from upper to jump names follows by elementarity, and
conversely total computations from each lower jump are represented
in N₀ by comprehension. Choice, marked comprehension and the negative
bound statement transfer. The assertion that such a countable structure
exists, including enumerations and satisfaction tables, is analytic,
so it transfers back to the ground as in [note 21, §6](Collapse.md).
The countable copy makes no claim to contain all external reals.

[Support.lean](Support.lean) checks the abstract finite-support argument
and the recovery of a unique column from converging rows. The forcing,
preservation under new factors, formula complexity and countable transfer
are paper proofs. The next question is whether some model with full
marked choice and failure of the column bound can also satisfy Σ⁰₂
Dense. This example alone gives no decision about that fragment.
