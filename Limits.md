# Recovering definable answers at the limit

Research note 19 · [Low solutions](Low.md) · [Index](INDEX.md)

A record can approach an answer without announcing when it has stopped
changing. We isolate this distinction in the weak models of note 17.
All the equivalences here concern ω-models, so the time indices are
ordinary natural numbers.

## 1. An experiment for a single external set

Let M be a Turing ideal, viewed as an ω-model of RCA₀. Define externally

    J(M) = {B : for some A in M, B ≤ₜ A′}.

It is a Turing ideal by monotonicity of jump and closure of M under join.
For any set B of numbers take the class E(B) of streams beginning with
some tag 0ᵉ1 and eventually constant at bit B(e). It is dense using
computable members, even when B is external. A sequence in M means its
entire array is coded by one real in M.

**Experiment theorem.** The following are equivalent for each B.

1. M contains a dense sequence of members of E(B).
2. M contains a binary array whose eth row converges to B(e).
3. B belongs to J(M).

For 1 ⇒ 2 search for the first column in each tag. This is uniform in
the code and needs no oracle for B. For 2 ⇒ 1 enumerate all finite
strings containing a 1. Retain each as a prefix and use the associated
row for the remaining positions. Such prefixes refine every cylinder,
including all-zero observations. Finite changes do not affect the limit.

For 2 ⇒ 3 the jump of the array decides whether any change occurs beyond
each proposed stage. Search for stability in the requested row. For
3 ⇒ 2 take a total computation of B in A′. At time s simulate it for s
steps using the finite stage-s approximation to A′, with default bit 0.
For each input the true run uses finitely many jump bits, all eventually
correct, so the simulation stabilizes. The array belongs to M. This is
the relativized Shoenfield limit lemma in the form needed here.

The theorem specifies **one jump of a varying world**. No single real
in M can have its jump computing every member of J(M) if J(M) is closed
under jump, by the strictness of jump.

## 2. Two exact strengths

Write Def(M) for the external subsets of the numbers definable in the
two-sorted structure M by a single ordinary formula with finitely many
parameters from M. Write Ar(M) for those definable using number
quantifiers only. Always

    M ⊆ J(M) ⊆ Ar(M) ⊆ Def(M).

The second inclusion follows by expressing oracle computations using an
arithmetic definition of halting. Neither of the two larger collections
is being assumed to be an object inside M.

**Arithmetic version.** The following are equivalent.

* E(B) has a dense sequence in M for every arithmetically defined B.
* Every A in M has an extension H in M with A″ ≤ₜ H′.
* J(M) is closed under jump.
* J(M) = Ar(M).

For the second condition take B = A″ and join the resulting oracle to
A. If X ≤ₜ A′, then X′ ≤ₜ A″ ≤ₜ H′, proving closure. Iterating closure
through the finite quantifier depth of any arithmetic formula gives
Ar(M) ⊆ J(M). Equality implies the experiments by §1. Thus the single
family B = A″, varying A, suffices for all arithmetic experiments.
[Note 18, §4](Low.md) checks the syntax placing these tests in both
Σ⁰₃ and Π⁰₃ Dense. This equivalence concerns the experiments alone.
[Note 22](Columns.md) refutes the converse for both general classes.

**Full version.** The analogous experiments for every definable B hold
exactly when J(M) = Def(M), by §1 and the inclusions above. In particular
full Dense implies this equality. For a defining formula φ(e) use it
directly inside the test for the eventual bit, so the instance does
not take the external set B as a parameter.

An immediate consequence is that in any full Dense model the ideal J(M)
is itself an ω-model of ACA₀. Its arithmetic comprehension uses only the
jump closure just proved. It need not agree with M on existential real
sentences. In the model omitting a computable infinite binary tree's
paths from [note 17, §4](Density.md), J(M) contains 0′ and therefore
a path by the finite-height test. M has no such path. For the same
example M ⊊ J(M) and J(M) ⊊ the full powerset of the numbers, the latter
by countability.

## 3. When the questions ask for entire reals

There is more information in general Dense than is visible in the
eventual-bit proof. Suppose M satisfies full Dense and P(n,X) is any
definable family with a member for every n. Then there exist **one**
Z in M and an external array W with all of the following properties.

    W ≤ₜ Z′
    for each n, W[n] ≤ₜ Z
    for each n, M satisfies P(n,W[n]).

Use the class of [note 17, §1](Density.md). Following tag n, the stream
has a final marker pair 11, then only pairs 00 or 01 encoding a solution.
A qualifying final position can be tested arithmetically and the tail
is computable in the column given that position. The formula may quantify
over a decoded real in M because the finite position supplies a reduction
for each individual tail. Density follows by appending a new final
marker after any finite input. Take Z coding a dense sequence. Locate the
first column per tag, and use Z′ to find all final markers uniformly.
Individually their positions are just integer constants, giving the
second bound. This explains precisely where the uniformity is lost.

The loss is genuine. Use the full Dense model of note 17 omitting 0′.
Let P(n,X) require X to be constant at the truth bit of n ∈ 0′, expressed
by halting computations. Every answer is computable, even without Z.
Any array of answers computes 0′ by reading the first bits, so no such
array belongs to M. In this example Z can even be computable if only
the three displayed bounds are required. This example separates the
bounds from internal countable choice. For the computable bound Z,
the unique answer array has exactly the degree of Z′.

Furthermore, no definable total family in such an M can force its chosen
members collectively to be cofinal in M under Turing reducibility. The
display gives a common bound Z in M, and §2 supplies H in M strictly
above Z. In particular M cannot admit an internally definable enumeration
of a cofinal family with unique outputs, even via formulas using real
quantifiers.

## 4. Verification boundary and follow-up

[Limits.lean](Limits.lean) verifies uniqueness of eventual bits, stability
under prefix replacement, production of a dense array from approximations,
coverage of all tags and recovery from a given column selector. The layout
assumptions abstract the elementary finite-string coding. The oracle
computations, model comparisons and the whole-real bound are paper proofs.

[Notes 20](Closure.md) and [21](Collapse.md) answer the following
question negatively, including for M strictly smaller than J(M).

Does equality J(M) = Def(M) force the common bound for arbitrary total
families in §3? A potential counterexample would have enough jump power
to recover every definable numerical answer, while some definable family
of nonempty classes still requires witnesses escaping each single world.
This asks whether the gap between numerical information and choice of
objects persists for this specific notion of world.
