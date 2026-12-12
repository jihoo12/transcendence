# A missing limit with no coded sequence witnessing the failure

Research note 26 · [Density metric](Metric.md) · [Index](INDEX.md)

**Theorem.** There is a countable Turing ideal M with N = J(M) such
that

* N is a β-model, and (N,M) satisfies comprehension for all formulas
  in the language marking M.
* Every δ-Cauchy array coded in N with columns in M has a limit in M.
* Some B in N is arbitrarily well approximated in δ by members of M
  but has no coarse description in M.

Thus even full marked comprehension cannot in general collect a sequence
of marked approximants. The last two statements refer respectively to
coded sequences and relative closedness as in [note 25](Metric.md).
In particular the expanded structure fails countable choice. The
witnessing relation on B and one candidate is just marked membership
together with an arithmetic distance test. Specifically
δ(B,C) < 2⁻ᵏ is Σ⁰₂ in B and C by guessing a strictly smaller positive
rational and a threshold after which all prefix discrepancies are below
that rational.

We first prove the metric separation by a countable construction with
N closed under arithmetic comprehension. A set-forcing variant then
gives the stronger comprehension and correctness claims. These are paper
arguments. The individual ingredients include the genericity argument
of [Hirschfeldt, Jockusch, Kuyper and Schupp, §4](https://www.math.uchicago.edu/~drh/Papers/Papers/coarsereducibility.pdf#page=19)
and the coding method of [note 21](Collapse.md). We give the preservation
details because the two requirements on each new oracle interact.

## 1. What must be preserved?

Fix a 1-generic real X, written as the computable interleaving of a
sequence X₀,X₁,… . A real U is 1-generic relative to H if for every
H-computably enumerable set of binary strings, U has a prefix in the
set or a prefix with no extension in it. Such reals exist by successively
meeting or avoiding the countably many tests. Fix X computable in 0′
by using this oracle to decide at each step whether a witnessing
extension exists, choosing one if possible and increasing the length
in either case. Regrouping coordinates by
a computable permutation preserves this definition, since preimages of
effectively open sets are effectively open and cylinders form a basis.

Start at H₀ computable. At step i require the tail starting with Xᵢ to
be 1-generic relative to Hᵢ. Write H = Hᵢ, U = Xᵢ, and T for the tail
after U. Then U is 1-generic relative to H and T is 1-generic relative
to H ⊕ U. We use [Yu's splitting theorem, stated as Theorem 4.1
here](https://www.math.uchicago.edu/~drh/Papers/Papers/coarsereducibility.pdf#page=19).
It says that a finite interleaving is 1-generic relative to H exactly
when each part is 1-generic relative to H and the other parts together.

We seek an extension Hᵢ₊₁ which computes a coarse description Yᵢ of U,
keeps T 1-generic relative to Hᵢ₊₁ and does not newly compute any member
of a specified countable collection of reals. At the same time we want
to put the entire collection below Hᵢ₊₁′. This last requirement concerns
the jump. Direct computation of all the old reals would contradict the
preservation condition.

### A fact about relative genericity

If U is 1-generic relative to H ⊕ D and D ≤ₜ H ⊕ U, then D ≤ₜ H.
Consider the strings for U giving a wrong bit in the proposed computation
of D. This test is enumerable in H ⊕ D. The true U has no prefix in
it, so a finite prefix blocks every wrong output. With this prefix as a
constant, search in H for any convergent extension at each input. The
actual U ensures termination and the absence of wrong outputs ensures
correctness.

Now partition the bits of U into k ≥ 2 residue classes modulo k.
Let U outside j denote the join of all classes except j. For each
D not computable in H, there is a j such that

    D is not computable from H together with U outside j.

Otherwise by Yu's theorem each residue is 1-generic relative to H, D
and all other residues together, since adding D there does not change
the oracle degree. The reverse direction of Yu's theorem gives
1-genericity of U relative to H ⊕ D. The previous paragraph contradicts
D not computable in H. This is the deletion argument of the cited
Theorem 4.2, relativized.

## 2. A coarse description preserving old failures

A condition for Y gives bit 0 and finitely many complete initial
dyadic blocks Iₘ = [2ᵐ,2ᵐ⁺¹), together with a positive rational ε ≤ 1.
An extension may append blocks, each differing from U on at most an
ε fraction of its positions. It may also reduce the tolerance for
subsequent blocks. Arbitrarily long prefixes and arbitrarily small
tolerances can be required, since copying U works. Their union Y is
a coarse description of U. Indeed the block error fractions tend to
zero, and the prefix error has at most twice the asymptotic block bound.

**Preservation of one nonreduction.** Fix a condition p, a program
and a D not computable in H. Choose k > 4/ε and a residue j as in §1.
Extend the prefix by exact blocks of U far enough that every later
block has fewer than an ε/2 fraction of its positions in residue j.
This is possible since the fractions tend to 1/k. Call the new prefix σ.

For finite extensions of σ consider the following test on each appended
block. Ignore residue j and allow at most ε/2 times the *whole* block
size in errors on the remaining positions. This test is decidable using
U outside j, with σ and the finite parameters hardwired. It sandwiches
two conditions on appended blocks.

* Every extension passing the test respects the original tolerance ε.
* Every extension respecting tolerance ε/2 passes the test.

If some passing extension yields a wrong output with oracle H joined
to the proposed Y, retain that extension. Otherwise, if every input
admits a converging finite run on some passing extension, one can
compute D from H and U outside j by searching for these runs. This
contradicts the choice of j. Hence some input admits no such run. Keep
σ and reduce the tolerance to ε/2. By the second inclusion this forces
divergence at the indicated input. All computation searches may be made
on complete blocks, since the prefixes can always be lengthened.

For every program this gives a dense set forcing failure to compute D.
The argument works separately for all old D not computable in H.

**Preservation of the unused tail.** Fix any enumeration test relative
to H ⊕ Y and a condition p. Enumerate the strings which enter the test
via some finite extension of the Y prefix allowed by p. This projection
is enumerable in H ⊕ U by the block checks. Since T is 1-generic in
that oracle, either a prefix of T enters, in which case take the
witnessing extension, or there is a prefix of T no extension of which
can ever enter. The negative decision persists since every later finite
run has an allowed finite witness. This is a dense requirement for each
test. The resulting T stays 1-generic relative to H ⊕ Y.

## 3. Adding a sequence at the jump

Let r be a real coding the old collection in some order. Use the
matrix forcing of [note 21, §1](Collapse.md). A condition fixes finitely
many bits and locks finitely many rows to the desired r-bits beyond
specified thresholds. Meeting all bit and lock requirements gives a
matrix G with r ≤ₜ G′ by row limits. Write K = H ⊕ Y.

For a fixed condition the permitted extra finite bit assignments are
decidable with finitely many constants, the locked row numbers, thresholds
and values. No further locks are needed in this test. Given a program
and D not computable in K, secure a finite wrong output if possible.
Otherwise convergence on each input on some compatible finite assignment
would compute D in K. Some input therefore has no such convergence, and
future locks cannot create one. This preserves all the old failures from
§2. For each enumeration test relative to K ⊕ G, project the test using
these same assignments. Its projection is enumerable in K. Applying the
1-genericity of T relative to K as in §2 keeps T 1-generic relative to
K ⊕ G. Put Hᵢ₊₁ = K ⊕ G.

## 4. The countable example

At stage i take Nᵢ to be all reals arithmetic in Hᵢ ⊕ X. These are
countable and nested, and each Nᵢ is closed under arithmetic
comprehension. Apply §§2–3 to this old collection by taking descending
chains meeting the countably many dense requirements. In §3 one can
choose any external enumeration of Nᵢ. Put

    M = ⋃ᵢ {C : C ≤ₜ Hᵢ},        N = ⋃ᵢ Nᵢ.

Then J(M) = N. One inclusion uses arithmetic closure. For the other,
the enumeration coding puts all reals of Nᵢ below Hᵢ₊₁′. In particular
HIGH holds. The induction also gives

    M ∩ Nᵢ = {C : C ≤ₜ Hᵢ}.

Indeed a member of Nᵢ not computable from Hᵢ remains in every later
old collection, and each step preserves that nonreduction. Thus if W
in Nᵢ has all columns in M, they are all computable from Hᵢ. This
proves the column bound and hence upper-coded completeness by
[note 25](Metric.md).

Let B store Xᵢ in increasing order on Rᵢ, the positive-density sets
from note 25. Then B is computable from X and belongs to N. Keeping
just the first m streams and replacing each by its coarse description
Yᵢ gives a member of M within 2⁻ᵐ of B. The finite initial part contributes
zero to the distance. The unused sets have total density 2⁻ᵐ.

No member of M is a coarse description of B. Otherwise a representative
computable in some Hᵢ gives a coarse description of Xᵢ computable in Hᵢ
by restriction to Rᵢ. A 1-generic relative to Hᵢ cannot have such a
description. For each Hᵢ-computable candidate and each length bound,
the strings witnessing more than half disagreement at some larger
prefix form a dense Hᵢ-enumerable test, by appending sufficiently many
opposite bits. This proves the promised metric separation.

Here B is computable in 0′ by the choice of X. Consequently the
approximation b in [note 25, §6](Metric.md) for this B can be taken
computable. The failure of closedness gives a single parameter-free
dense class, both Σ⁰₃ and Π⁰₃, with no dense sequence in M. This is
compatible with upper-coded completeness and with the column bound.

## 5. Full comprehension with the marked predicate

Here is a variant obtaining the full theorem. We work first in a set
forcing extension of a ZFC ground containing X. At stage i of an
ω-length finite-support iteration let Vᵢ be the intermediate universe,
starting at the ground. Replace Nᵢ above by all reals of Vᵢ. Use a
product of the Y forcing from §2 with a combined collapse and matrix
forcing in Vᵢ. A condition of the second factor consists of

* a finite partial map σ from ω to the reals of Vᵢ,
* finite bit assignments to G(j,n,t) and finitely many locks fixing
  G(j,n,t) = σ(j)(n) for all t past a given threshold.

Require each j used in the matrix part to be in the domain of σ.
All data must be consistent and all commitments must be preserved.
Dense requirements give a total surjection onto the old reals by adding
fresh j, and the locks put the whole enumeration below G′.

Factor the product by taking Y first. The dense requirements of §2
belong to Vᵢ, including one for every old nonreduction and program.
In the subsequent forcing, the bit tests of §3 still apply. Any finite
assignment compatible with the existing bits and locks can be made
using just new bits and, for fresh j, the fixed old zero real as σ(j).
Thus no access to the whole enumeration or to the oracle values of old
σ(j) is needed beyond the finite lock constants. Genericity meets all
required dense sets regardless of the original size of the collection.

Define Hᵢ, M and N as before. Every Nᵢ becomes countable at the next
stage, and the final extension satisfies choice, so N and M are
countable there. Arithmetic truth about fixed reals is absolute. All
arguments of §4 apply. In addition N is β-correct. In the stage where
a tree appears, it has a path or an ordinal ranking, and that evidence
continues to hold.

### The symmetry needed for comprehension

Fix a formula over M with parameters in M and work over a stage Vᵢ
containing them. In the remaining iteration any two conditions can be
strengthened to conditions with isomorphic cones below them. Here the
isomorphisms must preserve the name for M, and we detail this extra
point.

At a single Y factor, lengthen both prefixes to the same number of
blocks by copying U and reduce the two tolerances to their minimum
after lengthening. The cones are isomorphic by replacing one fixed
prefix with the other, leaving future blocks and tolerances intact.
This changes Y by only finitely many bits. At a combined factor, move
the finite domain of the first σ off the second by a finite permutation
of the integers j, moving its matrix data with it. Take the union with
the second condition. Restrict the domain cone to the inverse image
of this union. The permutation gives an isomorphism of the strengthened
cones and acts on G by a computable reindexing.

Proceed along the finitely many active blocks of the two conditions.
After the preceding cones are identified, transport the names to the
same side. Extend on that side to decide the finite lengths, bit
strings, tolerances and finite domains needed for the two moves.
Reflect the strengthening back along the existing isomorphism.
The actual real values assigned to σ need not be decided. Disjoint
domains give compatibility for all values. The single-block moves now
extend the identified cones through this block. They lift to subsequent
forcing names by transport, since X is fixed and the rule at later
blocks uses all reals of the then current universe. After the last
active block the remaining iteration uses the same rule on both sides.
This gives the claimed cone isomorphism. Equivalently, one can transport
names recursively under the isomorphisms and use the forcing theorem
at each successor stage.

Earlier fixed Hᵢ and the given parameters have constant names. The
changed Y and G components in each further finite join are Turing
equivalent to their original values. Thus the isomorphism preserves
the ideal generated by those joins. It need not fix an enumeration
of them. This is why the argument is made for the predicate M.

Two conditions therefore cannot force opposite answers to the given
formula at any numeral. Decisions are dense. Separation in Vᵢ using
the tail forcing relation gives the defined real in Vᵢ. Consequently
Def(M) ⊆ N. The reverse inclusion follows from J(M) = N. By the
translation lemma of [note 20](Closure.md), (N,M) has full marked
comprehension. The failure of relative closedness now witnesses why
choice to code an approximating sequence cannot be inferred from that
comprehension.

### Countable transfer

Finally the existence statement transfers back to the ground. Code
the countable real domains and satisfaction tables of the two-sorted
structure with the marked predicate. Their correctness, the
comprehension scheme, J(M) = N, the column bound and the metric
separation (including B ≤ₜ 0′) are arithmetic in these codes, with all
real-domain quantifiers replaced by indices. β-correctness adds a
universal
quantifier over possible external paths. Existence of the countable
coded example is therefore Σ¹₂. Apply [Shoenfield absoluteness](https://www.cs.auckland.ac.nz/~nies/Students/Grochowicz_Hons_2025.pdf#page=13)
between the ground and its forcing extension, as in
[note 21, §6](Collapse.md).

## 6. Scope

The countable chain in §4 suffices for the separation under arithmetic
closure. The forcing and symmetry in §5 are used to obtain full marked
comprehension and β-correctness. Both arguments are external model
constructions. Neither is a formal proof over a weak subsystem or a
Lean verification. The result concerns sequences coded by the specified
upper ideal. The finite approximants in §4 do constitute an external
sequence.
