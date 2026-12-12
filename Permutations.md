# Which answers can be put on the diagonal?

Research note 32 · [Finite questions](Tokens.md) · [Index](INDEX.md)

Fix a world B. Suppose a record accessible from B presents a list of
all the records that B can answer, by estimates converging separately
at every bit. Reverse the diagonal bits of the limiting list. Cantor's
argument guarantees that this produces something beyond B.

**Question.** If the entries of the list and their multiplicities stay
fixed, how much control do we have over this missing answer?

**Answer.** Exactly as much as local observation allows. Every bit stream
approximable from within the world but outside its access cone can occur.
Even the presentation can be kept unchanged apart from a finite permutation
of the rows at each stage. The permutations and their inverses converge
pointwise. There need be no accessible code for the final permutation.

The ordinary infinite greedy matching is from [Brlek, Mendès France,
Robson and Rubey, *Cantorian Tableaux and Permanents*, §6, Theorem 11](https://arxiv.org/pdf/math/0308081#page=10).
They study ordinary diagonals of binary expansions. We apply the matching
to access cones, with complemented target bits, and give a finite
procedure for changing observations. [Greedy.lean](Greedy.lean) verifies
the matching and that procedure.

## 1. Exact statement

Use standard finite tokens, numbered by a computable bijection with
the natural numbers. We can convert directed contexts to sequential
stages by taking the first t tokens as a context. They eventually
contain any fixed context. Conversely one may use a context's code
as time, as in [note 30](Tokens.md). Both conversions are computable.

Write I = {X : X ≼ B}. It is a Turing ideal by finite evidence. Let
L(I) be the external streams D that are pointwise limits of binary
arrays in I. In the usual notation L(I) = J(I) by the limit lemma.
Members of L(I) need not be records in the original domain.

Suppose A ∈ I, written A(t,e,i), converges at every (e,i). Write
R(e,i) for the limit. Assume its row range is exactly I. Repetitions
are allowed and indices distinguish equal rows. Consider sequences
of permutations pₜ of the natural numbers with the following properties.

1. The graph of the sequence is in I.
2. Each pₜ fixes every index greater than t.
3. The pₜ converge pointwise to a permutation p.

The reordered observations are A(t,pₜ(j),i). They belong to I by
finite evidence and converge to R(p(j),i). The set of possible
anti-diagonals is

    { j ↦ 1 − R(p(j),j) : such sequences of permutations } = L(I) ∖ I.

The forward inclusion is immediate. The diagonal bits are approximated
by a record in I and their limit differs from every row, since p is onto.

## 2. Choosing the limiting permutation

Fix D in L(I) outside I. Position j and row e are compatible if

    R(e,j) ≠ D(j).

Every position has arbitrarily large compatible row indices. There
are infinitely many finite sets taking the opposite bit at j, all
in I. Every row has arbitrarily large compatible positions. If a row
eventually agreed with D, closure under finite changes would put D in I.

In increasing order of j choose the least unused compatible index p(j).
There is always a choice. No row is repeated. To see that every row e
is chosen, use induction on e. Wait until all smaller indices have
been chosen and take the next compatible position for e. If e is
still unused, it is chosen there. Thus p is a permutation and its
anti-diagonal is D.

## 3. Making each snapshot a genuine permutation

Let d(t,i) in I converge to D(i). At time t replace the compatibility
test by A(t,e,j) ≠ d(t,j). Make t proposals, for j from 0 through t−1.
In each search take the first compatible, previously unproposed index
below t. If none exists use t as a fallback. On an early snapshot
several positions may propose t.

Start a permutation of 0,…,t at the identity. For each j < t, if its
proposal is already assigned to a position below j, leave the current
permutation unchanged. Otherwise swap the proposed image with the
current image of j, wherever the proposed image occurs. Extend by the
identity outside 0,…,t. This is the procedure in Greedy.complete.
The resulting pₜ is always a permutation. No step changes an earlier
committed position. Each stage uses only the two current finite tables
and bounded work. Computing the entire sequence uses no oracle beyond
A and d.

For a fixed j all proposals through position j eventually agree with
the limiting choices. Induct on the position. After earlier proposals
stabilize, only the finitely many tests through the first successful
row of the true search must stabilize, and t must grow beyond that row.
Thereafter the proposed prefix has no repetitions, so completion keeps
every one of its assignments. This proves pₜ(j) → p(j). The inverse permutations
also converge. For any e choose the unique j with p(j) = e. Once
pₜ(j) = e, one has pₜ⁻¹(e) = j. This uses pointwise convergence and
bijectivity, without a computable stabilization modulus.

## 4. Existence of local lists

For ordinary Turing access every world has a list of this form. At
time t and row e simulate program e with oracle B on inputs up to i.
Give the ith output if all these computations have converged with
binary outputs by time t, and give zero otherwise. In the limit a
total binary program gives its output. Any other program gives the
finite prefix before the first failure followed by zeros. All rows
are B-computable individually and every B-computable real occurs.
The entire approximation is B-computable.

The same construction works when I has a greatest Turing degree, by
using a representative of that degree in I. It is an additional
hypothesis for arbitrary access. For example a cone with uncountably
many records has no such list. For ordinary access the theorem gives

    possible anti-diagonals at B = {D : D ≤ₜ B′ and D ≰ₜ B}.

An inaccessible anti-diagonal can still be an actual record at a
different world. In [note 23](PerfectIdeal.md) take any B and a missing
column of the fixed gap experiment. It belongs to the record domain,
is computable from 0′ and hence B′, and is inaccessible from B. Thus a
suitable reordering realizes it. At a computable B the same list can
also be reordered to give 0′, which is absent from that entire domain.

There is a limit on converting diagonal escapes into a new axiom.
Suppose every world has an exact local list and the anti-diagonal of
every such list must be an actual record somewhere. Then for each B
every element of L(I) is a record, by the theorem and I being contained
in the domain. In particular B′ is a record for each B. The entire
domain is jump closed, so a gap array has a joined limit record. Its
sections are accessible from it by E. This contradicts G. Requiring
some reordering per world to have an available anti-diagonal is
consistent, as the preceding example shows.

## 5. Checks and limitations

The proof is about standard tokens. It uses arbitrary finite revisability
of the permutations at later stages. Restricting to a single permutation
computable from B, or bounding how many times its values may change,
is a different problem, treated in [note 34](Costs.md).

In [Greedy.lean](Greedy.lean), Rich and Often express the two unbounded
compatibility conditions. Theorems injective and onto give the limiting
permutation. Theorems finitePermutation and reorderStable give the
bounded finite procedure and pointwise convergence. Theorem diagonal
checks the limiting reordered table and anti-diagonal under the two
compatibility assumptions and the convergence hypotheses. The facts
about oracle access and the existence of the relevant approximations
are paper arguments.
