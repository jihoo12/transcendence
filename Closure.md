# What does the jump ideal know?

Research note 20 · [Limits](Limits.md) · [Index](INDEX.md)

[Note 19](Limits.md) asked whether recovering all definable numerical
answers after a jump gives a single world bounding choices of whole
objects. **No.** The distinction already occurs among models of full
comprehension. [Note 21](Collapse.md) constructs a version with a strict
gap between the worlds and the numerical answers.

## 1. Two structures with the same definable sets of numbers

For a Turing ideal M let N = J(M) be the reals computable from the jump
of some member of M. See also [Sung's study of this ideal operator](https://arxiv.org/abs/2608.25925). Work with standard integers. In the structure (N,M)
real variables range over N and an extra unary predicate on reals marks
membership in M. In the structure M real variables range over M. Both
structures permit arbitrary finite tuples of parameters of their own
sorts. Def collects externally the subsets of the integers defined by
individual formulas.

**Translation lemma.** For every such M,

    Def(M) = Def(N,M).

One inclusion restricts real quantifiers to the marked predicate. For
the other, name a real in N by a pair (A,e) where A belongs to M and
program e relative to A′ computes a total binary function. Validity and
the value at a given input are arithmetic in A. To see this, a finite
oracle transcript uses finitely many assertions of halting and
nonhalting, each expressible by number quantifiers. Equality of names
means agreement at all inputs. The marked predicate becomes existence
of a real in M agreeing with the name everywhere. Translate existential
real quantification into existence of a valid pair and universal
quantification by duality. Choose names once for the finitely many real
parameters. Induction on formulas proves the claim, with no need to
collect names for an infinite sequence.

Since N ⊆ Def(M), we obtain an exact reformulation.

    J(M) = Def(M)  iff  (N,M) satisfies full comprehension
                         in the language with the marked predicate.

In particular N satisfies full second-order arithmetic Z₂, strengthening
the ACA₀ consequence of note 19. Induction holds because numbers are
standard. Here full comprehension is a scheme in a two-sorted structure.
It does not identify the real domain with the external powerset of ω.

There is a useful further consequence. If M also has jump closure then
N = M, and the equality reduces precisely to full comprehension in M.
Conversely if M is a β-model it already has jump closure by analytic
correctness. Thus a proper gap M ⊊ J(M) requires some path errors in M.

## 2. A weaker requirement suffices to collect indices

Fix a formula P(n,X) over M. Say that B in M bounds its solutions if

    ∀ n ∃ X in M (X ≤ₜ B and M ⊨ P(n,X)).

Assume J(M) = Def(M). Then this condition is equivalent to the conclusion
of [note 19, §3](Limits.md) for P. Indeed the property that program e
in B is total binary and gives a solution at n is definable over M,
using a real agreeing with its output. The least such index at each n
therefore has a graph in Def(M). This graph is computable in C′ for some
C in M. With Z = B ⊕ C, Z′ computes the joined answers while the columns
individually are computable already in B. The reverse implication just
forgets the joined array. In particular it is enough to refute existence
of any common bound.

If M itself satisfies Z₂ the least-index graph belongs to M and the
whole array belongs to M. Hence for these models the following three
schemes are equivalent.

* Every definable total family has a common bound.
* Countable choice holds for all formulas with parameters.
* Every definable dense subclass of Cantor space has a dense sequence.

The last equivalence uses the last-marker construction of
[note 17, §1](Density.md) with arithmetic comprehension available.

## 3. The classical negative answer

The reals of the Feferman–Levy symmetric model provide the classical
failure of choice with full comprehension. See [Gitman's account of the
Π¹₂ separation](https://victoriagitman.github.io/talks/2019/04/26/a-model-of-second-order-arithmetic-satisfying-ac-but-not-dc.html)
and [the discussion of parameter-free choice](https://victoriagitman.github.io/publications/2024/01/18/parameter-free-schemes-in-second-order-arithmetic.html).
The finite constructible alephs have individual countable codes while
their supremum has none. Section 2 turns this known failure into a
negative answer even with J(M) = M = Def(M).

The more specific question is whether the failure persists where the
jump really adds information, including the weak models motivating the
experiment. [Note 21](Collapse.md) gives a construction. Its upper
structure N also supplies a direct example for the classical case.

## 4. Verification scope

[Names.lean](Names.lean) checks invariance of satisfaction under a
surjective system of names and the abstract bound-to-array argument.
The coding by oracle programs, the interpretation of marked membership
and the set-theoretic examples are paper arguments.

## 5. Two separate requirements for common bounds

Assume J(M) = Def(M) and again write N = J(M). There is an exact
decomposition of the common-bound scheme of §2, without assuming that
M itself is jump closed. It is equivalent to the conjunction below.

1. The expanded structure (N,M) satisfies countable choice for every
   formula with parameters. Witnesses may be arbitrary members of N.
2. For every W in N whose columns all belong to M, there is B in M
   computing each column separately. The indices may vary nonuniformly.

For necessity of 1 translate a total relation on N into a relation
on M asking for a valid name giving a solution. Use one real for the
index and oracle. Section 2 gives a joined sequence of such names in N.
Decode the names simultaneously by arithmetic comprehension in N.
For necessity of 2 name W by a single pair in M and ask at n for the
unique real agreeing with its nth column. The premise on columns makes
this family total in M. A common bound gives 2.

Conversely translate a total family over M into (N,M), requiring
witnesses to be marked. Choice gives W, and 2 bounds its columns. This
proves the equivalence. In particular full Dense implies choice in the
expanded upper structure even in the examples where M fails arithmetic
comprehension.

The two requirements admit different failure mechanisms. In note 21
even ordinary choice in N fails. [Note 22](Columns.md) gives a model
where 2 fails even though 1 and full marked comprehension hold.
