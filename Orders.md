# How much of the world order is determined by the observations?

Research note 31 · [Axiomatic draft 0.4](Tokens.md) · [Index](INDEX.md)

Two records have the same degree of access if each can answer the other.
The degrees inherit a partial order. We study models whose finite tokens
are the actual hereditarily finite sets. All cardinalities and sequences
in this note are external, in ordinary ZFC.

**Representation theorem.** Up to isomorphism, the possible orders
of degrees in draft 0.4 are exactly the join semilattices L satisfying

* L has a least element,
* its cardinality is at most that of the continuum,
* some countable subset of L has no common upper bound.

For sufficiency we can keep the same tokens, the same records, the same
relation of answering individual questions and even the same computable
gap experiment. Only the primitive comparison of access changes.

Recall that a join is a least upper bound of two elements. A countable
unbounded subset need not be cofinal. For example the pairs (n,0) in
ω × ω₁ with coordinatewise order are unbounded, yet no pair in
the list lies above (0,1).

## 1. Necessary properties

The least element and finite joins follow from finite evidence by
[note 30, §3](Tokens.md). Extensionality on countably many tokens
bounds the number of records by the continuum. The gap supplies a
countable unbounded family. These arguments do not require any
choice of coding of finite computations.

## 2. A supply of independent records

Take the splitting map F from [note 23](PerfectIdeal.md) over the full
set of reals. Its image P has size continuum. Every finite tuple of
distinct elements of P is 1-generic. Use as record domain

    M = {X : some finite S ⊆ P has X ≤ₜ ⊕S}.

A finite join can use any fixed order on the tuple. Different orders
give Turing-equivalent reals. Say S supports X if the displayed
reduction holds.

**Intersection lemma.** If S and T support X then S ∩ T supports X.

Fix two reductions. On the product indexed by S ∪ T the event that
the two runs have conflicting outputs on some input is c.e. open.
It fails on the actual tuple, so some finite neighborhood of the tuple
forbids conflict. Keep the S ∩ T coordinates fixed. On each input search
for convergence of the first program by freely extending the remaining
S stems. This is a search using only the shared coordinates and finite
constants. It succeeds because the actual first run converges. Any
output agrees with the actual second run, since the latter can be kept
fixed without disturbing the freely chosen coordinates. The empty union
case is immediate.

This is the relative minimal-pair argument for mutually 1-generic
reals. See for example [Slaman and Soskova, proof of Proposition 1](https://math.berkeley.edu/~slaman/papers/LocalGlobalEnumeration.pdf#page=13).
The source of the simultaneous genericity is [Hirschfeldt, Jockusch
and Schupp, Theorem 7.24](https://www.math.uchicago.edu/~drh/Papers/Papers/metric.pdf#page=55).

Choose a support of minimum size among the subsets of one given
support. Intersection shows it is contained in every support, hence
is unique. Write s(X) for this least support. We obtain

    s(G) = {G}                              for G ∈ P,
    s(X) ⊆ s(Y)                             if X ≤ₜ Y,
    s(X ⊕ Y) = s(X) ∪ s(Y).

The first identity uses noncomputability of a 1-generic real, the
second uses composition, and the third uses both projections and the
fact that the union supports the join. An empty least support is
equivalent to computability.

## 3. Realizing any allowed order

Let a₀,a₁,… be an unbounded sequence in L. For the distinguished
generators Uⱼ = F(0ʲ1 followed by zeros) assign label aⱼ. Extend this labeling to
a surjection ℓ from P onto L. Removing countably many paths leaves
continuum many. Put

    v(X) = join of the labels ℓ(G) for G ∈ s(X),
    X ≼ Y   iff   v(X) ≤ v(Y).

The empty join is the least element. The finite subsets under union
form the free join semilattice with bottom, the elementary algebraic
fact used here. See [Veltri, §4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol195-fscd2021/LIPIcs.FSCD.2021.22/LIPIcs.FSCD.2021.22.pdf#page=9).
Thus v is monotone for Turing reduction, sends a tagged join to the
join in L and is onto, already on P. The access quotient is exactly L.

Finite evidence holds by [note 30, §6](Tokens.md). The computable limit
matrix of [note 23, §2](PerfectIdeal.md) has columns Uⱼ, so it
witnesses the gap in the new order. For the observation scheme, the
truth bits of any formula with parameters, even using this particular
access relation, form an external real. Jump cofinality of M among
**all** reals gives an approximating matrix in M. This uses the full
external construction. For a restricted upper model, an arbitrary
external labeling need not preserve comprehension. A labeling definable
in the upper structure suffices when that structure has full comprehension.

For example the same experiment permits both the chain of natural numbers
and the finite subsets of P ordered by inclusion. For the latter label
G by {G} and use the join map to reach nonsingletons. In the former
every two records are comparable. In the latter distinct generating
paths are incomparable. The data of the gap alone decide neither.

## 4. If each world must be countable

Consider the extra semantic requirement that each cone

    I(B) = {X in M : X ≼ B}

be countable externally. On this same record domain M, the orders
possible under that requirement are exactly those in the theorem
which in addition have cardinality continuum and have countable
principal lower sets. Necessity follows since M has size continuum
and each degree class lies in a countable cone. For sufficiency discard
duplicates from the given unbounded family and label the distinguished
generators bijectively with its elements. Extend to a bijection from
P to L. Every X ≼ B has support among the countably many paths whose
labels are below v(B). There are countably many finite subsets of that
set, each computing only countably many records.

One can insist that the bottom class consist exactly of the computable
records. Omit the least element from the bijection and from the
unbounded sequence. The empty join supplies it. With countable cones
on this domain the order cannot be linear, because in a linear order
an unbounded sequence is cofinal and its cones would exhaust M.

## 5. Local enumeration still leaves different orders

Strengthen countability by requiring a local list as in
[note 32](Permutations.md). Each world B must have a record accessible
from B whose limiting rows enumerate precisely I(B). Here are two
models on M with computable bottom and this extra property.

* Label G by {G} and use finite subsets with union. The cone of B
  consists precisely of the reals computable from the join of s(B).
* Use finitely supported functions from binary streams to natural
  numbers ordered pointwise, with pointwise maximum. For each stream
  z and each positive integer k label a distinct generator by the
  function supported at z of value k. Use a bijection between generators
  and such pairs. Every finite vector is a join of labels. There are
  only finitely many generators labeled below any fixed vector v(B).
  The cone of B consists exactly of the reals computable from their
  join.

Use a countably infinite set of distinct generators for the gap in
both cases. No finite set of generators can have all their labels below
its join. In each case the indicated greatest Turing degree in I(B)
gives a local listing by the prefix truncation algorithm of note 32.
The orders are different. Every element of the first is the join of
finitely many atoms, where an atom is a minimal nonzero element.
A function taking value 2 in the second is not such a join.

## 6. Removing the gap while keeping strict extension

One cannot deduce G merely from the absence of a last world. On the
same M let computable B have just the computable records below it,
and for noncomputable B set X ≼ B if X ≤ₜ B ⊕ 0′. This is transitive,
contains Turing reduction and realizes ordinary tagged join as least
upper bound. Every cone is countable. There is no greatest world
because M is uncountable. Nevertheless any external countable sequence
of records has a bound. For its joined real W use the noncomputable
world F(W). Its join with 0′ computes W. The observation scheme holds
as in §3. This satisfies F, R, E and O of draft 0.4 while refuting G.

## 7. Boundaries

[Orders.lean](Orders.lean) verifies the algebraic representation step
from the support laws, including the quotient comparison, joins and
escape of a designated sequence. The computability and cardinal
arguments are paper proofs. The classification uses the possibility
of varying one relation. It does not classify degree orders of Turing
ideals under Turing reducibility itself.
