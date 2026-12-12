# Finite questions and a basic relation of access

Research note 30 · Axiomatic draft 0.4 · [Index](INDEX.md)

What can a world answer? In this draft the primitive comparison is

    X ≼ B    meaning that world B can answer the entire record X.

A record gives a yes or no answer to each finite question. An observer
may test some answers directly, may justify others by finite evidence,
and may revise still others as a context grows. We specify which finite
inferences must preserve access. The axioms leave room for different
notions of access beyond those inferences.

There are no primitive numbers, time steps, programs or Turing degrees
in the language. The finite objects are hereditarily finite sets.
Arithmetic is recoverable within this small universe. The use of this
universe, classical logic and a schema for arbitrary formulas is a choice
of foundation. We do not derive logic or the concept of finiteness from
observation alone.

**Results.** This theory interprets full second-order arithmetic Z₂
and has an interpretation back in Z₂. The access order has substantial
freedom even when every record and every bit is held fixed. In the
standard finite universe its possible quotients are classified in
[note 31](Orders.md). This distinction matters when using the axioms
to draw conclusions about the structure of worlds.

## 1. Objects and language

There are two sorts. Lowercase letters are finite tokens. Uppercase
letters are records. The primitive symbols are

* an empty token 0, token membership ∈ and adjunction x ◁ y,
* application R(x), a proposition about a record and a token,
* access X ≼ B between records.

Adjunction adds y as one element to x. All ordered pairs in the sequel
are Kuratowski pairs built using 0 and adjunction. We write R(x,t)
for application to the pair and R(j,x,t) using nested pairs in a fixed
order. A bit b in an informal display ranges over false and true only.
A context is just a token t, considered as a finite set. A refinement
u of t satisfies t ⊆ u. Unions give common refinements. No preferred
order for accumulating the elements of a context is specified.

Two useful fragments of the language are as follows.

* A token formula quantifies only over tokens. Record parameters may
  occur in applications. Record equality and access are excluded.
* A bounded test is a token formula whose quantifiers are all restricted
  to the members of token terms, with the bound variable absent from
  the bounding term.

## 2. Axioms

**F. Finite tokens.** Tokens are extensional, 0 has no members and

    z ∈ (x ◁ y)  ↔  z ∈ x or z = y.

For every token formula θ with parameters use adjunction induction

    θ(0) and ∀x,y (θ(x) and θ(y) → θ(x ◁ y))  →  ∀x θ(x).

This is the hereditarily finite set theory of [Świerczkowski](https://www.impan.pl/shop/en/publication/transaction/download/product/88124#page=2)
with fixed record predicates allowed in induction. See also
[Paulson, §2.2](https://arxiv.org/pdf/2104.13792#page=4).

**R. Records.** There is a record. Two records with the same answers to
all tokens are equal. Access is reflexive and transitive. Records with
mutual access need not be equal.

**E. Finite evidence.** Fix two bounded tests δ₀(x,w) and δ₁(x,w),
with arbitrary token parameters and a finite list of record parameters
R₁,…,Rₖ. Suppose for each x exactly one of

    ∃w δ₀(x,w)      and      ∃w δ₁(x,w)

holds. Then there is a record X with X(x) iff ∃w δ₁(x,w). Require also

    ∀B ((R₁ ≼ B and … and Rₖ ≼ B) → X ≼ B).

The list includes every record parameter of the two tests. For the
empty list X is accessible from every world. A certificate w can have
any finite size. Its verification uses only the displayed inputs and
finite tests. In particular a certificate may include negative answers
to explicitly asked questions. Failure to find a certificate does not
count as a certificate for the opposite bit.

**O. Observation.** For every formula φ(x) in the full language with
parameters, there is a fresh record A such that

    ∀d ∃s ∀t ⊇ s ∀x ∈ d   (A(x,t) ↔ φ(x)).

At any finite resolution d the entire display eventually agrees with
the truth of φ. A need not tell the observer when it is correct.
The production of A is an existence assertion. We do not require A
to be accessible from the parameters of φ.

**G. Gap.** Write Row(A,j,X) for

    ∀x ∃s ∀t ⊇ s    (A(j,x,t) ↔ X(x)).

There is a single record A satisfying both clauses

    ∀j ∃X Row(A,j,X),
    ∀B ∃j ∀X (Row(A,j,X) → ¬(X ≼ B)).

The second clause allows a different missing part for each world. The
first ensures the parts exist as records. The scheme O by itself would
allow a limit which has no corresponding record.

## 3. First consequences

**Limits are unique.** If two records answer one row, take for each x
the union of the two stabilization contexts. Both answers agree there.
Use record extensionality.

**Finite combinations exist.** E produces a constant zero record
accessible from every world. It also produces a record X ⊕ Y with X
and Y in two disjoint tagged sections and zero elsewhere. Section
extraction is a bounded test, hence X,Y ≼ X ⊕ Y. Every common upper
bound has access to the combination by E. Thus access modulo mutual
access is a join semilattice with a least element.

**Every world extends strictly.** For B choose a missing part X of G.
Then B ≼ B ⊕ X and B ⊕ X ≼ B would imply X ≼ B. Repeating the join
for any finite list of requests gives a bound for them all. The
induction needed here for arbitrary formulas is proved below.

**The whole is unavailable.** There is no record W with section W[j]
equal to the jth limit for every j. Otherwise each section is accessible
from W by E. In particular the scheme of unrestricted comprehension
for actual records is inconsistent with G. Even the token formula
expressing eventual truth of a bit of the fixed gap array cannot be
realized by such a record. This does not preclude an observation of it.

## 4. Recovering induction and numbers

Observation upgrades the restricted induction in F to adjunction
induction for all formulas. Let φ satisfy the base and step and fix
any target z. Take a transitive token D containing z. Its power set
P(D) is another finite token. Use O with d = P(D) and choose one
correct snapshot t. Apply F to the token formula

    u ⊆ D → A(u,t).

Indeed if x ◁ y ⊆ D, then x ⊆ D and y ∈ D, so y ⊆ D by transitivity.
Thus the correctness needed for x, y and x ◁ y holds simultaneously.
The hypotheses about φ transfer the step to the snapshot. Since z ⊆ D,
the conclusion gives φ(z).

The finite facts used here already follow in F. Adjunction induction
forms unions and images under a token operation by adding one element
at a time. For a power set, start with {0} and at the step from x to
x ◁ y add the images u ◁ y of the old subsets u. For a transitive
container of x ◁ y, take the union of transitive containers of x and y
and adjoin x ◁ y. Every member of x ◁ y is already in the union.
This proof concerns internal finite sets, even in nonstandard models.

The finite von Neumann ordinals give the number sort. Zero is empty
and successor sends n to n ◁ n. Addition and multiplication are defined
by finite function tables for their usual recursions. A recursive
table is extended by adjoining its next ordered pair, and induction
gives uniqueness. The ordinary induction scheme on ordinals is
available with arbitrary parameters. Equivalently, a counterexample
below a given ordinal would have a least counterexample in that finite
ordinal together with its endpoint. Full adjunction induction gives
separation on each finite set, including for these formulas.

For background on the precise finite set theory needed for arithmetic,
see [Kaye and Wong, *On Interpretations of Arithmetic and Set Theory*](https://doi.org/10.1305/ndjfl/1193667707).
The transitive-container argument matters here.

## 5. Strength

**Interpreting Z₂.** A name for a set of numbers is a record D such
that at each ordinal n the bit D(n,t) is eventually constant under
refinement. Validity means that some context settles either yes or no
at n. Identify valid names agreeing on every eventual bit. The
membership test n ∈ D is eventual yes. Translate set quantifiers
using valid names and number quantifiers using finite ordinals.
All translations are formulas of the present language. A comprehension
instance for such a translation follows by applying O on ordinal inputs,
with any fixed answer on nonordinals. Taking d to be a singleton gives
the required eventual bits. Section 4 supplies induction. Thus the
quotient interpretation satisfies full second-order arithmetic.

**Interpreting the axioms in Z₂.** Use Ackermann coding of finite
sets, where i ∈ j means bit i of j is 1. Every number codes a token.
Adjunction sets a bit and subset implies ordinary numerical inequality.
Interpret the records by the ideal M of [note 23](PerfectIdeal.md),
using token codes as bit positions. Take ≼ to be Turing reducibility.
Induction for F follows by strong induction on the code, since a
nonempty code can be decomposed by removing one set bit and the bit
position and the remainder are both smaller.

For E search through all codes of possible certificates on the two
sides in parallel. A bounded test can be decided from the named
parameters by traversing finite sets. The unique answer promise makes
this a total computation. It is computable from the finite join of
those parameters, even if they have no designated common upper bound
in the premise. This gives both existence and the access clause.

For O, comprehension after translating the fixed formula gives its truth
bits in the upper model. Jump coverage gives a marked time approximation
by [note 24, §3](TwoLevels.md). At context t use the numerical code
of t as the time. For each finite d a maximum stabilization time exists
by induction. Take s with code at least this maximum. Every t ⊇ s then
works. For G use the uniformly approximated independent columns of
[note 23, §2](PerfectIdeal.md), replacing time by context code as before.
Pairing and unpairing tokens are computable and default bits outside the
intended tuple shapes may be zero.

These are interpretations in both directions. The construction uses
definable predicates in Z₂ and works with internal finite objects.
It gives equiconsistency. It does not identify the primitive relation
≼ in every model with Turing reducibility. The two presentations have
different amounts of structure.

## 6. What is fixed by finite evidence?

In a model with standard finite tokens, every Turing computation of
a total binary answer from B is covered by E. A certificate is a finite
table of the run of a fixed oracle machine. Use an ordinal for its
length, a finite tape region large enough for the run, and the list
of configurations with positions, symbols and states. Put these tables,
their domains and auxiliary arithmetic tables inside the certificate.
Check the initial tape, the transition at each time, and the final bit
by bounded quantification over the tables. At an oracle query check
the answer by B applied to the token on the query tape.

To check a token's numerical code within a certificate, include a finite
transitive set containing the token and a labeling of that set with
natural numbers. Verify at each node that its label is the sum of
2 raised to the labels of its distinct members. Finite addition,
multiplication and powers are checked by successor recursion tables,
with all witnesses included in the certificate. The same check works
for each oracle query code. The machine may be required to use a unary
input and query convention, without changing computability. These
checks are bounded tests. Induction on the finite sets and times shows
soundness, and an actual finite run supplies all the required data.

Consequently the record domain is a Turing ideal and ≼ contains Turing
reducibility on that domain. Conversely, any preorder containing that
reducibility and making the ordinary tagged join a least upper bound
satisfies E on a Turing ideal. This gives a **minimum** access relation
for a fixed domain satisfying E. It leaves open which extra acts of
access are allowed. [Note 31](Orders.md) measures the freedom exactly.

## 7. Verification boundary

[Contexts.lean](Contexts.lean) checks the directed limit argument,
induction transfer to a correct snapshot and the finite certificate
calculus at an abstract level. The finite set theory, encodings,
interpretations and computability comparison are paper proofs.
