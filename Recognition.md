# Can a world recognize everything it can answer?

Research note 33 · [Finite questions](Tokens.md) · [Index](INDEX.md)

Suppose a candidate record X is presented to a world B. An outside
observer asks whether B could supply X in its entirety. Can an observer
using only B and the presented X eventually settle this question for
every candidate?

**No.** Even the yes class alone cannot be described by a finite
Boolean combination of effective Σ⁰₂ tests with B as oracle. This
remains true with any fixed finite list of auxiliary records accessible
to B. Yet the minimum access relation of [draft 0.4](Tokens.md) is Σ⁰₃. This
gives a sharp bound on the number of alternating blocks of number
quantifiers for the minimum relation. Section 5 gives a model in which
an unrelativized Π⁰₃ description fails too.

## 1. The assumptions

Use standard hereditarily finite tokens, computably indexed as in
[note 30](Tokens.md). Regard the records M as binary streams. For
B in M write

    I(B) = {X in M : X ≼ B}.

Here ≼ is the primitive relation of access, with the resource on the
right. We need just three properties.

* M is a Turing ideal. It contains the computable streams, is closed
  downwards under Turing computation, and admits finite joins.
* I(B) contains every stream computable in B and is itself a Turing
  ideal. Indeed transitivity, inclusion of Turing reducibility and
  the least upper bound property of tagged joins give these facts.
* I(B) is proper in M.

The first two follow from finite evidence in the standard model.
The gap axiom gives the third for every B. Having no greatest world
already suffices for this last conclusion. We use neither the observation
scheme nor a bound on the size of a world.

Every finite cylinder contains an accessible stream, by padding with
zeros. It also contains an inaccessible stream, by modifying finitely
many bits of any record outside I(B). The modification is Turing
equivalent to the original. Thus the binary decision has no point of
continuity in M, and no finite observation can certify either outcome
on its own. This applies to a fixed B and also to the relation on M × M.

## 2. Effective tests

An effectively open set relative to B is a union of cylinders enumerated
using B. Its complement is effectively closed relative to B. A Σ⁰₂(B)
test is a uniformly B-effective countable union of such closed sets.
A Π⁰₂(B) test is a uniformly B-effective countable intersection of open
sets. These are the usual number-quantifier descriptions with X as the
input and B as the fixed parameter. For instance a finite failure of
the universal part of a Σ⁰₂ test can be found by simulating bounded
checks on finite input bits.

The tests describe sets of all binary streams. They need give the
right decisions only for candidates in M. Merely requiring that they
agree on M does not license the use of any additional oracle.

We use the following elementary effective Baire argument. Given a
uniform list of open sets enumerable in D, each dense on a cylinder
[p], extend p into the first set, then into the second, and so on.
At each step find a compatible enumerated prefix by search and lengthen
the new prefix by at least one bit. This produces a D-computable member
of their intersection in [p]. We never need a procedure to decide
density. For background see [Brattka, Hendtlass and Kreuzer,
Fact 1.4](https://arxiv.org/pdf/1510.01913#page=3). The proof takes
place in ordinary Cantor space, so no completeness of M is assumed.

## 3. Two obstructions on every cylinder

Let G be a Π⁰₂(B) set dense on [p]. Then

    G ∩ [p] ∩ M contains a point of I(B)
    and also a point outside I(B).

The first point is supplied by the effective Baire argument with D = B.
For the second, fix X in M outside I(B). Let V be the stream obtained
by prefixing X with as many zeros as the length of p. The map

    τ(Y) = Y xor V

flips exactly the bits where V has a 1. It is an involution preserving
[p]. Each open test defining G and its preimage under τ is dense on
[p]. These tests together are uniformly enumerable in the join of B
and X. Apply the preceding construction to obtain Y computable in
that join with Y and τ(Y) both in G ∩ [p]. Both belong to M. If both
were accessible, then their join would be accessible. Taking their
bitwise exclusive or would recover V, and deleting the zero prefix
would recover X. This contradicts the choice of X.

**Π⁰₂ obstruction.** A Π⁰₂(B) presentation of I(B) on M is dense on
the whole space because it includes the computable streams. The second
point contradicts the presentation.

**Σ⁰₂ obstruction.** A Σ⁰₂(B) presentation of I(B) has a Π⁰₂(B)
complement dense on the whole space by the finite modification argument.
The first point contradicts this presentation.

The two uses of effectivity differ. For a negative label one needs an
accessible point. For a positive label one needs two points whose joint
information suffices to recover a previously missing record.

## 4. Finite combinations and the threshold

For a finite list of Σ⁰₂(B) tests, successively refine the current
cylinder starting from the empty prefix. For each test, if some one
of its closed components contains a subcylinder, choose that subcylinder.
Otherwise every closed component is nowhere dense on the current
cylinder. This second condition continues to hold under refinement.

On the final cylinder avoid the closed components of every test of
the second kind. Their open complements give a B-effective dense Gδ
there. The final prefix and the division into two kinds are finite
constants. The proof needs no uniform algorithm producing those
constants from the tests. Every listed test has a fixed answer on
that Gδ, hence so does any Boolean combination. Section 3 forces both
answers there, a contradiction.

In fact any finite list of additional records accessible to B can be
supplied to all tests. Run the same proof with the joined oracle D
consisting of B and the auxiliary records. The single search produces
a record computable in D, hence accessible to B. The paired search
produces records computable in D joined with X, hence in M. This also
applies to arbitrary candidates within just one specified cylinder.

For the upper bound take ≼ to be Turing reducibility on the fixed
perfect-tree ideal of [note 23](PerfectIdeal.md). It satisfies draft
0.4, and

    X ≤ₜ B  iff  ∃ e ∀ i ∃ s
      program e in B on input i has returned X(i) by step s.

This is a Σ⁰₃ definition. We have not shown Σ⁰₃-completeness under
reductions, or ruled out Π⁰₃ descriptions in general. The lower bound
also applies to any proposed uniform definition of the relation using
finitely many additional fixed record parameters. Specialize B to their
ordinary Turing join so the parameters are computable in B.

## 5. Separating the two third-level descriptions in one model

Here is a standard-token model in which no proper cone can be defined
by a Π⁰₃ test without noncomputable parameters. We give a short
perfect-tree construction. It is a variation on [note 23](PerfectIdeal.md)
with extra markers. The background perfect-tree results are those of
[Hirschfeldt, Jockusch and Schupp, §§3, 7](https://www.math.uchicago.edu/~drh/Papers/Papers/metric.pdf#page=55).
For genericity via extension functions see [*Partial functions and
domination*, §3](https://homepages.ecs.vuw.ac.nz/~dan/papers/pdominant.pdf#page=5).
No priority claim is intended.

Write K for 0′. A stream is weakly 2-generic when it meets every
dense open set given by a K-computable enumeration of cylinders.
Use the product version for finite tuples. Such a tuple avoids every
Π⁰₂ class with no computable member. Indeed if the class is given
by open tests Uᵢ, then inside every cylinder some smaller cylinder
misses some Uᵢ. Otherwise all tests would be dense there and §2
would give a computable member. K can enumerate these smaller
cylinders, because intersection with a given Uᵢ is semidecidable.

**Tree with decodable choices.** Build a splitting map F in stages.
Begin with one empty stem. At level s use the finite list of all
ordered tuples of distinct labels of length s, of arities 1 through s,
paired with all indices e ≤ s for K-enumerated open tests in the
corresponding product. For each task the stems start at a common
length. Ask whether the cylinder on the selected stems, each
tentatively extended by a 1, intersects the given test.

* If yes, append a 1 to **every** stem. Find the first compatible
  finite extension meeting the test by a fixed K-search. Extend the
  selected stems accordingly and pad all stems to equal length.
* If no, append a 0 to every stem.

The construction can decide the question using K′. After all tasks
split each stem by appending its two alternative bits. For input Z
let F(Z) be its output along the resulting tree. Every distinct tuple
of outputs meets every dense test, since its labels eventually separate
and the answer to every dense test is yes. Joins are interleavings in
the specified tuple order, so these joins too are weakly 2-generic.

One can reconstruct Z from F(Z) and K. At each task read the next
marker from the path itself. A yes marker allows the deterministic
K-search to be replayed on the entire finite level. A no marker needs
no search. This determines the next marker position, and after the
last task the split bit gives the next input bit. Thus no decision
oracle for the construction's negative cases is needed in decoding.

Take M to be the ideal generated by the outputs over all binary inputs.
The reconstruction gives Z ≤ₜ F(Z)′, hence J(M) consists of all reals.
The observation scheme follows by limit approximation, including with
access as a predicate. Use ≤ₜ as access. As in [note 23, §2](PerfectIdeal.md),
no member of a distinct finite tuple is computable from the rest.
For a purported reduction use the dense K-enumerable open test consisting
of disagreement cylinders and cylinders having no extension witnessing
disagreement. In the latter case total correctness on the actual tuple
would allow a finite run at an unfixed bit and the opposite bit in
the target coordinate, a contradiction. Take countably many distinct
outputs and apply jump coverage to their joined array to obtain a
lower approximation witnessing the gap. This construction does not
assume that the approximation is computable without an oracle.

**The bound.** Every parameter-free Σ⁰₃ class meeting this M contains a
computable member. To see this, take a member computed from a distinct
tuple of outputs, and fix a witnessing first existential number in its
Σ⁰₃ definition. Ignore the trivial case of an empty tuple. The class
of tuples on which that same program is total binary and its result
passes the remaining Π⁰₂ test is itself Π⁰₂. For each requested check
one searches for a witness and sufficiently many convergent bit
computations. The separate totality tests are Π⁰₂ as well. The
original tuple belongs to this class. By weak 2-genericity it must
therefore have a computable member, giving a computable answer.

The complement of any proper cone meets M and contains no computable
stream. It cannot be the restriction of such a Σ⁰₃ class. Taking B
computable shows that the minimum access relation in this example is
Σ⁰₃ but has no Π⁰₃ definition without noncomputable auxiliary parameters.
This argument takes place in a specially constructed model. The
absolute genericity statement does not give a relative version over
an arbitrary world.

**A second separation.** In this example every Δ⁰₂ real in M is
computable. Given a computable approximation to such a real, its
singleton is Π⁰₂ by the test that the proposed bit at each position
occurs arbitrarily late there. The preceding result applies. This
computability fact is also the minimal-pair theorem of [Downey and
Nandakumar, Proposition 3](https://homepages.ecs.vuw.ac.nz/~downey/publications/w2new_sept.pdf#page=4)
for weakly 2-generic joins and 0′. In particular there can be no
computable gap matrix. Each individual
limit column of such a matrix would be a computable record, so one
computable world would bound them all. In contrast, [note 23](PerfectIdeal.md)
has a computable gap matrix. Thus the existence of a gap and the
existence of a gap with a computable presentation are distinct even
for the minimum access relation with the full upper domain.

## 6. Which observer can learn the decision?

Suppose a procedure, total on the candidate pairs in question, gives
a bit at each time from B and X and eventually settles to the correct
decision on every X in M. On this domain an affirmative decision is
equivalent to the existence of a time after which no negative bit is
ever output. A negative output at a later time has finite evidence, so
this is a Σ⁰₂(B) test, even if computation is partial on streams outside
M. This is impossible. The same proof applies to directed contexts
by using a computable increasing cofinal sequence of finite contexts.

This conclusion is compatible with observation axiom O. Fix any
particular list of candidates given by a record and a world B. The
scheme can supply a further record whose successive answers to the
indexed questions converge correctly. The scheme does not require
that record to be accessible to B. Nor does it give one algorithm
evaluating all possible record parameters as they vary.

## 7. Even a particular list can require a stronger world

Use the model of [note 23](PerfectIdeal.md) with the minimum access
relation ≤ₜ. For **each** B in this model there is one list L in M
such that no observation matrix accessible to B ⊕ L can correctly
approximate the answers to

    Is L[e] accessible to B?

for every e. The matrix may depend on that specific list. This
separates axiom O from even a nonuniform requirement that observers
use only the joint resources of the question's parameters.

First find an escaping column U with (B ⊕ U)′ ≤ₜ B′. Choose a minimal
tuple G from the tree of note 23 computing B. By its §3 the join of G
is computable in B ⊕ K. Choose a distinguished column U of its §2
absent from that tuple. Then U ≤ₜ K and U ≰ₜ B. The join H of the
tuple together with U is 1-generic. For each oracle program, the
convergence test on its own index is c.e. open. With H and K, search
for a prefix of H witnessing convergence or having no extension
witnessing it. K decides the latter possibility and genericity ensures
termination. Therefore

    (B ⊕ U)′ ≤ₜ H′ ≤ₜ H ⊕ K ≤ₜ B′.

Here K = 0′. No uniform extraction of G from B is assumed.

Let Wₑᴮ be the eth B-computably enumerable set. Fix an enumeration
convention with at most one previously unseen element entering per
stage. In row e of L output one more bit of U at each such event,
in order, and output 0 on all other stages. The whole L is computable
in B ⊕ U. When Wₑᴮ is finite, this row has finite support and so is
computable. When Wₑᴮ is infinite, B and the row together recover U by
searching for the event stages. Thus the set of affirmative answers is

    FINᴮ = {e : Wₑᴮ is finite}.

For completeness B″ reduces to FINᴮ. The assertion i ∈ B″ has the
form ∃u ∀v R(i,u,v,B) for a B-decidable test. Guess a finite halting
transcript for program i with oracle B′ and witnesses for all positive
oracle replies. Check all negative replies through step v. At stage t
select the least u ≤ t passing through v ≤ t, or t+1 if there is none.
This estimate eventually stabilizes exactly when a true witness exists.
Enumerate a fresh integer at each change. This gives a B-enumeration
whose index is computable from i and whose set is finite exactly in
the positive case. Hence FINᴮ is not computable in B′ by jump strictness.

If A were the proposed matrix, A′ could decide the affirmative answers
by recognizing stabilization along a computable cofinal sequence of
contexts, as in [note 24, §3](TwoLevels.md). Yet

    A′ ≤ₜ (B ⊕ L)′ ≤ₜ (B ⊕ U)′ ≤ₜ B′.

This contradicts the preceding reduction. O still supplies a matrix
in M, necessarily outside the cone of B ⊕ L in this model.

## 8. Verification boundary

[Recognition.lean](Recognition.lean) verifies the finite-modification
argument, the two-point recovery argument and the finite refinement
step under abstract hypotheses. The effective Baire construction,
translation between presentations and number-quantifier tests, the
perfect tree, the complexity comparison and the list example are
paper arguments.
