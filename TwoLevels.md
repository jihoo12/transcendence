# Observation with two levels of access

Research note 24 · Axiomatic draft 0.3 · [Index](INDEX.md)

**Question.** Can a theory let us solve every individual problem,
recognize the whole family at a limit, and prove that no available
observer can solve all the problems, even one at a time with a different
program for each?

**Answer.** Yes, provided we specify where the aggregate is available.
We give a single-domain theory of observations and an equivalent
two-level presentation. Each is mutually interpretable with full
second-order arithmetic Z₂. The two-level theory is conservative over
Z₂ for sentences about the upper level alone. A stronger choice version
has the analogous comparison with Z₂ plus countable choice. These are
paper results using the classical computability constructions identified
below. This is a proposal for axioms with a known strength calibration.

## 1. How to read an observation

Use classical arithmetic with two sorts, numbers and sets of numbers.
A real is a binary stream X, read as the set of positions i where
X(i) = 1. Pairing numbers lets one real code a matrix, a family of
matrices or a sequence of reals. Write W[j] for the jth column.

A world B is an oracle. It can answer a question X if some program using
B as an additional source of bits computes all of X. Write X ≤ₜ B.
A world C extends B when B ≤ₜ C. Joining two worlds by interleaving
their bits is denoted B ⊕ C. The jump B′ records which programs using
B halt on their own indices. It strictly exceeds B in this ordering.

An observation made at time t gives a binary estimate A(i,t) for an
answer at position i. We require no audible signal when the estimate
has become final. Use the abbreviation

    Lim(A,X)  iff  ∀ i ∃ s ∀ t ≥ s  A(i,t) = X(i).

For the combined family A(j,i,t), write Row(A,j,X) for this test on
the jth matrix. If a limit exists it is unique. A real A giving the
observations may be available even if the entire limit is missing.

As a simple example, at time t report which ordinary programs have
halted by t. Every answer stabilizes. A way of recognizing uniformly
when the answers have stabilized would decide the halting problem.
The gap axiom below goes further. Each *whole column* must be available,
and even allowing nonuniform programs cannot produce a common bound.

## 2. Single-domain axioms

All real variables in this presentation denote available reals. Begin
with RCA₀, elementary arithmetic with induction for existential number
formulas and comprehension for predicates admitting equivalent existential
and universal number definitions. Bounded matrices and real parameters
are allowed. Add two principles.

**Observation scheme.** For each formula φ(i), allowing arbitrary
number and real quantifiers and any fixed parameters, there is a real A
such that

    ∀ k ∃ s ∀ t ≥ s ∀ i < k  (A(i,t) = 1 ↔ φ(i)).

Here A is fresh for φ. At any given finite resolution there is a time
after which all the displayed answers are correct. This is a scheme
for ordinary formulas, with no internal truth predicate.

**Gap axiom.** There is one real A coding a family of observations with

    ∀ j ∃ X Row(A,j,X),
    ∀ B ∃ j ∀ X (Row(A,j,X) → X ≰ₜ B).

Both clauses refer to the same A. For each B a missing answer X gives a
strict extension B ⊕ X. No world exhausts the available information.
For each finite list of requests there is a single world answering
them all. To see this even for nonstandard lengths, use the induction
proved below to join one more answer at each step.

The gap rules out arithmetic comprehension in this domain. Otherwise
form the joined real W by setting W(j,i) to the eventual bit of A(j,i,t).
That real itself bounds every column. In particular the domain cannot
satisfy the whole-witness splitting axiom WE of draft 0.2, since WE
implies arithmetic comprehension. We locate WE precisely in §6.

**Why simultaneous finite resolution?** In ordinary natural numbers it
follows from separate convergence. Syntactically the scheme also implies
induction for every formula φ. Given φ(0) and the successor step, fix
m and choose one time correct through m. Induct up to m on the decidable
bits of that one snapshot. They start at 1 and carry 1 to the next
position below m. Thus φ(m). Conversely, with full induction, separate
convergence to φ(i) yields simultaneous convergence by taking successive
maxima. This avoids presupposing a collection principle about nonstandard
finite lists.

## 3. Two-level axioms

Use the same numbers. Real variables now range over an upper domain N.
A predicate M(X) marks those reals available in the lower domain.
An upper real need not be marked. Use the following axioms.

1. **Upper mathematics.** Full second-order arithmetic with comprehension
   for all formulas, including those using M. For each such φ(i) an upper
   real records its truth bits. As usual Z₂ here means a two-sorted
   first-order theory with a comprehension scheme.
2. **Available worlds.** The marked reals contain the computable reals
   and are closed under join and Turing reducibility.
3. **Coverage.** Each upper real X is the limit of a marked matrix A.
4. **Gap.** Some upper W has every column marked, yet for every marked B
   at least one W[j] is not computable from B.

The coverage axiom is equivalent to saying that N is the ideal J(M)
of reals computable from the jump of some marked real. Given A, A′
can recognize a final answer by testing for later changes and searching
for a stable time. Conversely, for a total computation in B′ simulate
it for t steps using the stage-t approximation to B′, with default zero.
The true run at each input uses finitely many bits eventually answered
correctly. The approximating matrix is computable in B and thus marked.
This is the relativized limit lemma. Upper arithmetic induction suffices
for these two algorithms.

The upper domain can collect W. Only the marked worlds are constrained
by the last clause of the gap. Treating an upper set as a marked oracle
without an axiom authorizing that move would trivialize the question.

## 4. Recovering either presentation from the other

**From two levels to one.** Restrict real quantifiers to M. Arithmetic
truth on marked parameters is unchanged. The Turing ideal and induction
give RCA₀ on the restricted domain. For any lower formula use upper
comprehension on its relativization and then coverage to approximate
the resulting set by a marked matrix. Upper induction gives the finite
prefix condition. For the gap use coverage on W and unpair the inputs.
Its actual columns are marked and solve the lower requests. Lower
computability between marked reals agrees with the upper test.

**From one level to two.** Use a lower matrix with pointwise eventually
constant rows as a name for an upper real. Validity and each named bit
are arithmetic predicates of the matrix. Identify names agreeing at
every bit. Mark a name exactly when there is an actual lower real with
those bits. An actual lower real has the constant-in-time name. Interpret
upper real quantifiers by quantifying over valid names and all other
operations on the represented bits. Induction on formulas gives an
extensional interpretation. In particular the marked predicate is
invariant under choice of name.

For any upper formula translate it to the lower language, using the
given names for parameters. The observation scheme supplies a matrix
for its truth bits. That very matrix is a valid name for the required
comprehension set. Full induction follows from §2. Downward closure of
the marked predicate follows from recursive comprehension on lower
parameters whenever the total bit program is available. Join closure
is immediate. A valid name is a marked matrix when taken as an object
in its own right, so coverage holds. Pair the j and i inputs of the
gap matrix to name W. Each column is marked by the first clause and
the second gives the required obstruction.

These interpretations recover their starting structures up to definable
isomorphism, allowing the usual quotient by equality of names. On
lower reals use constant names. On upper reals identify a valid name
with the unique set given by its eventual bits, which exists by
comprehension. Coverage makes this correspondence onto. Neither direction
uses external path correctness or standardness of the number domain.

## 5. Strength and an example

[Note 23](PerfectIdeal.md) gives a uniform arithmetic definition of M
inside any upper model of Z₂. For clarity, take a 0′-computable perfect
splitting map F such that every finite tuple of distinct outputs is
1-generic, meaning it meets or locally avoids each computably enumerable
open test. Mark all reals computable from a finite join of outputs.
A program using 0′ can invert F on its range, giving coverage. A
missing output cannot be computable from the others, giving the gap on
the fixed list of inputs 0ʲ1 followed by zeros. See [Hirschfeldt,
Jockusch and Schupp, §3](https://www.math.uchicago.edu/~drh/Papers/Papers/metric.pdf#page=18)
for the perfect-tree ideal construction. The direct finite construction
in note 23 also works in models with nonstandard numbers.

Since the marked predicate is definable, the expanded comprehension
scheme follows by substitution. Forgetting it recovers the original
upper model. Hence the two-level theory proves exactly the upper-language
sentences provable in Z₂, by completeness. Both presentations interpret
Z₂, and Z₂ interprets each. In particular their consistency strengths
agree. This does not assert that the one-domain theory proves the same
sentences as Z₂ under the identity translation. It refutes ACA₀ in the
available domain.

Optionally add upper countable choice for all formulas with the marked
predicate. If for every n there is X satisfying P(n,X), this gives an
upper array W with P(n,W[n]) for every n. The same substitution argument
makes this version conservative over Z₂ plus the corresponding unmarked
choice scheme. Its single-domain version adds the translation via names
in §4. This is an additional axiom. Full comprehension need not imply
the choice scheme, as discussed in [note 20](Closure.md).

## 6. Perfect kernels, splitting and sets

At the upper level a binary tree is a prefix-closed family of finite
observations. A live prefix belongs to a set of nodes in the tree in
which each node has two incompatible longer extensions in that set.
In ordinary Cantor space these are precisely the cylinders meeting the
largest closed subset without isolated points, the perfect kernel.
A witness builds repeated splitting, while the prefixes meeting a
perfect subset supply a witness. In arbitrary models use the quantifier
over coded witnesses. Upper comprehension forms the entire live set.
For each length take the maximum least successful splitting depth over
its live nodes, raising the bounds to be strictly increasing. This
proves WE at the upper level.

Coverage gives a marked sequence of guesses converging to the bits of
this bound and of the live set. Thus observations can eventually record
the full kernel information of any upper input. The time of the last
correction need not be known. For the universal input over A, even an
actual bound b need only give access to well-foundedness via the jump
of A ⊕ b, as [notes 10](Worlds.md) and [12](Bounds.md) explain.

Every upper model also satisfies the collection of disappearing marks
CM by [note 16](Theory.md). When it is a β-model, meaning that existence
of paths through its trees agrees with external mathematics, the
well-founded graph interpretation gives a transitive set universe with
Kripke–Platek set theory including infinity. Its sets are all internally
countable and it has no power set of ω. [Note 27](MarkedSets.md) treats
separation and collection in the language with marked reals. This is a
specific interpretation of sets. It gives no claim of equivalence to ZFC.

## 7. What has been established

The gap is an existence assertion. It supplies one family escaping all
available bounds. It does not say that every dissection of a whole loses
information. For example, any family already joined in a marked real
has that real as a bound. The example in §5 gives a parameter-free
computable observation matrix, but the general axiom does not require
the matrix to be computable.

[Resolution.lean](Resolution.lean) checks induction by a correct finite
snapshot, finite simultaneous stabilization and the uniqueness of the
limit coding. [Essential.lean](Essential.lean) verifies the abstract
support argument of note 23. The model constructions, interpretations,
elimination of the predicate and strength comparisons are paper proofs.
The two levels and the choice of convergence are proposals. They are
not consequences of the earlier topological observer axioms.
