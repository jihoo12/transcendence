# Prescribing the answer streams that leave arithmetic undecided

Research note 02 · 2026-12-12 · [Background and notation](Incompleteness.md)

Let T be a consistent c.e. extension of Robinson Q in classical arithmetic.
Fix an oracle A. An A-computable sequence of sentences q is **independent**
when every finite binary answer string s gives a consistent cell
Bₛ = T + the corresponding signed initial segment of q. By compactness
every infinite answer stream x occurs. Write F(x) for the set of complete
consistent extensions of T giving those answers, and put

    E(q) = { x | F(x) contains at least two worlds }.

**Answer to the previous question for uniformly presented dense sets.**
If A has PA degree and d₀,d₁,… is any uniformly A-computable dense list
of binary streams, there is an A-computable independent q such that

    |F(x)| = continuum    if x occurs in the list,
             one          otherwise.

Repetitions are allowed. The list can be the streams eventually equal to
zero. Then 101000… leaves continuum many possibilities, while 101010…
decides all arithmetic, even though no finite prefix guarantees uniqueness.
The definite answers can be nonstandard. No conclusion about standard truth
is intended. This construction and its extensions are derived here without
a claim of historical priority.

## 1. What sets can occur?

An effective Fσ relative to A means a union of uniformly A-effectively
closed sets, each specified by enumerating forbidden finite prefixes.

| Oracle | Restriction on E(q) | Realization proved here |
| --- | --- | --- |
| A does not have PA degree | Entire space | Every fiber has continuum size |
| A has PA degree and does not compute the halting problem | Dense effective Fσ relative to A | Every such set containing a uniformly A-computable dense list |
| A computes the halting problem | Effective Fσ relative to A | Every such set |

All realizations give continuum many worlds on the designated set and one
elsewhere. Bounds refer to what A can compute. The sequence need not have
the exact degree of A. In the middle row the two columns may leave a gap.

**Upper bound.** Enumerate the sentences as φ₀,φ₁,… . A stream belongs
to E(q) iff for some i, every prefix cell is consistent with both signs
of φᵢ. The forward implication uses a sentence on which two worlds differ.
The converse uses compactness separately for each sign. For fixed i,
a proof of inconsistency for either sign excludes a whole cylinder, and
these exclusions are uniformly c.e. in A. This gives the effective Fσ bound.

**Density.** If a cylinder misses E(q), then the theorem set of its cell
is computable from A. For any φ, search all finite refinements in parallel
for a level at which every cell proves one sign. Compactness guarantees
such a level, and independence makes the signs reliable. The parent proves
φ precisely when every sign is positive. As shown in [note 01, §5](Incompleteness.md),
this c.e. theorem set computes the halting problem. Thus an oracle unable
to do that must leave ambiguity in every cylinder.

**Below PA degrees.** Any A-computable independent list fails to be maximal
by the separator argument of note 01, §5. Append one independent sentence
and repeat. At each finite stage the enlarged list is still A-computable
by hardcoding the finitely many extra sentences. This is an existence
argument with no uniform algorithm for choosing them. Every assignment
to the resulting extra sequence is compatible with every original stream
by compactness. Hence every fiber has continuum size. A computable initial
independent sequence exists by note 01, §3.

## 2. Scheduling one distinguished child

Suppose E is effective Fσ relative to A and contains a uniformly A-computable
dense list d. We want finitely many marked edges exactly on streams in E,
with at most one marked child at each node. Both requirements matter because
a PA oracle can guarantee an arbitrarily informative step on one side.

Write E = ⋃ Cⱼ. At a node s of length n define r(s) to be the least
j ≤ n whose Cⱼ has not yet excluded s by stage n, or n+1 if none exists.
An exclusion is a forbidden prefix of s. Use cumulative stage simulations.
Along any stream the rank never decreases. It is bounded precisely on E.
Membership in Cⱼ bounds it by j, while outside E every finite batch of
candidates is eventually excluded.

Let k(s) be the first index with dₖ extending s. Density makes this an
effective terminating search. The child departing from dₖ is offered a
mark. On a stream outside the list there are infinitely many offers:
otherwise the least matching index would eventually stay fixed, forcing
the stream to equal that listed point.

Let c(s) count earlier marks on the path to s. Mark the offered edge
only if c(s) < r(s). Thus a bound on rank bounds the mark count. Outside
E, rank is unbounded and there are infinitely many offers, so any proposed
last count is eventually exceeded. This is the entire scheduling argument.

For E equal to the list itself one can simply mark every departure.
The least matching index increases strictly on departures and stays fixed
otherwise. On dⱼ it never exceeds j. In the eventually-zero example,
one can more simply mark exactly the edges labeled 1.

## 3. Realizing the schedule in arithmetic

Assume A has PA degree. Use two tools from note 01.

* Given a consistent c.e. cell and a finite list of sentences, A can choose
  a jointly consistent assignment. Make one choice at a time using binary
  DNC on the program that reports the first contradictory sign. All previously
  chosen parameters are finite constants in that ordinary program.
* A finite list of consistent c.e. extensions of Q admits a computably
  constructed simultaneous independent sentence by the proof race in §2
  of note 01. The extensions may be mutually incompatible.

At each node s keep a finite list H of hidden sentences. Maintain that
every signed assignment to H is consistent with Bₛ. Start with H empty.
Choose R splitting all those signed cells. Choose U splitting all the
same cells extended by either sign of R.

**No marked child.** Split by R and append U to H on both sides. Both
children preserve all old patterns with either value of the new bit.

**One marked child.** Over Bₛ + R choose consistent signs for φ₀,…,φₙ
where n is the node depth. Let L be their conjunction. Assign the test
R ∧ L to the marked child, reversing the local bit labels when necessary.
This child is consistent, decides all these sentences and starts with an
empty H. The other child contains every world satisfying ¬R in Bₛ.
Therefore every old hidden pattern survives there with both signs of U.
Append U to H on that child.

At level n combine all local bit-one tests by a finite disjunction of each
test conjoined with its parent answer pattern. This gives a single sentence
qₙ, computable from A. There is no infinite conjunction in this construction.

Along infinitely many marks, each φᵢ is eventually decided, giving uniqueness.
After a last mark, or from the root if there are none, hidden sentences
accumulate forever. For any assignment to them, every finite part together
with any finite prefix of x is witnessed at a sufficiently late node.
Compactness and completion give a world for that assignment. Distinct
assignments give distinct worlds. Countability of the language gives
the matching upper bound.

When E is proper, even one singleton fiber ensures maximal independence:
any proposed extra sentence is decided on some prefix of that stream by
compactness. Hence the dense-list construction answers the question within
maximal independent families as well.

## 4. Exact classification with the halting problem

If A computes the halting problem, keep the same rank but drop the dense
list. At s with c(s) < r(s), mark **both** children. Use the next sentence
φ indexed by c(s). If both signs are consistent with Bₛ, split by φ.
Otherwise the parent already decides it, so split by any fresh independent
sentence. This test uses the halting problem only on finite descriptions of
ordinary c.e. theories. Empty the hidden list on both children. At other
nodes use the unmarked construction of §3.

Bounded rank again gives finitely many marks. Unbounded rank forces infinitely
many, since every eligible step is taken. Each mark decides the next sentence
on both branches. This proves sufficiency for every effective Fσ, including
the empty set, a single prescribed computable stream, and the entire space.

## 5. What remains unresolved here

For a countable dense effective Fσ, each cylinder contains an A-computable
member: intersect a nonempty closed component with that cylinder. A nonempty
countable closed subset of Cantor space has an isolated point, since without
one a binary splitting construction would produce continuum many points.
Hardcode an isolating prefix and search for the empty child by finite
covers of enumerated exclusions at each subsequent step. This computes the
isolated point relative to A. The proof does not uniformly find the component
and isolating prefix across cylinders. Can the uniform dense-list hypothesis
in §2 be removed for PA degrees not computing the halting problem?

## 6. Verification and references

Run [`lean Schedule.lean`](Schedule.lean) and [`lean Escape.lean`](Escape.lean) with Lean 4.36.0.
Schedule.lean proves the counter lemma, least-match argument, their
composition, the local preservation implication and uniqueness given
arbitrarily late decisions. The syntax construction, recursion-theoretic
bounds, compactness and continuum cardinality arguments are paper proofs.
No formalization of the full classification is claimed.

* [Brodhead and Cenzer, Effectively Closed Sets and Enumerations](https://people.clas.ufl.edu/cenzer/files/ab78.pdf)
  for the computable-tree presentation of effectively closed sets.
* [Survey, §3, theorem 3.18](https://www.math.uchicago.edu/~drh/Papers/Papers/rm.pdf#page=33)
  for PA degrees and completeness of c.e. PA degrees.
* [Note 01](Incompleteness.md) gives the simultaneous splitting argument, separator
  reduction and additional references.
