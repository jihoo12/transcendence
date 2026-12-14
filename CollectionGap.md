# Collections without a common world

Research increment · Base `df9af954` · [Draft 0.4](Tokens.md) · [Lean](CollectionGap.lean)

## Question

Can a family of sets exist as an object without giving a single world
exact access to all its members? [MarkedSets](MarkedSets.md) already
separates collection from marked access in a countable graph universe.
Here the experiment uses a sort of collections of limiting names rather
than trying to add unrestricted actual-record comprehension.

## Abstract obstruction, and why the encoding matters

Fix the gap rows X(j), a faithful encoding e of records into limiting
values, and the collection consisting exactly of e(X(j)). Suppose a
world B can supply an exact representative R below B for each member
of that collection, with e(R) equal to that member. Choose a gap row
outside B. Faithfulness forces its supplied representative to be that
very row, a contradiction. The theorem `faithful_gap` quantifies over
every candidate B and returns a specific collection member with no
representative accessible from B.

Faithfulness really is a premise: `collapse_control` models access as
ordinary ≤ on natural numbers, with row j equal to j. No number bounds
all rows. But an encoding that sends every record to the same unit
value lets every world cover the image by using representative zero.
This is a counterexample to dropping the premise from the abstract
theorem, not a countermodel of the full axioms. For the intended
application, encode full HF answers using the standard Ackermann
enumeration. Merely restricting a record to ordinal questions need not
be faithful.

## Conditional model extension

Suppose a standard-token model has **external coverage**: every external
subset of HF has a directed, finite-at-a-time approximation by an old
record. This is stronger than old-language O alone. Identify the existing
quotient L of valid limiting names with the subsets of ω they represent.
Coverage gives every subset of ω a representative. Externally add the
sort C = P(L), with membership in C invariant under equality of limiting
names. Preserve the old token and record structure and keep the language
of bounded evidence E unchanged.

Separation for the collection sort holds in this full external expansion.
Expanded-language O also holds: for any fixed formula and its parameters,
take its external truth set on HF and apply coverage. The Lean theorem
`observation_from_coverage` checks this last step with finite lists as the
abstract finite questions and with a supplied decidable truth predicate.
The reduction from token contexts to the finite-list statement is not part
of that Lean theorem. The old gap G is unchanged and its encoded rows form
a collection in C without a common accessible representative-world.

[PerfectIdeal](PerfectIdeal.md) and [Tokens §5](Tokens.md#5-strength)
provide the prose route to coverage in the full standard upper model,
using jump coverage and context codes. This note does not mechanize that
construction, build a full metatheory for third-order syntax, or establish
conservativity over all models, ZFC, or an exact strength calibration.

## Next test

Start with **comprehension for a restricted collection formula**: allow
old-language quantifiers over tokens and records and membership in already
given collections, but no quantified collection variables in the defining
formula. State its parameters and interaction with O explicitly; do not
expand E or assume every collection has a bound. Look for an interpretation
in a specified Henkin model rather than borrowing the full external
power set as an internal operation. The existing full standard model result
is a positive control, not the answer to that interpretation problem.

Run `lean -DwarningAsError=true CollectionGap.lean` or the repository's
`./check.sh` with the pinned Lean version.
