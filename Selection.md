# How much does choosing a split cost?

Research note 13 · [Bounds](Bounds.md) · [Index](INDEX.md)

**Finding.** A numerical bound, actual choices, and a decision about
which observations survive give three strictly different requirements on
the computing oracle for a single universal tree. With choice expressed by whole diagrams, all three give the same
comprehension principle when required for every tree. The first two also
have the same reals computable from every solution. These are three
different comparisons.

## 1. Specify the output, including its behavior on failure

Fix A and work in standard computability theory. All computing oracles
under comparison have access to A. The tree U_A is the tagged universal
binary tree of [note 10](Worlds.md). Live means that some full infinite
binary splitting diagram exists from the specified prefix. A move is a
pair of incompatible proper extensions. Call a move good if both endpoints
are live. We compare the following tasks on U_A.

* **Bound.** Output a strictly increasing function b with b(n) > n. From
  every live prefix there must exist a whole diagram obeying b at every
  split, with b applied to the current string length.
* **Choice.** For every prefix output a pair of finite strings. At a live
  prefix the pair must be a good move. At a dead prefix any output is
  allowed. Output must be total even there.
* **Decision.** Return the correct live bit for each prefix.

In the standard setting choice is equivalent to providing a full diagram
for each live prefix with arbitrary total tables on the dead inputs.
Iterate a good selector for a requested finite address. Conversely read
the first move of each diagram. Choice gives a bound by maximizing the
returned lengths at each input length, then increasing as needed. Decision
gives choice by searching for the first good move at live inputs, with
a default pair at dead inputs. Decision is equivalent to computing H(A),
the hyperjump, by the tagged reduction in note 10.

An oracle reporting the domain of its successful choices has already
solved decision. The permission to return unchecked outputs at dead nodes
is essential to the distinction.

## 2. Translating the two weaker tasks

Fix a uniform effective list (Pₑ) of analytic subsets of the naturals
relative to A, with the usual effective parameter substitution. We can
write k ∈ Pₑ as existence of a path through an A-computable tree on
finite sequences of naturals. In this section the reductions are uniform.

**Bound ↔ a finite search range.** The latter task outputs a total f
such that, when Pₑ is nonempty, min Pₑ ≤ f(e). There is no condition
on f(e) for an empty set.

For each e, form a binary component whose branches are the all-zero
stream and the streams beginning with 0ᵏ1 followed by a branch through
the binary component for k ∈ Pₑ from note 10. The latter component has
a live root exactly for k ∈ Pₑ. The root of the combined component is
live iff Pₑ is nonempty: if all the tags are dead then a splitting
witness cannot have both endpoints on the single all-zero spine.
Place this component at a computably known tag of U_A of length d.
Any good move at the tag has an endpoint containing a first suffix 1,
and the number of preceding suffix zeros belongs to Pₑ. A bound for the
move therefore supplies f(e) = b(d) as a safe search range. The
finite-time presentation of U_A can add transient dead nodes, which
cannot be endpoints of a good move.

Conversely, for each prefix σ ask for a range covering at least one
member of the analytic set of lengths L for which some good move has
both endpoints of length at most L. This is analytic because the two
endpoint witnesses may be coded together. At each length maximize the
finitely many returned upper bounds and enforce strict increase. The
result bounds good moves everywhere on the live part. The live part
itself witnesses the whole-diagram requirement.

**Choice ↔ a selected member.** Now require a total function c with
c(e) ∈ Pₑ whenever Pₑ is nonempty. Run the same combined component
reduction and read the first suffix 1 from one returned endpoint. If
the output does not parse, use 0. In the other direction ask for a
member of the analytic set of codes for good moves at σ. Decode with
a total convention.

Member selection is in turn equivalent to total uniform path choice:
for each tree on the naturals return a sequence, required to be a path
only when a path exists. To get a path, repeatedly request a member of
the analytic set of next symbols having a path above the resulting
prefix. Even on an empty tree each requested coordinate terminates.
Conversely put the tree for k ∈ Pₑ above the k-th child of a single
root. The first symbol of a selected path gives c(e).

## 3. Strict separations

For this section take A computable. Calvert, Franklin and Turetsky
call the path-choice property of §2 *loquaciously high for paths*.
Their [Failure Modes for Structural Highness Notions, §3](https://arxiv.org/pdf/2503.13727#page=7)
supplies the following prior results by proposition and theorem number.

| Our task | Existing degree characterization | Reason for strictness |
| --- | --- | --- |
| Bound | Loquaciously high for descending sequences, Proposition 3.7 | Proposition 3.11 gives such a degree not even high for paths |
| Choice | Loquaciously high for paths, equivalently for isomorphism by Proposition 3.2 | Theorem 3.9 gives such a degree d with d′ equivalent to the hyperjump |
| Decision | Computes the hyperjump | This would contradict strictness of the jump for the preceding example |

Consequently a world may compute a perfectly valid bound but have
insufficient power to select splits, even allowing arbitrary responses
to impossible queries. Another world selects every required split and
still cannot tell which queries were possible. These separations rely
on the cited degree constructions. The translations in §2 connect those
results to the observation language. No new forcing argument is claimed.

## 4. How to refine any particular bound

Fix b and put B = A ⊕ graph(b). For each σ the finite menu consists of
all legal moves of length allowed by b. For a move a write GoodDepth(a,n)
if both endpoints admit bounded diagrams of height n. This is decidable
relative to B and downward closed in n. On the empty menu use a single
default output. Otherwise accept just the moves a such that

    for each menu entry c and every n,
        GoodDepth(c,n) implies GoodDepth(a,n).

Such a maximum exists because the depth sets are initial segments of
the naturals and the menu is finite. A violation is witnessed by a
competitor and a finite height. A live input has an entry passing at all
depths, so any maximum there is good by the recovery proof in note 10.
No behavior at dead inputs needs to be detected.

Choose one maximum simultaneously for each prefix. The space of such
tables is a nonempty effectively closed binary class relative to B.
For example reserve a finite binary block of computable length for
each menu index, forbid out-of-range indices, and enumerate violations.
Every member computes a selector together with B. There is consequently
a refinement that is low over B, and for **each** X not computable from B
there is a refinement still not computing X. These are separate applications
of the relativized [low and cone-avoidance basis theorems, §3](https://www.math.uchicago.edu/~drh/Papers/Papers/rm.pdf#page=31).
No simultaneous avoidance of all such X is inferred.

## 5. Identical common information, different solutions

A real X is computable from every choice extension iff X is hyperarithmetic
in A. The forward proof is easiest by contrapositive. If X is not
hyperarithmetic in A, [note 12](Bounds.md) gives a bound extension B
that does not compute X. Section 4 gives a selector whose join with B
still avoids X. The converse follows because every selector supplies a
bound. As a result choice extensions have no least Turing degree, by the
same hyperjump argument as for bounds. Decision extensions do have a
least degree, that of H(A). Statements about the reals common to all
solutions cannot by themselves distinguish the first two tasks.

## 6. The axiom comparison

Over RCA₀, consider the rule that for each T one total table of full
diagrams is supplied, with a correct diagram required from each live
prefix. A full diagram lists nodes at *all* finite binary addresses and
obeys the move relation at every address. Each entry is a finite string,
even when the purported diagram is defective. Correctness at an input
is thus a universal number condition in the table and T.

This whole-diagram rule implies ACA₀ directly via the delayed-split
halting components in note 10: inspect the lengths of the first two
children. At a live tag a correct diagram yields a bound on halting
time. At a dead tag the machine never halts, so simulating for the
returned finite time is harmless. With ACA₀, form the set of inputs
whose diagrams are correct. A correct diagram implies liveness by
taking its range, and liveness implies correctness by the rule. Thus
one has the live set and hence Π¹₁ comprehension. Conversely Π¹₁
comprehension obtains the live set and the least good moves, and yields
all diagrams by arithmetic recursion. WE and the whole-diagram rule
therefore have equal strength over this base.

For precision this weak-base argument uses **whole diagrams**. The
unrestricted external computation comparison in §1 uses single moves.
A step-by-step induction appealing to existence of witnesses at each
step would require justification over the weak base.

## 7. Verification

Run [`lean Selectors.lean`](Selectors.lean) with Lean 4.36.0. It checks extraction of a
member or bound from incompatible tagged suffixes, preservation of
viability under repeated choice, and the finite maximum construction.
The analytic normal form, degree translations, weak-base arguments and
basis theorems are not mechanized. The next question is whether the
*local* move rule or the local numerical condition already has the full
strength of WE over RCA₀ without assuming whole diagrams in advance.
