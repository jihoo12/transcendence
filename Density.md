# How much does a dense sequence reveal?

Research note 17 · [Axiomatic draft](Theory.md) · [Index](INDEX.md)

A finite observation s determines a cylinder [s] of infinite binary
streams extending s. A sequence is always a single real coding columns.
All definitions may use real and number parameters. Density, membership
and the quantifiers of the formulas are evaluated inside the model.

Consider three demands on Π¹₁ predicates, also called coanalytic predicates.

| Demand | Premise | Required sequence | Strength over ACA₀ |
| --- | --- | --- | --- |
| Total choice | Each P(n,·) has a member | One member for each n | Δ¹₂-CA₀ |
| Dense | P meets every cylinder | Members of P meeting every cylinder | Δ¹₂-CA₀ |
| Relative | P has a member | Members of P meeting every cylinder that P meets | Π¹₂-CA₀ |

Over RCA₀ the first and third rows retain their strength. The middle row
can fail to give even weak König's lemma. This persists for Dense applied
to **every formula of second-order arithmetic**. Conversely even arithmetic
Dense fails in the model of computable sets. The difference concerns how
one reads information out of the resulting sequence.

## 1. Reading an answer after the last marker

Total choice gives Dense by requesting P(X) with X extending the nth
finite string. For the reverse direction assume ACA₀ and a total P(n,X).
Build a single class of streams. The first 1, after n zeros, chooses n.
Read subsequent bits in pairs. Require a last pair 11, after which every
pair is 00 or 01. Earlier pairs are arbitrary. The second bits after the
last marker form X. Require P(n,X).

This condition is Π¹₁. Existence of a correctly formatted tag and final
marker is arithmetic. Universally require P for every qualifying parse,
substituting the bit definition of the decoded X. Each prefix extends to
a member. Add a tag if needed, finish any partial pair, append 11 and
encode a solution. From a dense sequence take the first column in each
[0ⁿ1]. Arithmetic comprehension locates all last markers and reads all
answers. This proves the middle row by [note 16](Theory.md).

A single terminal marker can be recognized only after ruling out later
markers. Existence of such a position in every column alone does not
license a set recording them all in RCA₀. Sections 3–5 show that no
different decoding gives the same reversal there.

## 2. Empty cylinders as information

For Relative include the all-zero stream and all 0ⁿ1 X with P(n,X).
This is coanalytic. First take as P the arithmetic requirement that X(0)
correctly reports halting of program n on n relative to a fixed oracle.
Every tag is inhabited. Unbounded search for its first visit terminates
and yields the jump already in RCA₀. We thus have ACA₀.

For an arbitrary Σ¹₂ predicate ∃X P(n,X), the tag is visited exactly
when this predicate holds. Arithmetic comprehension collects the visited
tags. Taking complements gives Π¹₂ comprehension. Conversely this
comprehension decides which cylinders are inhabited. Apply total choice
to require membership in P everywhere and extension of the specified
prefix whenever inhabited. Nonemptiness handles all remaining indices.
This proves the third row. The first follows from note 16.

## 3. A lower bound in weak models

**Π⁰₂ Dense is provable in RCA₀.** Given ∀n ∃m θ(X,n,m) with
bounded θ and fixed parameters, start in any desired cylinder. At step n
search for a finite extension and m on which θ is verified with every
oracle query answered by the prefix. Require at least one new bit.
Density supplies a real justifying this finite search for each current
prefix. The search is therefore total. Existence of a run through n
steps is Σ⁰₁, so induction in the base suffices. The resulting stream
satisfies all tests and the procedure is uniform in the starting prefix.

**Σ⁰₂ Dense already enforces strict extension.** Fix any available A.
For each oracle program e on pairs of numbers, run it using A as if
computing a binary array. Watch for the first column whose first e+1
computations have all returned the bits 0ᵉ1. Use the first discovery in
a fixed dovetailing, breaking ties by column number. If that chosen
column is a total binary stream, remove it from the cylinder [0ᵉ1].
Never change the chosen index, even if the column proves partial.

Use as class the streams having a tag and surviving this removal. This is
Σ⁰₂. Guess the tag e and either require no discovery ever, or exhibit the
first discovery and a position at which the chosen computation never
returns the corresponding bit of the candidate. The last test is universal
over time. Each cylinder meets the class, provably in RCA₀. Extend into
some tag and take two distinct eventually zero continuations. At most
one can be removed. No A-computable dense array can lie in the class,
since at its own tag some column is discovered and removed. In
particular the computable ω-model fails Σ⁰₂ Dense.

These two results distinguish the quantifier orders even for ordinary
number formulas. They do not give a lower bound by the jump.

## 4. Building weak models with all definable dense sequences

**Theorem (external, paper proof).** There is a countable ω-model of
RCA₀ + full Dense failing WKL₀. There is also one of WKL₀ + full Dense
omitting the halting set. Here full means a scheme for each ordinary
finite formula, with parameters. It does not quantify over arbitrary
external subclasses of the model.

Fix a noncomputable C, for example the halting set. Conditions are reals
A not computing C. For the first model also forbid computing a path
through a fixed infinite computable binary tree U with no computable
path. One example at length k requires bit e < k to differ from the
binary output of program e on e if seen within k steps. Each level is
nonempty, and a computable path contradicts its own index. Extension is
Turing reducibility A ≤ₜ B. A real is available at A if computable in A.

### Forcing with actual parameters

Rewrite formulas using atoms, conjunction, negation and existential
quantifiers of both sorts. A forces an atom by its actual truth, a
conjunction by forcing both parts, and an existential by forcing an
instance with a witness already available there. All numbers are
available. A forces ¬φ if no extension forces φ. Use actual reals as
parameters once they are available. Induction gives persistence.
Every formula can be decided by extension. If no extension forces it,
the current condition already forces its negation.

For a chain meeting these decisions for every instance with parameters
ever available, take M to be the union of its lower Turing cones. Then

    M ⊨ φ   iff   some stage with its parameters available forces φ.

Induct on φ. For conjunction take the later of two stages. For a real
existential a witness of M appears at some stage, after which the
induction hypothesis applies. For negation, a true negation rules out
any positive decision by induction, leaving a negative decision.
Conversely a negative decision precludes a later positive one, including
any earlier positive decision carried forward. This proves the truth
lemma. The extension construction below makes the decisions compatible
with Dense.

### Meeting a class requirement

Fix a formula P(X) with parameters available at A. If there are an
extension D and a cylinder [s] such that no extension of D forces P(X)
for any available X in [s], go to D. The truth lemma ensures that P
will miss [s] in the final model.

Otherwise, above **every** extension and for each cylinder one can go
further and force P of some available member of that cylinder. Build a
temporary ascending chain D₀ = A, D₁, … doing this for all finite
strings. Put I equal to the union of its lower cones. This countable
Turing ideal contains no forbidden real or forbidden path. Let S consist
of the chosen witnesses. It is externally dense, lies in I, and each
member has a forcing certificate at some Dᵢ. This temporary chain need
not decide formulas. We need one allowed upper bound B containing a
dense array from S.

### Coding the temporary chain while preserving omissions

Use two arrays F,G. We want all F columns in S with dense range and G
to include every Dᵢ among its columns. Put B = A ⊕ F ⊕ G. At a finite
stage lock finitely many whole columns of F to members of S and of G to
members of I. Permit finitely many bit constraints elsewhere. Every such
partial assignment can be completed column by column, since S is dense
and I includes computable reals. The join H of A and the finitely many
locked columns belongs to I. Searches over compatible finite bit
assignments and finite computations are effective in H.

* To defeat a program computing C from B, extend the bits to force a
  wrong output on some input if possible. If impossible, some input has
  no compatible finite convergence, or else H computes C by searching
  for a convergence on each input. The latter contradicts H in I.
* When U is present, also defeat each program computing a path. Secure
  a finite output prefix outside U if possible. Otherwise, if a finite
  strengthening blocks convergence on an input, keep it. If neither is
  possible, search successively in H for nested finite extensions
  securing longer convergent output prefixes. Every prefix lies in U.
  This computes a path in H, again impossible. Here it is crucial to
  allow a strengthening before testing for blocked convergence.

Interleave these requirements with locking the least free F column
consistently, locking a fresh unconstrained F column in the next cylinder,
and storing the next Dᵢ in a fresh G column. Finish unused G bits by
zeros. Every forbidden computation has been defeated. Each Dᵢ is
computable from B by a fixed column index for that i. No uniform map
from i to indices is needed. Thus B is an allowed condition above A.
It forces P(F[j]) separately for every j by persistence. The truth
lemma gives membership for every column in the final model.

This step adapts [David Marker, *Enumerations of Turing ideals with
applications*, §2](https://doi.org/10.1305/ndjfl/1093635587).
The extra work here is to obtain the dense set S from possible forcing
witnesses and to retain their certificates as the ambient model grows.

### Final chain

Start at a computable real. At each stage list externally the countably
many instances with parameters available at that stage, including all
decisions and class requirements. Schedule the jth item of the ith list
by a fair pairing with stage at least i. These lists need no effective
enumeration. Later parameters, including the arrays just added, therefore
receive their own requirements. The union of the lower cones is a Turing
ideal and hence an ω-model of RCA₀. The truth lemma and the two cases
above give full Dense. With U forbidden it fails WKL₀.

For the other model drop U and add requirements to supply paths through
all available infinite binary trees. The relativized [cone avoidance
basis theorem, Theorem 3.14](https://www.math.uchicago.edu/~drh/Papers/Papers/rm.pdf#page=31)
gives a path whose join with the current condition still omits C. The
union satisfies WKL₀ and omits C = 0′, so fails ACA₀.

## 5. The converse separation and a preservation theorem

**WKL₀ does not imply arithmetic Dense.** The arithmetic version of the diagonal in §3 works
whenever there is a single arithmetic predicate E(i,k) whose rows are
cofinal in the model's Turing degrees and all belong to the model.
The array itself need not belong. Give tag e to the pair (i,program)
coded by e and use E(i,·) as oracle. Every array in the model is caught.

Here is an explicit such ω-model of WKL₀. Construct a binary array Y.
Write Hᵢ for the finite join of its columns before i, with H₀ computable.
For each i, program e and binary node s, reserve a bit of column i.
Run a deterministic search relative to Hᵢ for evidence that one child
of s has finite height in the tree computed by e. Evidence for child b
consists of a level above or at sb with all extending nodes there
reported absent. Dovetail the searches and use only the first result,
breaking ties deterministically. If b wins, require the bit to equal
1 − b. Impose this even for partial programs or malformed trees.

These are effectively closed constraints on Y. A violation uses finitely
many oracle bits and a finite run including the first result. A solution
exists by choosing successive columns externally, since column i is
constrained only by earlier ones. Thus a solution computable in 0′ exists.
Indeed, at each bit use 0′ to test for a finite level witnessing emptiness
of a child in the computable binary presentation and continue down a
nonempty child. Fix this Y. The union of the lower cones of the Hᵢ is
a Turing ideal. If an infinite binary tree is computed by e in Hᵢ, start
at the root and follow the reserved bits. At every node of infinite
height at least one child has infinite height and any finite one is
detected. Hence Hᵢ₊₁ computes a path. This proves WKL₀. The rows Hᵢ
are uniformly arithmetic because Y is computable in 0′. The diagonal
applies. In particular full Dense and WKL₀ are incomparable over RCA₀.

**Preserving path failures.** Start §4 at any A and forbid paths through
any fixed countable family of trees on natural-number strings with no
A-computable path. Drop C if desired. In the coding argument use one
requirement per program and tree. The search for nested convergences
does not query the tree. If no extension forces an invalid prefix, all
the outputs it finds belong to the tree automatically. Thus arbitrary
branching and externally specified trees are allowed.

Consequently, for any fixed Π⁰₂ formula R(X,Y), the following are
equivalent in ordinary external mathematics.

* Every ω-model of RCA₀ + full Dense satisfies ∀X ∃Y R(X,Y).
* For each X there is a Y computable from X satisfying R(X,Y).

The second implies the first by downward closure and arithmetic
absoluteness. If the second fails at A, let R(A,Y) have form
∀n ∃m θ(A,Y,n,m) with bounded θ. Make a tree of guesses for bits of Y
and witnesses m for successive n. Reject finite violations as in
[note 16](Theory.md). An A-computable path yields an A-computable
solution. Conversely a solution computes the witnesses together with A
by search. Preserving this tree's lack of paths in a model containing A
therefore preserves failure of the instance. This comparison is about
ω-models. It gives neither a uniform index nor a syntactic conservation
theorem. For example, taking R to demand a function differing from each
convergent diagonal computation shows that full Dense need not even
provide a diagonally nonrecursive function with arbitrary natural outputs. Here Y codes
the function by its graph, totality is Π⁰₂ and disagreement is Π⁰₁.

## 6. Scope and next question

[Note 18](Low.md) sharpens the separation to Σ⁰₂ Dense and establishes
a low solution theorem. [Note 19](Limits.md) studies decoding at the limit.

[Diagonal.lean](Diagonal.lean) checks density after deleting at most one
stream per tag and exclusion of indexed dense arrays, assuming capture
and the elementary properties of tags. The complexity bounds are on paper.

[Generic.lean](Generic.lean) verifies persistence, density of decisions
and the truth lemma for a chain with the specified coverage. Its theorem
`denseInUnion` checks that either outcome of a met requirement suffices
for the Dense implication in the union. Only the
instances of ordinary finite syntax are scheduled. The Turing ideal
construction, omission argument and reverse mathematics above are paper
proofs. The comparison with Marker concerns the method. Priority for the
exact scheme has not been established.

An open direction is to classify which additional information attached
to each selected column bridges the gap between §3 and §1. For example,
if a solution must identify a last marker in the chosen syntax, the
obstruction to decoding disappears. Can an intrinsic property of the
space give the same effect without prescribing a particular syntax?
