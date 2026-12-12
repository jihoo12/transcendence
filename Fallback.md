# Closed tests with an alternative path

Research note 28 · [Two levels](TwoLevels.md) · [Index](INDEX.md)

Write D₂ for the assertion that every dense Σ⁰₂ subclass of Cantor
space has a dense sequence of its members, with real parameters
allowed. Here a sequence is a single real coding all columns.
[Note 18](Low.md) separates D₂ from weak König's lemma (WKL).
Adding the [gap axiom](TwoLevels.md) changes the situation.

**Theorem over RCA₀.** If D₂ holds and WKL fails, every total family
of Π⁰₂ conditions P(j,X) has a common Turing bound for solutions.
More precisely,

    ∀ j ∃ X P(j,X)  →  ∃ B ∀ j ∃ X (P(j,X) and X ≤ₜ B).

Consequently **D₂ plus the gap implies WKL**. Moreover, under failure
of WKL, D₂ already implies Dense for Σ⁰₃ classes and for projections
of Π⁰₂ classes. This last conclusion concerns actual sequences with a
single code, even though the common-bound conclusion allows separate
reduction indices for different j.

The method is related to [Simpson, *An extension of the recursively
enumerable Turing degrees*, Lemma 3.3](https://sgslogic.net/t20/papers/extre.pdf#page=7).
His embedding lemma uses finite tree segments to represent a disjunction
of mass problems up to Muchnik equivalence. Here we keep a specified
input track, work inside a model missing a path, and arrange density
after arbitrary finite observations. We make no priority claim for the
resulting implications.

## 1. Compiling a sequence of tests

Fix an infinite binary tree U with no path in the model. Every finite
length has a node in U. For fixed parameters consider

    P(j,X)  iff  ∀ k ∃ m θ(j,X,k,m),

with θ a bounded number formula. At stage s, test k passes if some
m ≤ s has a positive verification using the first s+1 bits of X within
s steps. Use finite simulations that defer any query beyond the prefix.
A passing test gives a genuine witness. For a true test, all sufficiently
late stages pass because one successful computation has finite length
and finite oracle use. The same convention works with multiple real
inputs.

Use a stream of triples at successive stages s. The first track is X.
The second bit indicates success. The third supplies a filler bit.
The following constraints are closed, meaning every violation can be
detected from finite information.

* If the success bit is 1, require test k to pass at s, where k is the
  number of earlier successes. Ignore the filler bit at that stage.
* Between successes require every finite prefix of the filler block to
  be in U. Each success resets the block to the empty string. Apply
  this rule also before the first success and during an infinite wait.

Call the legal streams Cⱼ. A triple takes three binary bits, so the
test is uniformly Π⁰₁ relative to the parameters and U.

**Soundness.** If a wait never ends, its filler tail is a path in U.
Every such tail of an available stream is itself available by recursive
comprehension. Hence a legal stream in the model completes each test.
Its first track satisfies P(j,X).

**Completeness.** Given X satisfying P(j,X), search for the first
passing stage of each successive test after the previous success.
For a wait of length d, choose the lexicographically first node of U
of length d and write its bits on the filler track. This works even if
the chosen node has no infinite continuation. Each block is independent.
The legal stream is computable from X, U and the fixed parameters.

These arguments use no comprehension of the set of eventual answers.
For soundness, reaching a block after k successes is a Σ⁰₁ fact about
a finite stream segment. Induction on k uses the impossibility of a
permanent wait from that particular block. For completeness, existence
of a finite successful run of the search through k tests is also Σ⁰₁.
The k successive success times increase strictly, so a sufficiently
long run supplies any requested output bit. The total computation
therefore gives a set by recursive comprehension. These observations
justify the construction for internal finite lengths as well.

## 2. From a dense sequence to a common bound

Form a class D of binary streams. A first 1 after j zeros gives the
request number. After this tag read words of length four. Require some
word 1111 after which every word is 0 followed by a triple, with the
triples forming a member of Cⱼ. Earlier words are free. The tag and
delimiter positions are existential number witnesses, and what follows
is checked by finite tests. Thus D is Σ⁰₂.

Every prefix extends to D. Insert a tag if necessary, finish any partial
word, append a fresh delimiter and then use completeness for that
particular request. This construction uses one solution at a time.
Apply D₂ to obtain a dense array B. For each j take a column starting
with the jth tag and the position of its final delimiter. From there
its first payload track is a solution computable from B, with the
column number and position as integer constants. This proves the bound.

The position of the final delimiter need not be uniformly decidable
in B. In an ω-model the external array of decoded answers can be taken
computable in B′ by searching for the first tagged column and using
the jump to check absence of later delimiters. Membership of B′ in the
model is unnecessary.

## 3. Applying the bound to the gap

Suppose an available A has for every j an available X with

    ∀ i ∃ s ∀ t ≥ s  A(j,i,t) = X(i).

For this A the solution at j is equally characterized by the Π⁰₂ test

    ∀ i ∀ s ∃ t ≥ s  A(j,i,t) = X(i).

Indeed every candidate satisfying the second test agrees at each
position with the available limit, by using a time after stabilization.
The common-bound theorem now contradicts the assertion that for every
B some j has no solution computable in B. This proves the stated WKL
consequence in the single-domain formulation. The two-level version
uses a marked approximation A to the upper witnessing array.

One can make the failed D₂ instance parameter-free in the
[perfect-tree example](PerfectIdeal.md). There the matrix A is computable,
and U can be the computable binary diagonal tree with no available path.
Thus that example fails D₂ already at a fixed effective countable union
of closed sets. No simultaneous closure under jump is needed to witness
the failure.

## 4. Keeping the projected stream from the beginning

There is a stronger transfer for density itself. Assume a dense class
of streams X is given by

    ∃ Y ∀ k ∃ m θ(X,Y,k,m)

with θ bounded. An additional existential number parameter is harmless.
Use records of four bits each, a bit of X and three auxiliary bits.
The X track starts at record 0. Require the existence of a finite
cut c after which the auxiliary tracks, starting at c, supply Y,
successes and fillers as in §1. Test the proposed witnesses using X
**from record 0**, including its pre-cut bits. At relative stage s
the first s+1 bits of both X and Y suffice for the finite simulation.
All auxiliary bits before the cut are ignored. The test on these raw
records is Σ⁰₂ since the existential real Y is now an actual track.

Any finite raw prefix may be completed to whole records. Choose an X
in the original class extending its prescribed X bits, take a witness Y,
and start the auxiliary verification at the next record. This proves
density. Conversely any available legal record has a cut and a Y for
which all tests pass, since U has no available path. Projection onto
the X track is uniform, independent of the unknown cut. A dense array
of records therefore gives a dense array in the original class. For
each finite X prefix, freely filling the auxiliary positions produces
a raw cylinder projecting into it.

This covers ordinary Σ⁰₃ predicates by allowing a number instead of Y
and covers tree projections with an existential function on the natural
numbers, using a total graph and finite path checks. A general conversion
of arbitrary arithmetic matrices into this form could require missing
Skolem functions in weak models. We claim only the displayed syntactic
forms and direct encodings. Conversely Σ⁰₃ Dense contains D₂, as does
Dense for projections of Π⁰₂ tests by coding an existential number.
Hence the schemes agree over RCA₀ plus failure of WKL.

## 5. A warning about 1-genericity

The same construction explains why arbitrary 1-generics cannot replace
the stronger path avoidance argument in [note 21](Collapse.md). In
ordinary computability theory take any noncomputable Δ⁰₂ real C, a
computable convergent approximation and a computable infinite binary
tree U with no computable path. Use the recurrence test of §3 for C.
The compact legal class has no computable member. A computable member
would compute either C via its first track or a path in U via an infinite
wait. Yet C computes a member by §1. In particular the construction works
for a noncomputable 1-generic below 0′, for example any fixed computable
input's output in [note 23](PerfectIdeal.md).

Thus a 1-generic can compute a member of a special effectively closed
class, where special means nonempty with no computable element. This
does not conflict with the proof that it computes no diagonally
nonrecursive function. The latter only needs one convergent extension
per input, with no requirement that the choices be nested.

## 6. Verification boundary

[Fallback.lean](Fallback.lean) checks the counter of successes, the
impossibility of an infinite wait when all available tails fail, and
assembly from increasing success times and finite filler blocks.
Its theorem `realize` uses classical choice for these abstract functions.
The finite searches in §1 supply their effective versions in the paper
proof. Oracle coding, the RCA₀ formalization argument, density transfer,
and consequences for the gap remain paper proofs.
