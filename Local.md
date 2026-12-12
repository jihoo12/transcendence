# Local moves, finite tests and the induction gap

Research note 14 · [Choosing a split](Selection.md) · [Index](INDEX.md)

The distinction in this note concerns models whose natural numbers may
be nonstandard. The practical question is whether an axiom need only
bound the next move. We can avoid assuming an infinite witness in the
output. Asking for success at arbitrarily large finite depths already
has the full strength of the whole-witness axiom. For the one-move
version we isolate a precise obstruction and give reductions.

## 1. Four requirements on a binary tree

A prefix is live when it belongs to some set of nodes of the tree in
which each member has two incompatible proper extensions in that set.
A good move chooses a pair of live incompatible proper extensions.
A bound b is strictly increasing with b(n) > n. A move from a prefix
of length n is bounded if both children have length at most b(n).
As in [note 10](Worlds.md), all objects are coded in second-order
arithmetic. The following rules quantify over every input tree T.

| Rule | Required output |
| --- | --- |
| Local bound LB | A single b permitting some good move at each live prefix |
| Local choice LC | One total table returning a good move at each live prefix |
| Finite tests FT | One b permitting bounded diagrams of unbounded finite heights at every live prefix |
| World extension WE | One b permitting a whole bounded witness at each live prefix |

Dead inputs are unconstrained. In FT the diagram is an ordinary finite
object, with no requirement that its leaves be live. Height zero is
vacuous and each additional level requires a legal bounded split at
every leaf. The same b is used at all heights.

**Over RCA₀, FT ↔ WE ↔ Π¹₁-CA₀.** WE gives FT by arithmetic induction
inside a fixed witness. FT yields arithmetic comprehension by the
delayed-halting trees of note 10, using just a diagram of positive
height. Truncation gives all smaller heights. Arithmetic comprehension
forms the passing set, consisting of nodes with diagrams of all heights.
The finite-menu proof in note 10 makes this set a bounded witness. Thus
FT implies WE. In particular this proof never has to select compatible
diagrams as its input data.

**Over RCA₀, LC implies LB and LB implies ACA₀.** Maximize output lengths
over a level for the first implication and use the delayed-halting trees
for the second. WE implies LC by forming the live set first.

## 2. A missing induction instance

Work with a fixed T and a local bound b. Write F(n) for

    some live prefix has no legal b-bounded diagram of height n.

F is Σ¹₁ since the failure test is arithmetic and a live witness can
be supplied as one set. F(0) is false. If F(n+1) holds, take a local
good split at a failing prefix. One of the live children must fail at
height n, since two successful diagrams can be combined. Thus F(n).

Consequently any nonempty failure class has no least element. Induction
for the Π¹₁ predicate ¬F(n) rules it out, as does Σ¹₁ induction by the
dual least-number principle. Explicitly, if F(a) then the initial segment
of true statements F(a), F(a−1), … propagates by Σ¹₁ induction up to
F(0). Hence LB and LC both give Π¹₁ comprehension with this added
induction, and both have exactly the same ω-models as WE. This does
not establish their equivalence over the bare base. The fact that the
numbers are standard in an ω-model does not require that the model
be correct about all external paths.

The same argument proves a criterion for any LB instance. For that b the
local-to-whole passage is valid exactly if the displayed failure predicate
satisfies the least-number implication. When induction fails for a general
Σ¹₁ formula, one cannot simply assume that its failure is realized by
a tree of this particular form.

## 3. The equivalent number problems

In this section work over ACA₀, with arbitrary set parameters. For an
analytic predicate P(e,k), abbreviate the section by Pₑ. It may be empty.
There is no presumption that nonempty analytic sets have least elements
in a nonstandard model.

* **Numerical bound NB.** Give a total f such that if Pₑ is inhabited,
  some member is at most f(e).
* **Numerical choice NC.** Give a total c such that if Pₑ is inhabited,
  c(e) is a member.
* **Binary choice BC.** The same as NC restricted to k = 0,1.
  In particular no proof that one alternative always holds is required.

Then LB ↔ NB and LC ↔ NC. Here are details avoiding iteration on the
predicate Live. Given T, the feasible lengths for a good move are
analytic, as are the codes for such moves. Apply NB or NC to these sets.
In the bound case take arithmetic maxima over finite levels. No search
for a live endpoint is used to compute the bound.

Conversely, use the tree normal form of P(e,k) and encode path existence
by a component whose root is live iff P(e,k), as in note 10. Under an
outer tag for e attach the k-th component at the inner tag 0ᵏ1, and
include the all-zero spine. If Pₑ is inhabited the outer root is live.
At least one of two incompatible live extensions leaves the spine.
The first suffix 1 gives k, and restricting the endpoint's witness to
its descendants proves that the corresponding inner tag is live. Thus
the local bound supplies a range containing a member, and the local
choice supplies a member. A total decoder uses any default on malformed
outputs. All of this needs only one application of the local guarantee.

BC separates disjoint analytic predicates by putting them at the two
options. It also separates disjoint coanalytic predicates by using
their complements as the options, with the appropriate bit convention.
In particular BC implies ATR₀ by the classical [analytic separation
equivalence](https://www.math.uchicago.edu/~drh/Papers/Papers/rm.pdf#page=167).
The two separation consequences alone do not yield a choice rule for
arbitrary overlapping partial sections in this argument.

## 4. Bounded lists collapse to two-way comparisons

**NC ↔ NB + BC over ACA₀.** Only the reverse direction needs proof.
Use NB to obtain a finite list 0,…,f(e) meeting Pₑ whenever possible.
Use BC on every ordered pair of entries, with the two membership claims
as alternatives. Say u beats v when they differ and the comparison of
(u,v) chooses u. No entry beats itself. Score an entry by the number
of entries it beats. Choose a maximum score by finite arithmetic search.

If x is valid and y invalid, every opponent beaten by y must be invalid.
Thus x beats every one of those opponents. Moreover x beats y, which
y cannot do. Consequently a valid candidate strictly outscores every
invalid candidate. This proof uses two fixed membership statuses and
inclusion of *arithmetic* rows of the score table. It never collects the
set of valid indices or runs induction on it, even if the finite list
has nonstandard length. Equal-status comparisons can be inconsistent
between the two input orders.

## 5. What a countermodel to the LC reversal would have to do

Suppose a model of ACA₀ + BC has a proper Σ¹₁ inductive cut I. Thus I
is downward closed, contains zero and is closed under successor. Fix a
number a outside I. For every analytic predicate P(e) there is a total
number function f in the model, with values at most a, satisfying

    P(e)  ↔  f(e) ∈ I.

To see this, ask BC simultaneously to choose between P(e) and membership
of i in I. Let f(e) be the least i ≤ a where the first option was chosen,
using a as default. This search is arithmetic in the choice table. If
P(e) is false, all indices in I choose the second option. If P(e) is
true, every index outside I chooses the first. The least such choice
cannot be outside I since the complement has no least member. This
proves the equivalence without computing I.

Apply this reduction to pairs (e,k). Among all k the values f(e,k)
have an arithmetic minimum since the range is nonempty and definable in
the function parameter. Choose the least k attaining it. If any candidate
was valid, the minimum value is in I by downward closure. This gives
NC even for unbounded sections. Similarly a universal number quantifier
over P(e,k) is represented by the *maximum* score f(e,k), which exists
arithmetically because of the fixed upper bound a.

A failure of Σ¹₁ induction yields such a cut: for an inductive predicate
R missing a number, take those n for which there is one coded sequence
of witnesses to R(i) for every i ≤ n. The sequence condition is analytic.
It starts at zero, is downward closed by restriction, and is closed under
successor by appending one witness. This argument avoids assuming any
finite choice scheme.

In particular, over ACA₀ **BC + failure of Σ¹₁ induction implies LC**.
Any model of LC without full Π¹₁ comprehension must exhibit the cut
behavior above, by §2. This is a constraint on a possible countermodel,
not a construction of one. Whether the local rules alone suffice in
nonstandard models remains unresolved in this note.

## 6. Verification

Run [`lean Tournament.lean`](Tournament.lean) and [`lean Cut.lean`](Cut.lean). The former checks the
finite score argument for an arbitrary predicate. The latter checks
one-step failure propagation, the cut comparison and the min/max
implications for an abstract index type. It does not assume that Lean
natural numbers have a proper inductive cut. Lean's logic is the ambient
metatheory. No nonstandard model or proof in the syntax of RCA₀ is
formalized. Earlier finite tests and tag parsing are checked separately
in Split.lean and Selectors.lean.
