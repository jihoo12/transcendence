# Restoring bounded collection

Research note 15 · [Coded sets](CodedSets.md) · [Index](INDEX.md)

**Result for the graph interpretation.** Let S be a β-model of Π¹₁-CA₀.
The hereditarily countable universe V(S) satisfies Kripke–Platek set
theory with infinity precisely when S can make countably many choices of
reals subject to Π¹₁ conditions, with real parameters allowed. Collecting
all finite hyperjump histories is one special case. Even iterating that
particular repair through any fixed finite number of successive uniform
joins does not guarantee KP.

We work externally with standard integers and correct well-foundedness.
This is a semantic comparison of particular models, not a claim about
equiconsistency or a proof-theoretic reversal in RCA₀. For background on
the coding method see [Simpson on countable sets and ATR₀](https://sgslogic.net/t20/papers/ATR0set.pdf)
and [Simpson on β-models, §I.5](https://sgslogic.net/t20/sosoa/chapter1.pdf#page=27).

## 1. What must be collected?

A β-model has the true natural numbers and is correct about whether a
tree it codes has an infinite path. [Note 11](CodedSets.md) represents
each set by a well-founded directed graph coded by a real of S. A node
denotes the set of values of its children. V(S) is the transitive universe
of these values. We use the following three properties established there.

* Its reals are exactly S. Every nonempty set is the range of a sequence.
* One can compute the equality table of a graph inside S using Π¹₁
  comprehension, even with duplicate representations of the same value.
* The ordinary KP axioms with infinity apart from Δ₀ collection hold.
  A fixed bounded formula can be evaluated by number quantifiers in a
  graph once the equality table is given.

Write AC(Π¹₁) for the following scheme in S. For every Π¹₁ formula
P(n,X), if for every n there is a real X satisfying P(n,X), then there
is one real coding columns Xₙ satisfying P(n,Xₙ) for every n. Equivalently
one may allow Σ¹₂ predicates, since the extra existential real can be
packed into the selected real and later projected out. The premise is
evaluated in S. No assertion about witnesses that only exist outside S
is made.

## 2. From bounded collection to choice

Use the tree normal form of P. With its parameters fixed, P(n,X) holds
iff a tree recursive in n,X and the parameters is well-founded. A
certificate consists of X, an ordinal, and a ranking of all nodes
strictly decreasing down the tree. Verification is a bounded formula
of set theory. Use ω and the graphs Add and Mul as parameters for
arithmetization as in [note 11, §3](CodedSets.md). Real variables in
the input are required to be subsets of ω.

For a true instance take the Kleene–Brouwer well-order of the tree.
Its initial segments give a graph for the ranks and its order type
gives their common strict bound. Its code lies in S. Conversely a
verified ranking rules out every external path. This uses β-correctness
when passing from the internal Π¹₁ assertion to actual well-foundedness.

Apply Δ₀ collection in V(S) with domain ω to obtain a set of such
certificates covering all n. In its graph, for each n choose the
least child label that represents a certificate valid for n. Verification
uses the equality table and a fixed bounded formula, hence is arithmetic
in available real parameters. Reading the chosen X components gives the
required single real by arithmetic comprehension. Therefore S satisfies
AC(Π¹₁).

## 3. From choice to arbitrary bounded collection

Suppose in V(S) that for every x in a there is y with θ(x,y,p), where
θ is bounded and p denotes a fixed finite tuple of parameters. If a is
empty, take the empty collecting set. Otherwise enumerate its members
with repeats by child labels iₙ of a given code for a. This enumeration
is arithmetic in the code, with a fixed default child.

A candidate real Z for input n supplies a rooted graph G for y and a
binary relation R on the disjoint union of G and the fixed parameter
graphs, including that of a. Require:

1. The graph code is well formed and has no infinite downward path.
2. For each pair u,v the relation R holds exactly when every child of u
   matches some child of v by R and conversely.
3. The number-quantifier translation of θ using R is true at iₙ, the
   root of G and the parameter roots. Equality is R. Membership of u
   in v is the existence of a child of v related to u.

The first condition is Π¹₁. The other two are arithmetic. In particular
the relation R is part of the candidate and the local equations have
**both** directions. A merely sound partial relation would allow
incorrect answers to negative atomic tests. Induction on the first
node in the well-founded graph proves that any exact table agrees
with equality of values. Conversely the true equality table satisfies
the equations and is available in S. Thus every n has a valid candidate
in S and the choice scheme supplies one sequence of them.

Under a fresh root put disjoint copies of the chosen Gₙ with edges to
their roots. The resulting real is arithmetic in the chosen sequence.
Any descending path would eventually remain in one component, which
is impossible. Its value collects witnesses for all elements of a,
including any repeated values. This proves Δ₀ collection and finishes
the equivalence. No global choice principle for all sets of V(S) was
used.

## 4. A strict hierarchy of partial repairs

Let H be the hyperjump and define operators for each external finite k:

    F₀(X)     = H(X)
    Fₖ₊₁(X)   = ⊕ₙ Fₖⁿ(X),            Fₖ⁰(X) = X.

Iteration here is composition of one fixed operator. At each successor
in k we package *all* its finite iterates into a single real. This uses
the hyperjump, distinct from the ordinary jump in notes 06–08.

Three facts justify the model calculation.

* From X ≤ₕ Y one gets H(X) ≤ₜ H(Y). Use a pair of analytic definitions
  of the bits of X and their complements relative to Y. A path through
  an X-computable tree can be certified by a path together with a
  consistent answer stream and witnesses to its bit definitions. Countably
  many witnesses can be encoded in one real in the external metatheory.
  Thus path existence is analytic in Y. For a known Turing reduction
  the transformation of indices is uniform by direct substitution.
* For each fixed k, Fₖ is uniformly monotone under given Turing reductions.
  The successor case computes reductions between the n-th columns by
  n finite iterations of the preceding index transformation. If X ≤ₕ Y
  it follows that Fₖ(X) ≤ₜ Fₖ(Y) too. At the join step the zeroth column
  X is computable from H(Y), which is available from the first column
  Fₖ₋₁(Y) for k ≥ 1. For positive columns start with the reduction at
  the previous operator and iterate the uniform transformation. This
  last argument is nonuniform in the initial hyperarithmetic relation.
* Each Fₖ(X) computes X and H(X). Thus Fₖ(X) is never hyperarithmetic in
  X. Also Fₖ₊₁(X) computes Fₖ(X) by its first positive column.

Now take

    Sₖ = {Y | for some finite n, Y ≤ₕ Fₖⁿ(∅)}.

The columns increase under Turing reducibility, so this family is
closed under finite joins and hyperarithmetic reducibility. By monotonicity
it is closed under Fₖ and hence under H. The standard β-model criterion
in [Simpson, remark I.5.4](https://sgslogic.net/t20/sosoa/chapter1.pdf#page=27)
therefore gives a β-model of Π¹₁-CA₀. Every lower Fⱼ, j ≤ k, is available
on each input. Yet Fₖ₊₁(∅) cannot belong to Sₖ: if the join were
hyperarithmetic in its n-th column, so would its next column, contradicting
strictness. In particular S₀ is the minimum β-model from note 10 and S₁
supports the recorded chains of note 11 on every input.

## 5. Why each of these models still fails KP

For fixed k one can verify Y = Fₖ(X) with a bounded set formula
Stepₖ(X,Y,c) using certificate c. The base case is the ranked trees
and paths of note 11. Inductively require c to contain a sequence of
reals whose join is Y, whose zeroth entry is X, and a sequence of
Stepₖ certificates on adjacent entries. Quantifiers verifying these
sequences are bounded by the certificate, ω, and the arithmetic tables.
There is a separate formula at each fixed k, with no appeal to a truth
predicate for arbitrary formulas.

For true X,Y the graph of a valid certificate is uniformly computable
from X ⊕ Y for each fixed k. At level zero H(X) decides which trees
need rankings, and selects paths on the others by subtree queries.
At the next level all inputs and outputs of the lower certificates
are columns of Y. Their graphs can be assembled under one root. The
level of recursion in this construction is a fixed finite number.

Apply the collection argument of note 11 to histories of n successive
Stepₖ instances. Given closure under Fₖ, each n has a history. A single
collecting set for all n yields Fₖ₊₁(X) by extracting the last real in
each history. Conversely that join constructs all these histories under
one root. For X = ∅ in Sₖ the collecting set therefore fails to exist.
This witnesses failure of KP at every finite level of the repair scheme.

## 6. Even all finite repairs together do not suffice

Set S* = ⋃ₖ Sₖ in the external metatheory. The chain is increasing:
Fₖ₊₁(X) computes Fₖ(X), and induction with monotonicity gives the same
comparison for any fixed number of iterates. Thus S* is again closed
under joins, hyperarithmetic reducibility and H. It is a β-model by
the same criterion. Given any X in S* and any finite j, choose a
level containing X of index at least j. This proves closure under
every Fⱼ, including the join required for each fixed history scheme.

To test *variable* k, use one bounded verification formula, not an
infinite disjunction of formulas. A certificate for k consists of a
table indexed by all finite strings of naturals of length at most k.
Each table entry contains an input real and an output real. The root
input is ∅. At every address of length less than k, the outputs of the
parent are read as a sequence by columns. More precisely, if its input
and output are X and Y, require column zero of Y to be X. For each n
the child indexed by n must have input column n of Y and output column
n+1 of Y. At addresses of length k require a Step₀ certificate for the
local input and output. Include those certificates in the table.

All addresses have natural-number codes. Universal tests on addresses
and child numbers are bounded by ω. Every table entry is obtained from
the supplied graph by bounded quantifiers. This gives one Δ₀ formula
with parameters ω, Add and Mul. External induction up the finite height
shows that the root output must be Fₖ(∅). For each standard k a genuine
table exists in V(S*) by the same finite construction as in §5, using
the available Fₖ(∅). This use of standard k is legitimate for the
transitive model under consideration.

If Δ₀ collection held for these tables, it would give one graph from
which the root outputs for all k could be read, as in §3. The join
⊕ₖ Fₖ(∅) would then lie in S*, hence in some Sₘ. Its (m+1)-st column
is absent from Sₘ by §4. This contradiction shows that all the fixed
finite repairs together still fall short of KP.

## 7. An axiom using only the marked observations

The comparison gives a candidate next axiom stated directly in terms
of [the marked points of note 09](Horizon.md). Use its single uniform
evaluator. For a public stream A ⊕ X, let Surv(A,X,e) say that marked
point e is in the perfect kernel of the silent fiber. Use the existence
of a splitting system in its tag as the formula for survival. By β-correctness
this agrees with external survival for these marked points. Let e(n) be
any primitive recursive assignment of indices. Additional real parameters
can be joined into A.

**Collecting failures.** If each requested mark can be made to disappear
by some choice of X, one real records choices making them all disappear:

    [∀ n ∃ X ¬Surv(A,X,e(n))] → ∃ Z ∀ n ¬Surv(A,Zₙ,e(n)).

The mark concerns ultimate survival, not silence of the evaluator on a
single target. The observer is the same throughout. The public input
varies. No bound on the derivative stage of disappearance is supplied.

This principle is equivalent to AC(Π¹₁) in these models. Each negative
test is Π¹₁. Conversely, for any Π¹₁ predicate P(n,X), choose the tree
index e(n) whose having a path is equivalent to ¬P(n,X), using A for the
fixed parameters and X for the variable one. The marked-point reduction
makes disappearance equivalent to P(n,X). The indices can be obtained by
substituting n into a fixed tree test. This proves both directions with
the same variable X. By §§2–3, the displayed observation principle is
therefore exactly what is needed for KP in V(S).

**Collecting survivals** already holds in every β-model under consideration.
For each n the condition ∃ X Surv(A,X,e(n)) is analytic in A. Encode a
witness X and its path together in a tree on natural numbers. Use H(A)
to choose the least viable successor at each step, uniformly in n.
The joined choices belong to S. Thus the positive and negative variants
have different strengths even though they differ by a sign. Section 6
gives a model where the positive variant and all fixed finite repairs
hold while collecting failures does not.

[Note 16, §5](Theory.md) lowers the initial hypothesis to a β-model of
RCA₀ by reflecting the existence of exact equality tables.

## 8. Verification

Run [`lean Graphs.lean`](Graphs.lean). The file checks that equality of decoded values
obeys the two-way local equations, that bisimulations are sound, and
that a proposed exact table gives correct equality and membership tests
on a well-founded graph. It assumes an extensional value universe and
a decoding relation. Construction of the universe, the model comparison,
the logic of choice schemes and the hyperjump hierarchy are paper
arguments. Run [`lean Collection.lean`](Collection.lean) as well. Its Ladder
section checks nestedness, closure under each fixed operator and the
absence of a common upper bound in the union, assuming the abstract
order and column properties of §4.
