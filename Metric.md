# Which sequences have limits in the original worlds?

Research note 25 · [Column bounds](Closure.md) · [Index](INDEX.md)

A sequence of observations may be available only after a jump even
though every individual observation is available before it. In the
density metric this changes the strength of completeness, **even if
a rate of convergence is supplied**. The two-level calculation below
holds for every Turing ideal with standard integers.

## 1. Three meanings of completeness

Let M be a Turing ideal and N = J(M), the reals computable from the
jump of some member of M. Both contain the computable reals and are
closed under Turing reduction and finite join. Write

    ρₙ(E) = |E ∩ [0,n)| / n   for n > 0,
    δ(A,B) = limsupₙ ρₙ(A △ B).

Distance zero means that the disagreement set has density zero. In
this case each set is a **coarse description** of the other. Write S(M)
for the metric space obtained from M by identifying sets at distance
zero. S(M) embeds in S(N). All distances here are external quantities.
The inequalities and convergence conditions used below can equivalently
be tested with number quantifiers over rational bounds.

A code W is an array of binary streams W[k], stored by a fixed
computable pairing function. We use representatives throughout.

* **Lower codes.** An array W in M is Cauchy in δ. Does it have a
  limit represented in M?
* **Upper codes.** The array W belongs to N, and every W[k] belongs
  to M. If Cauchy, does it have a limit represented in M?
* **Relative closedness.** If B in N admits arbitrarily close
  approximations from M, is it at distance zero from a member of M?

In the first two questions, a fast array satisfies
δ(W[m],W[n]) ≤ 2⁻ᵐ whenever m < n. For an ordinary Cauchy array no
modulus is given. Relative closedness asks for no array of approximants.
This distinction matters in structures without choice for predicates
mentioning M.

## 2. The two-level theorem

Consider the following conditions.

* **HIGH.** For each A in M there is C in M with A″ ≤ₜ C′.
  Equivalently, N is closed under jump by [note 19, §2](Limits.md).
* **Column bound.** For each W in N whose columns belong to M there is
  B in M computing each W[k] separately. No effective assignment of
  indices is required.
* **Indexed bound.** In the column bound, one can choose the indices
  by a function f in N, so that the program of index f(k) with oracle B
  is total and equals W[k] for every k.
* **Stabilization of whole columns.** Every such W admits a binary
  array D in M with

      ∀ k ∃ i ∀ j ≥ i ∀ n   D(k,j,n) = W(k,n).

  A single stage works for all bits of a fixed column. A pointwise
  limit allows that stage to depend on n as well.

**Theorem.** The following are equivalent.

1. Every fast upper-coded array has a limit in M.
2. Every Cauchy upper-coded array has a limit in M.
3. Stabilization of whole columns holds.
4. The indexed bound holds.
5. HIGH and the column bound both hold.

Relative closedness implies these conditions. With countable choice
in (N,M) they are also sufficient for relative closedness. In fact,
choice is needed in this proof only for finding successive marked
approximants to one fixed target. [Note 26](MetricSeparation.md)
exhibits failure of the converse even with full marked comprehension.

For comparison, the answer to the lower-code question is always yes
for fast arrays, and is exactly HIGH for arbitrary Cauchy arrays in
ω-models. See [Hirschfeldt, Jockusch and Schupp, Theorems 8.1–8.3](https://www.math.uchicago.edu/~drh/Papers/Papers/metric.pdf#page=58)
and [Theorems 8.7–8.9](https://www.math.uchicago.edu/~drh/Papers/Papers/metric.pdf#page=61),
abbreviated HJS below. Their weak-base formulation of fast convergence
uses eventual prefix-density bounds. The constructions below work with
the numerical limsup convention. The necessity argument has strict
slack, so the same two-level result holds with their convention.

## 3. A fast sequence testing a whole array

For k ≥ 0 use the computable sets

    Rₖ = {2ᵏ(2u+1) : u ≥ 0}.

Each has density 2⁻ᵏ⁻¹ and their union misses only 0. Storing streams
on these sets in increasing order is the weighted join of
[HJS, Lemma 3.10 and Theorem 3.11](https://www.math.uchicago.edu/~drh/Papers/Papers/metric.pdf#page=14).
A global error of density zero has density zero in the induced numbering
of each Rₖ. Indeed the first l positions there lie below 2ᵏ⁺¹l, so
the error fraction is bounded by 2ᵏ⁺¹ times the global fraction at that
endpoint.

We amplify each stream X before storing it. Use the dyadic intervals
Iₜ = [2ᵗ,2ᵗ⁺¹) on its local numbering. On all of Iₜ, for t = ⟨j,n⟩,
put the single bit X(n). Use a computable pairing with ⟨j,n⟩ ≥ j.
Unused bit 0 is set to zero. This is a dyadic version of the uniform
coarsening of [Hirschfeldt, Jockusch, Kuyper and Schupp, Proposition 2.3](https://www.math.uchicago.edu/~drh/Papers/Papers/coarsereducibility.pdf#page=5).
A coarse description recovers the repeated bits by majority with only
finitely many incorrect pairs. Each wrong vote costs at least half the
block, hence at least one quarter of the prefix ending at 2ᵗ⁺¹.
Consequently for all sufficiently large j, the **entire** decoded copy
indexed by j agrees with X.

Now fix W in N with each W[k] in M. Form E in N by storing the amplified
W[k] on Rₖ₊₁, leaving R₀ and 0 at zero. Let Eₘ retain just the first m
streams and zero out everything else. Each Eₘ belongs to M by finite
joins, because m is a standard integer. The sequence of these Eₘ is
computable uniformly in W, hence belongs to N. Disagreements of Eₘ
with E or any later truncation lie among multiples of 2ᵐ⁺¹, so their
upper density is at most 2⁻ᵐ⁻¹.

By 1 this fast sequence has a limit B in M. The triangle inequality
gives δ(B,E) = 0. Restrict B to each Rₖ₊₁ and apply the majority decoder.
The resulting D is computable in B and satisfies 3. The spare R₀ is
what makes the inequalities strict at the stated fast rate.

## 4. From whole columns to indices and jump power

**3 implies 4.** Given D from 3, find for each k the least i such that

    ∀ j ≥ i ∀ n   D(k,j,n) = D(k,i,n).

The test is Π⁰₁ relative to D and the search terminates. Thus D′, a
member of N, computes these indices. The stable copy must equal W[k].
Use B = D and generate a program with k and i as finite constants to
read that copy.

**4 implies 3.** Take B and f from 4 and choose C in M computing B
with f ≤ₜ C′. Approximate f pointwise by a C-computable function
g(k,t) with limₜ g(k,t) = f(k). On input (k,j,n), dovetail all
computations with oracle B, index g(k,t), input n, for t ≥ j. Take
the first binary output in a fixed dovetailing. Some correct index
occurs, so a binary output eventually appears. Once j is past the last
change of g(k,·), every possible output is W(k,n), for all n at once.

**4 implies 5.** The column bound follows directly. To see why the
indices also force HIGH, fix A in M and take W[e] to be the singleton
consisting of the first halting stage of program e on e relative to A′,
or the empty set if it never halts. The array is computable in A′.
Each individual column is computable. If B and f witness 4, the oracle
B′ together with f decides whether the program with index f(e) and
oracle B ever outputs 1. This decides A″. Since B′ and f belong to N,
so does A″. This is HIGH.

**5 implies 4.** With an individual bound B available, test whether
a proposed index relative to B is total and agrees with W[k]. This is
arithmetic in B and W. HIGH gives arithmetic comprehension in N, so N
contains the graph of the least valid index at each k.

For the ideal of computable sets the column bound holds trivially while
HIGH fails. Thus the extra requirement about indices has real force.
Conversely [note 22](Columns.md) has HIGH but fails the column bound,
even with upper comprehension and choice in the marked language.

## 5. Producing the actual metric limit

Here is the needed effective direction of Miller's fast convergence
argument from [HJS, §8](https://www.math.uchicago.edu/~drh/Papers/Papers/metric.pdf#page=58),
with explicit slack in the estimates. From a fast code P, a limit is
computable in P. On block Iₜ let dₜ denote the fraction of disagreement
there. Choose the largest j ≤ t satisfying

    ∀ i < j   dₜ(P[i],P[j]) ≤ 3 · 2⁻ⁱ.

The choice j = 0 is always available. Copy the block from P[j],
setting the unused global bit 0 to zero.
For fixed i < j the block discrepancy is at most twice the prefix
discrepancy at 2ᵗ⁺¹. Its limsup is therefore at most 2 · 2⁻ⁱ.
For each fixed m, candidate m+1 eventually passes all its finitely many
tests. The selected j is eventually greater than m, so the output and
P[m] have block discrepancy at most 3 · 2⁻ᵐ from then on. For a prefix
ending inside Iₜ count the entire last block, giving at most twice the
fractional bound plus a vanishing contribution from finitely many early
blocks. The distance from P[m] is at most 6 · 2⁻ᵐ. This proves convergence.

To prove 5 implies 2, use arithmetic comprehension in N to take a fast
subsequence of the given Cauchy array. For example find increasing
cutoffs where all subsequent pair distances are at most 2⁻ᵐ for the mth
cutoff. The tests are arithmetic using rational bounds on the limsup.
For this fast subsequence use 3 to obtain D. Put P(k,n) = D(k,n,n).
This is one array in M. Each P[k] has only finitely many errors compared
with the corresponding term, so all distances are preserved. The fast
construction gives an M-limit, which is also a limit of the original
Cauchy sequence. Finally 2 implies 1.

If S(M) is relatively closed in S(N), any fast upper code first has a
limit in N by the same fast construction. It is approximable by members
of M and hence has a coarse description in M. Conversely if B in N is
approximable from M, marked countable choice can collect representatives
Aₖ in M with δ(B,Aₖ) < 2⁻ᵏ⁻² into a code in N. This is a fast sequence
whose M-limit must be coarsely equal to B.

## 6. Relative closedness as a restricted Dense scheme

Here is a way to ask the closure question using only M. Fix a
pointwise convergent array b in M with limit B. These B are exactly
the members of N, by [note 19, §1](Limits.md). The displayed test below
uses only b, and each individual inequality examines finitely many
bits of a stage bₜ.

Use the last-marker format of [note 17, §1](Density.md). A stream
begins with k zeros and a 1. Parse pairs after the tag, numbered from
0. Require a last pair 11 at position i, followed only by 00 and 01.
The second bits after it constitute X. Earlier pairs are unrestricted.
In addition require

    ∀ n ≥ i+1 ∀ s ∃ t ≥ s   ρₙ(X △ bₜ) ≤ 2⁻ᵏ⁻².

Each finite prefix of bₜ eventually agrees with B. Thus the inequality
with B holds for every n ≥ i+1. Conversely those inequalities suffice
for the displayed test. Requiring a valid parse is Σ⁰₂. Requiring the
test at every valid parse is Π⁰₂ because a malformed proposed parse
has a finite violation. Their conjunction has both Σ⁰₃ and Π⁰₃
presentations, with parameter b. These counts concern the class,
under the given convergence assumption.

**Equivalence.** S(M) is closed in S(N) exactly when for every such b,
if the resulting class meets every cylinder in M then M contains a
dense sequence of its members.

First, density of the class in M means exactly that B is approximable
arbitrarily closely from M. For one direction use streams in each tag.
For the other direction extend any prefix by completing a tag and
possibly an unfinished pair. Choose X with distance strictly below
the requested bound. Place a fresh marker sufficiently late that the
inequalities hold thereafter, then encode X.

Suppose the stated Dense implication holds. Given an approximable B,
let Z in M code a dense sequence for this class. Find the first column
in each tag. Its last marker position is computable in Z′, so the
decoded Xₖ are individually Z-computable with a sequence of indices
computable in Z′. The argument 4 ⇒ 3 of §4 applied to this particular
family yields D in M stabilizing by whole columns. The diagonal P
of §5 has δ(P[k],B) ≤ 2⁻ᵏ⁻². Consequently it is fast and has a limit in
M by §5. This limit is a coarse description of B. This direction needs
no prior HIGH assumption.

Conversely assume relative closedness, and hence HIGH by §2. If the
class is dense, choose a coarse description X in M. By arithmetic
comprehension in N find a function h in N giving thresholds h(k) ≥ 1
beyond which the prefix inequalities for X and B always hold.
Approximate h(k) by g(k,j) in M converging pointwise as j increases.
Produce one output for each starting prefix, completing the tag and
any dangling pair as before. Write 11 at the first free pair j₀.
On later pairs j write 11 if j ≤ g(k,j) or g(k,j) differs from
g(k,j−1). Otherwise continue the encoding of X, restarting it at bit
0 after every marker. There are finitely many markers. After the last
one at i the guess is constant at h(k), and i+1 > h(k), since otherwise
another marker would be required. This gives a dense sequence in M.
HIGH was used here to obtain all thresholds at once from global
closedness.

In particular, either Σ⁰₃ Dense or Π⁰₃ Dense implies relative closedness.
The equivalence above is only for this restricted family of experiments.

## 7. What changes from the classical theorem?

[HJS, Theorem 3.14](https://www.math.uchicago.edu/~drh/Papers/Papers/metric.pdf#page=15)
characterizes closedness in the full density space for ideals by
jump-cofinality and an upper bound for every countable subset. When
N is the full collection of reals, jump-cofinality holds by the very
definition of N, as does HIGH. Every countable subset of M can then be
enumerated in N and the result above reduces to their criterion.

For general M we have restricted the sequence codes, kept track of
indices and separated the marked choice step. Relative closedness in
S(N) is still weaker than closedness in the full external space in
examples such as countable M = N closed under jump. By [HJS, Corollary
3.12](https://www.math.uchicago.edu/~drh/Papers/Papers/metric.pdf#page=14)
no nonempty countable ideal gives an externally closed subspace of the
full density space.

These are ω-model comparisons. The finite joins in §3 and jump arguments
in §4 make no claim about nonstandard models of RCA₀. The dyadic coding,
index recovery and comparison of the two code domains adapt the cited
methods. Priority for the two-level statement is not asserted.

[Metric.lean](Metric.lean) checks the dyadic majority calculation,
stabilization of whole copies from global count bounds, recovery from
a stable copy, the diagonal finite-error step, eventual success of the
fast block tests and a dyadic prefix estimate. It also checks the cofinal
test on stabilizing predicates and the late-marker rule from §6.
The file assumes the bound relating local to global counts and the
eventual pair tests where indicated. The constructions of the actual
sets Rₖ, the oracle computations and the model comparisons are paper
arguments.
