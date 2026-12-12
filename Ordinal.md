# One derivative per row of a computable well-order

Research note 08 · [Trace spaces](Trace.md) · [Index](INDEX.md)

Let L be a computable well-order of type α, with a decidable domain of
natural-number labels. We construct a countable effectively closed class
P in binary stream space such that

    D^α(P) = {p},      D^(α+1)(P) = ∅.

Here D deletes isolated points, and at limits we intersect all earlier
stages. The survivor p computes exactly the uniform jump hierarchy along
the supplied order. The computation checking finite violations uses only
the presentation of L. It has no jump oracle.

Two questions have different answers. Every computable ordinal can be
the stage of a unique last point. One effectively closed class can also
change at *every* computable ordinal, but at the Church–Kleene ordinal
it then retains a nonempty perfect kernel. No singleton can be the
derivative at that boundary. See §6 for the classical bound and sources.
No historical priority claim is made.

## 1. Specify the jump at a limit

Write i ≺ j for comparison in L. Numeric comparisons such as i ≤ b
refer only to labels. Fix a computable pairing of natural numbers.
By well-founded recursion define

    Bⱼ(⟨i,e⟩) = Hᵢ(e) if i ≺ j, and 0 otherwise,
    Hⱼ = J(Bⱼ),       H(⟨j,e⟩) = Hⱼ(e) for j in L, and 0 otherwise.

Nonlabels never count as predecessors. J is the diagonal halting set of
[note 06](Jump.md). Bⱼ is the join strictly before j. Passing j adds
one jump, since J(Bⱼ) uniformly computes Bⱼ. At a limit we have access
to all previous columns by their labels. We use this explicit hierarchy
throughout, without assuming an algorithm to translate arbitrary ordinal
notations into one another.

| Order supplied | Degree of last point |
| --- | --- |
| Empty | Computable |
| n | n-th jump |
| ω | Uniform join of all finite jumps |
| ω+1 | Jump of that join |
| ω² | Uniform hierarchy on the supplied order of pairs |
| Any computable well-order | Degree of H for that presentation |

The previous nested encoding for ω had no row beyond all finite rows.
A schedule of simultaneous rows makes a row above a limit possible.

## 2. The finite check

Each row j asks frames n = 0,1,… in sequence. Even frames ask a dummy
question whose answer is always no. Odd frame 2e+1 asks whether machine e
halts on e with the lower-row oracle Bⱼ. During verification the oracle
is partial. A query to a predecessor is available only when that odd
frame is completed there. Nonpredecessor queries immediately return 0.

At round s read one bit for each label 0 through s in numeric order.
All actions use the state at the start of the round. The blocks of
length s+1 concatenate to a binary stream. Check all of the following
rules, then update rows simultaneously.

1. Nonlabels use padding 0. For a row with a pending yes, require
   padding 0. Complete the pending frame with value 1 exactly when
   simulation through s steps witnesses a halt using available answers.
   A pending yes on a dummy question never completes.
2. For an idle row j with n completed frames put b = j+n. It may ask
   its next question exactly when **each predecessor i with numeric
   label i ≤ b has completed at least b frames**. Unvisited rows have
   zero completions. If blocked, require padding 0.
3. When allowed, read the bit as a claim. A no immediately completes
   this frame with value 0. A yes becomes pending. Never use an
   uncompleted yes as an oracle bit.
4. Recheck every past no for a contrary halting witness using s steps
   and the available lower answers. Reject on such a witness. Simulation
   encountering a missing answer suspends that check. It may be retried
   from scratch next round.

All checks at a round are finite and computable, including the scan
through b even if b exceeds s. A violation excludes an entire cylinder.
The class P of streams never rejected is effectively closed. Checking
prefixes does not require deciding whether a given order is well-founded.

## 3. Why the schedule works

Call a row live if it completes unboundedly many frames. The following
arguments refer to *valid* streams. The scheduling rule controls the
number of possible future choices, even where there are infinitely many
predecessors.

**Progress and uniqueness given live predecessors.** In a region where
all predecessors of j are live, their answers are correct by induction
on L. Each finite threshold b is eventually met, since it asks about
only finitely many lower labels. Every true halt uses finitely many
queries, and all those answers eventually arrive. A false no on a
halting question will therefore be refuted, and a true yes will be
released. The only way a row can fail to be live in this region is a
yes on a nonhalting question. Its wait is permanent. On a live row all
choices, including the schedule of releases, are forced by the lower
rows. Lower rows never consult higher ones.

**Existence.** Use H in the mathematical construction to make all claims
truthfully. Induction on the order using the progress argument shows that
each predecessor supplies only correct answers, no no-claim is refuted,
and each row is live. This constructs one point p. The preceding uniqueness
argument implies that it is the only all-live point. This use of H to
identify a point is separate from the computable verifier for the class.

**Isolation at a stall.** Let Pⱼ consist of valid streams with all rows
strictly below j live. Suppose row j stalls after m completed frames.
In Pⱼ a finite prefix through the wrong yes forces the stall, because
the lower oracle is fixed. For any higher row k and any frame n actually
asked there, the gate implies

    j ≤ k+n  ⇒  k+n ≤ m.

Thus k+n ≤ max(j,m) whether or not the antecedent holds. Only finitely
many pairs (k,n) above j can carry a claim, even across all later rounds
and higher limit rows. A finite assignment of guesses to these pairs
determines at most one run with that prefix, since all timing and padding
are deterministic. The prefix therefore leaves a finite list of streams
in Pⱼ. A longer prefix distinguishes the chosen one. This proof needs
the row label k in the bound: a bound only on the frame number could
leave infinitely many higher rows free to answer.

**Late cuts.** Let x belong to Pⱼ with j live. Choose a dummy frame of j
asked beyond any desired prefix. Change its answer from no to yes. Keep
the lower rows unchanged. Row j now waits forever. Above j, replay each
row's original sequence of guesses by *frame number*, recomputing the
timing and padding. This yields another valid stream in Pⱼ even if some
higher row had already stalled in x.

For detail, compare the two runs at each round. On each row above j the
issued guesses in the new run form a prefix of the old issued guesses,
and the completed answers form a prefix of the old completed answers.
At j the completed answers are truncated just before the dummy frame.
Below j they are unchanged. To propagate the assertion, a row with equal
completed counts can only face a weaker supply of lower answers in the
new run. If its gate opens, the original row has already issued that
frame or can issue it now. A pending yes can only be released if its
witness is also available in the old run or it has already completed
there. A row behind by at least one completion cannot get ahead in one
round. Every newly visible refutation of a no would also refute the old
run, since witnessing computations persist under extension of the
partial oracle. This proves the invariant and validity. There is no
need to predict which pending higher computations will ever finish.

## 4. The transfinite induction

For each j we have proved

    D(Pⱼ) = {x in Pⱼ | row j is live}.

Both successor and limit steps are captured by the identity

    Pⱼ = P ∩ ⋂_{i ≺ j} D(Pᵢ).

Membership on the right forces each earlier row live. Conversely a
stream with all earlier rows live belongs to every indicated derivative.
At the minimum the intersection inside P imposes no conditions. Thus
Pⱼ = D^β(P) where β is the order type strictly below j. Every one of
these stages changes strictly, witnessed by a late cut of p at j.

Intersecting the post-stages for all rows inside P leaves exactly p.
One more derivative removes it. This also covers the empty order, for
which all bits are forced padding. Every stream other than p has a least
nonlive row and is isolated in its corresponding Pⱼ. There are countably
many such rows and each has only countably many isolating prefixes.
Hence P is countable.

## 5. Degrees at every removed layer

From p, simulate the finite verifier until the requested row completes
its chosen odd frame. Every such search terminates, uniformly in the
label and frame. This computes H. Conversely H supplies the claims and
the verifier supplies the timing, so p ≡ₜ H.

More generally **each point removed at row j has degree exactly that
of Bⱼ**. All lower answers can be read uniformly from that point. For
the converse, use Bⱼ to simulate the truthful lower rows. Hardcode the
finite prefix up to the stall and the finitely many higher guesses from
§3. Continue the deterministic schedule. These constants depend on the
point. This is a Turing degree statement, not a uniform procedure to
identify the first stalled row from a stream.

For example in type ω+1 the points removed at row ω compute the entire
join of finite jumps. The sole survivor of that removal computes one
further jump. The same gate works at every limit of a supplied order.

## 6. Why the Church–Kleene boundary is different

The Church–Kleene ordinal ω₁^CK is the supremum of the order types of
computable well-orders. The scheme works for every such presentation,
including computable presentations of ε₀ and Γ₀. It does not furnish
a computable well-order of type ω₁^CK.

We use the classical Kreisel bound as stated in [Cenzer and Remmel,
Effectively Closed Sets, chapter 4, theorem 4.1.4](https://people.clas.ufl.edu/cenzer/files/Closed-Sets-Book-2017.pdf#page=127).
For any effectively closed class in binary space its derivative stabilizes
by ω₁^CK. Stabilization means equality with the *next* derivative. In
particular a singleton at that stage is impossible. For a countable
class the kernel must be empty, because a nonempty closed space with no
isolated points contains a binary splitting tree. It must already be empty
at some earlier stage: a nested family of nonempty closed subsets of compact
binary space cannot have empty intersection.

**A single class attaining the bound.** Enumerate all effectively closed
classes Qₑ by taking complements of all c.e. unions of cylinders. Form

    U = {000…} ∪ ⋃ₑ 0ᵉ1 Qₑ.

This is effectively closed by prefixing the exclusions for Qₑ. Each
tagged copy is clopen relative to U. Restriction to a clopen region
commutes with the derivative and with intersections at limits. For each
computable ordinal β a tagged copy of the order construction of type β
therefore witnesses a strict change from stage β to β+1 in U. No algorithm
for recognizing valid well-orders is required. The Kreisel bound supplies
the reverse inequality. Thus U stabilizes exactly at ω₁^CK, with a
nonempty perfect kernel (there is even a tagged copy of full binary space).
This example does not give a final point coding a join of all computable
ordinal jumps.

**Back inside the observer model.** Interleave each stream of U with
zeros in even positions. The resulting effectively closed, nowhere dense
copy is the silent hidden set for the disjoint-cylinder construction of
[note 06, §5](Jump.md). Thus a single computable evaluator on the explicit
product model has a silent fiber whose derivatives change at every
computable ordinal. This does not require an arithmetic-world coding.

## 7. Verification and limits

Run [`lean Ordinal.lean`](Ordinal.lean) with Lean 4.36.0. The proof uses a well-founded
relation and its initial segments, so no external ordinal library is
needed. It verifies the numeric gate bound, isolation from finitely many
candidates, the derivative recurrence from the isolation and cut properties,
strictness, and the singleton conclusion given existence and uniqueness
of the all-live run. The scheduling invariant itself, the degree reductions
and the Church–Kleene argument remain paper proofs.

Run `python3 ordinal_demo.py` for finite checks with decidable toy
questions on type ω²+1. Labels above zero enumerate pairs in diagonal
order, compared lexicographically, and label zero is greatest. The demo
exercises 25 single cuts, 5 double cuts and 2 deliberate violations in
bounded runs. It checks only reached frames. A delay in a finite simulation
is never classified as a permanent wait. The tests do not compute a jump.

The rank bound and the background on ranked points are classical. No
priority claim is made for the schedule or its degree profile.
