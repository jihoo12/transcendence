# A trace space connecting the derivative and the jump

Research note 07 · [Previous note](Jump.md) · [Index](INDEX.md)

The expression D(J(X)) mixes types. The Turing jump J takes an oracle
stream to another stream. The relative Cantor–Bendixson derivative D
removes isolated points from a space of streams. There are two distinct
ways to connect them.

* Taking the pointwise jump image fails, even on all binary streams.
* Keeping the possible *records* of the jump computation works. Given a
  closed space K presented using A′, we construct a closed space presented
  using A whose first derivative is homeomorphic to K. Each surviving
  record computes A′ as well as its point of K.

The second construction can be nested. One computably closed countable
space has a unique survivor at stage ω of degree 0^(ω), the uniform join
of all finite jumps. We give the construction and its proof below, without
a claim that the rank or degree results are new.

## 1. Testing the proposed identity

Let C be binary stream space and let J(x) record diagonal halting relative
to x. Use the relative derivative D(S) = {x in S | x is not isolated in S}
as in [note 03](Higher.md), even when S is not closed. In particular we
do not add new limit points from outside S. Write Comp for the computable
streams. Then

    D(J[C]) = J[C minus Comp].

If x is computable, a program with oracle y can halt on the first bit
where y differs from x. The zero value of its jump coordinate singles
out J(x). Conversely if finitely many jump bits isolate J(x), fix a
prefix of x witnessing all the positive halting answers. The negative
answers impose effectively closed conditions. Intersect those conditions
with that prefix cylinder. The result is the singleton {x}, since J is
injective. An effectively closed singleton in C is computable: for each
next bit, search the two child cylinders in parallel for a finite cover
by excluded cylinders. Exactly the wrong child is eventually excluded.

The inverse on the jump image is continuous, by reading coordinates for
programs that query one chosen oracle bit. Thus D(J[C]) maps continuously
onto C minus Comp, a dense proper subset of C and hence noncompact.
D(J[C]) cannot be homeomorphic to C. This also explains why identifying
oracles solely by their Turing degrees would lose relevant information.

For the jump topology see [Brattka, de Brecht and Pauly, theorem 9.1](https://arxiv.org/pdf/1002.2800#page=37).
The compact binary singleton argument is important here. It need not
apply to an arbitrary infinitely branching name space.

## 2. A construction that does work

An A-effectively closed class is specified by an A-program enumerating
forbidden finite prefixes. Let K be A′-effectively closed, with a fixed
such index. We build an A-effectively closed class T = Trace_A(K).
The notation suppresses the presentation index, which can affect the
isolated records. No jump oracle is used to enumerate violations for T.

A record has binary frames numbered n = 0,1,… . Frame 2e+1 asks whether
machine e with oracle A halts on input e. Even frames ask a fixed question
known to have answer no. Each completed frame carries one data bit x(n).
The even frames ensure arbitrarily late opportunities to stop.

| Claimed answer | Required bits | Verification |
| --- | --- | --- |
| No | 0 followed by the data bit | Keep searching for a contradictory halt forever |
| Yes, first halt at step t | 1, then t zeros, then 1, then the data bit | Simulate the machine and check every waiting bit and the delimiter |
| Yes, but no halt ever occurs | 1 followed by zeros forever | This frame never completes |

Use a fixed simulation convention starting at step 0. A premature delimiter
or a missing delimiter at a witnessed halt is a finite violation. A no
claim later contradicted is a violation even if a later frame is waiting.
A yes waiting forever is permitted. Finite evidence can never prove that
the wait should have ended in the absence of a halt.

There is one more test. Run the forbidden-prefix enumeration for K using
the *completed odd-frame answers* as a partial oracle for A′. Suspend
a computation whenever a requested bit is unavailable. Reject if an
enumerated forbidden prefix matches already completed data bits. All
checks run in parallel. In particular an unfinished frame supplies neither
a jump bit nor a data bit. An invalid stream has a finite witness detected
relative to A, so T is effectively closed relative to A.

### The derivative

Call a record live if all its frames complete. In a valid live record
every answer and every waiting duration is correct. Therefore its data
belong to K. Conversely each x in K gives exactly one live record f_A(x).
The same framing function f_A is defined on all data streams, ignoring
the K check. Its block lengths depend on A, never on x.

A valid record that stops has an unfinished yes frame for a nonhalting
question. Its prefix through that yes bit forces the entire remaining
tail to be zero. It is isolated, even if its data prefix has no extension
in K. Conversely, at any late even frame of a live record, replace the no
bit by yes and use zeros forever. This is valid. Earlier claims remain
correct and the K check has only lost information, so it cannot discover
a new violation. These different records agree with arbitrarily long
prefixes of the live record. Hence

    D(Trace_A(K)) = f_A[K]  ≅  K.

The inverse reads data bits by parsing the frames. Both directions are
continuous on the relevant spaces. Decoding needs no oracle on live
records. Encoding is computable in A′, which computes A and hence can
find actual waiting times once a positive answer is known. The odd
headers recover A′, so for each x in K

    f_A(x) ≡ₜ A′ ⊕ x.

In particular K = {000…} gives a countable closed class with just one
nonisolated point, of degree A′. Taking another derivative gives the
empty set. A purely topological copy of a convergent sequence would
not specify this degree.

### Correspondence with the Lean marker lemma

In the valid live layout, mark all header positions belonging to nonhalting
questions. Their positions are fixed independently of the data. The set
of positions is unbounded by the even frames. Each live record is zero
there. Each other valid record has a first marked one followed by zeros
forever. Cutting any live record at any marked position is allowed by
the same argument used for even frames. This verifies the hypotheses of
Trace.Layout. The marker set is used in the proof, never as a computable
test for accepting a record.

## 3. Finite iteration

Set A₀ = A and Aᵢ₊₁ = J(Aᵢ). For a desired height n, start with the
singleton {000…} at level n and build trace classes downward to level 0.
Each level uses the preceding construction with its own oracle Aᵢ.
Homeomorphisms commute with the relative derivative. After n derivatives
of the outer class just one record remains, of degree Aₙ. The following
derivative is empty. The output presentation needs only A, and the
inner program indices are compiled into it without running higher oracles.

## 4. A single space through the first limit

We now define a different class Sᵢ at every level, with no innermost
singleton. This is a direct finite-violation definition to avoid assuming
the desired infinite sequence of program indices.

At level i check the local framing rules of §2 with oracle Aᵢ. Forward
completed data as the next level's input stream, and completed odd
headers as its oracle. At deeper levels use the same rules recursively.
Run finite simulations at all finite depths with increasing time budgets.
A missing bit suspends the check using it. Flag a violation only from
available data and completed oracle bits. Each actual violation reported
uses finite information. This specifies Sᵢ as an Aᵢ-effectively closed
class uniformly in the starting oracle. In particular S₀ is computably
closed when A is computable. Each class contains the stream consisting of a
1 followed by zeros forever, since the first frame is a dummy and passes
no completed data or oracle bits to deeper levels.

For a live outer record, the input and oracle passed down are total and
the latter is precisely Aᵢ₊₁. Every finite check one level deeper is
eventually simulated. A stopped outer record is isolated as before.
Cutting a live outer record at a nonhalting header only removes information
from all deeper checks, so it remains valid. Consequently, writing fᵢ
for f with oracle Aᵢ,

    D(Sᵢ) = fᵢ[Sᵢ₊₁],
    Dⁿ(S₀) = (f₀ ∘ … ∘ fₙ₋₁)[Sₙ].

### Existence without circularity

Each fᵢ gains at least one common prefix bit: agreement on k data bits
gives agreement on at least k+1 output bits, since each frame has a
header independent of the data. Compose m successive encoders starting
at i and feed them any tail. The first m output bits are independent of
that tail, and remain unchanged when more encoders are appended. These
stable prefixes define streams pᵢ with pᵢ = fᵢ(pᵢ₊₁). They pass every
finite-depth check because each local trace has the correct answers and
timing. Therefore pᵢ belongs to Sᵢ. This argument constructs points in
the metatheory and does not grant the verifier any higher oracle.

### Uniqueness, degree and countability

Any two members of Dⁿ(S₀) agree on at least n bits by prefix gain.
The stream p₀ lies in every finite derivative. Thus

    D^ω(S₀) = ⋂ₙ Dⁿ(S₀) = {p₀},       D^(ω+1)(S₀) = ∅.

From p₀, repeatedly parse the data and odd headers to read each Aᵢ for
i ≥ 1, uniformly in i. Recover A₀ from A₁ by the one-bit query programs.
Conversely, with the join of all Aᵢ, compute the first m output bits
using m encoders and an arbitrary tail. Positive waiting times are found
by simulation, and the next oracle gives the correct header. Therefore

    p₀ ≡ₜ ⊕ᵢ Aᵢ = A^(ω).

Every other point stops at some finite depth. At that depth a finite
prefix specifies the stopped record. Each outer encoding is unique.
There are countably many such descriptions, and infinitely many different
cuts of p₀. Thus S₀ is countably infinite. The same construction can be
placed in a silent fiber using the interleaving of [note 05](Internal.md).
For computable A the interleaved S₀ is effectively closed and nowhere
dense, so the disjoint-cylinder enumeration of [note 06, §5](Jump.md)
gives a computable evaluator. At a fixed computable public stream its
silent fiber has a unique ω-stage survivor of degree 0^(ω). This product
example does not assert a computable identification with arithmetic worlds.

## 5. What has been proved

The pointwise identity fails. The trace construction supplies a right
inverse to the derivative up to homeomorphism, with a one-jump change in
the effective presentation. It does not imply that D and J are inverse
operators, that one derivative always costs exactly one jump, or that
the derivative can be computed from a negative description of a closed set
without an oracle. The ω example concerns the degree of the survivor,
not a general upper bound on the complexity of derivatives.

Run [`lean Trace.lean`](Trace.lean) with Lean 4.36.0. It proves the derivative formula
from the marker conditions, transport under a homeomorphic encoding, the
finite layer recurrence, prefix narrowing and existence and uniqueness at ω
for nonempty closed layers with the stated encoding properties. The effective
verifier, its identification with the marker and tower models, and the
Turing reductions are paper proofs. The formal development does not implement a halting oracle.

For classical background and related constructions see [Cenzer and Remmel,
Effectively Closed Sets, chapter 4](https://people.clas.ufl.edu/cenzer/files/Closed-Sets-Book-2017.pdf#page=125)
and [Brattka, de Brecht and Pauly on the jump topology](https://arxiv.org/abs/1002.2800).
