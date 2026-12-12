# A fixed observation test for each comprehension level

Research note 35 · [Axiomatic draft 0.4](Tokens.md) · [Index](INDEX.md)

The observation scheme in note 30 applies to arbitrary formulas. Can a
single kind of experiment already give enough limiting answers for the
perfect-kernel axiom? Yes. An experiment asking for **one candidate**
passing a family of tests suffices. Allowing a fixed number of alternating
candidate choices gives a calibration at every finite projective level.

We use the finite tokens, records and access relation of note 30. Retain
F, R, E and G throughout. Replace the full scheme O by one of the
rules below. Call the resulting theories T₀,T₁,…. Each rule is one
sentence. The background induction and finite evidence schemes remain.

| Rule | Interpreted upper theory | Converse interpretation |
| --- | --- | --- |
| T₀ | ACA₀ | In ACA₀ |
| T₁ | Π¹₁-CA₀, hence WE | In Π¹₁-CA₀ |
| Tₙ for fixed n ≥ 1 | Π¹ₙ-CA₀ | In Π¹ₙ-CA₀ |
| All the rules | Z₂ | In Z₂ |

The comparisons are mutual interpretations. The stronger internal
normal-form statement in §5 also identifies the union of the rules
with O in the token language. The lower gap holds in every row.
For the standard subsystem terminology see [Simpson, §I.5](https://sgslogic.net/t20/sosoa/chapter1.pdf).
A real quantifier block here means a block in a prenex formula followed
after all such blocks by an arithmetic matrix. The number n counts
these blocks. It is a fixed external integer.

## 1. The tests

For any condition C(x) write Obs(C) for the conclusion of O, namely

    ∃A ∀d ∃s ∀t ⊇ s ∀x ∈ d  (A(x,t) ↔ C(x)).

The first rule requires, for each record P, the following observation.

    T₀       Obs(∀u ∃v P(x,u,v)).

Here and below u and v are finite tokens. To state the remaining
rules, a pattern σ gives finitely many positive and negative queries
on each of n candidate records. It is encoded by n pairs of finite
sets and one extra context r. It fits a tuple of candidates if all
its indicated bits agree. Fitting ignores r. The pattern with empty
sign sets fits every tuple at every r. A table P marks certain patterns as
errors. Define

    Pass(P,x,X₁,…,Xₙ)  iff
        ∀u ∃v ∀σ fitting (X₁,…,Xₙ)  ¬P(x,u,v,σ).

Thus for each challenge u the response v must survive every finite
inspection of the candidates. No single record of the responses v is
required.

Reserve three disjoint fields of the last candidate Z. For each token
i these fields give two records Lᵢ and Rᵢ by taking tagged sections of Z,
and one flag bit bᵢ. Define

    Honest(Z)  iff  ∀i (bᵢ ↔ Lᵢ ≼ Rᵢ).

Sections exist uniquely by E and extensionality. This is a fixed
abbreviation in the language. If access is excluded from the formulas
we wish to represent, the flag check can be omitted entirely.

For n ≥ 1 the rule requires, for every P,

    Tₙ       Obs(Q₁X₁ … QₙXₙ [ Honest(Xₙ) and Pass(P,x,X₁,…,Xₙ) ]).

The quantifiers alternate and end with ∃. T₁ has just ∃X₁. T₂ starts
with ∀X₁ followed by ∃X₂. The candidates are actual lower records.
The output of an observation is a converging family of bits.

Every positive level implies T₀. Use a table marking all patterns for
a given x,u,v precisely when the T₀ predicate P(x,u,v) fails. Candidates
are irrelevant and there is always an honest last candidate with empty
left and right sections and true flags. More generally ignore leading
candidates to get any smaller positive level.

## 2. Eliminating ordinary finite-object quantifiers

T₀ gives observations of all token formulas, with arbitrary fixed record
parameters. Bounded formulas give actual records by E. Negations and
conjunctions act pointwise on approximating records. For conjunction
take a common refinement of the two stabilization contexts. A tuple of
free tokens can always be coded as one token.

If D(x,y,t) already approximates ψ(x,y), then

    ∃y ψ(x,y)  iff  ∃y ∃s ∀t (s ⊆ t → D(x,y,t)).

For the reverse direction take a common refinement with any context
witnessing eventual falsity. The right side is the complement of a
T₀ test. Combine y,s into one challenge, and give malformed codes
an automatic successful response in the complemented test. E forms
the table by bounded checks. Thus induction on formula syntax proves
the claim. This argument keeps the application of negation outside
the approximating test. No simultaneous selection of a witness y as
a function of x has taken place.

## 3. One record of estimates for a finite decision problem

We spell out the last existential step, where a naive Skolemization
could silently assume countable choice. Fix the preceding record
parameters. After ordinary first-order prenexing, a token formula
can be written, using dummy quantifiers if needed, as

    ∀a₁ ∃b₁ … ∀aₘ ∃bₘ   θ,

with a fixed quantifier-free terminal test θ. Each reply may depend
on all earlier moves and the current challenge. For true continuations
define the reply to be the witness with least Ackermann code preserving
truth of the remaining formula. Choose a default for positions with
no winning move. This uses only token quantification. The finite-set
arithmetic in note 30 gives least codes and finite coding tables.

Use §2 to approximate the unary digits of the numerical code k of each
such reply, separately for each history and challenge. The first k
digits are 1 and digit k is 0. There are only finitely many rounds
in the fixed formula. Join their approximations by tags. A proposed
reply is certified by exhibiting its token, its code k and a context
after which this entire prefix of length k+1 is always correct in the
given approximating field. That finite prefix is enough for uniqueness.
If two distinct codes were certified at the same history, their digits
at the smaller code would disagree at a common refinement.

Now test every complete tuple of challenges. Allow one finite
certificate containing replies, their codes, and their stabilization
contexts. Check the terminal test and all the permanent prefix
conditions. A true formula has such certificates using the preceding
least-witness estimates. Conversely the uniqueness just proved ensures
that the reply to the first challenge does not depend on later
challenges. Fix it using any completion with dummy moves. Every other
completion has that same reply. Repeat on the remaining finite game.
This proves truth with exactly the original dependencies.

Only the observations of the Skolem replies are collected in a lower
record. The replies themselves need not form a lower array. This is
important for [the unique-answer example](Columns.md).

## 4. Compiling the finite test

Consider a fixed formula with n alternating nonempty record blocks
ending existentially and a token-quantified matrix. Permit access and
record equality in that matrix. We show how to obtain its observation
from Tₙ, with finite evidence E for constructing the instance.

**Packing.** Encode each block by a single candidate, with separate
data fields for its individual records. All tuples are representable
by E and all projections exist. Universal candidates can have arbitrary
junk outside their data fields. In the last existential candidate
reserve further disjoint fields for the approximations of §3 and the
honesty check. The last candidate's original variables are read from
its data fields only.

**Access.** Replace equality of records by equality at every token.
For each access atom in the fixed formula assign a distinct flag slot.
Instruct the finite checks to verify the left and right copies against
the specified data fields or fixed parameters at every token. The
honesty condition now gives the correct truth bit. A truthful slot
table exists. There are finitely many access atoms, so classical case
distinctions suffice to fix the flag values. Use E to copy the relevant
records, fill the other slots with empty sections and set the unused
flags true. This construction never needs to decide an unbounded
list of access comparisons. After the replacements §2 applies to the
token part with the flags regarded as fixed bits.

**Closed checks.** Use challenges of two kinds. The first specifies a
slot, side and token for a copy comparison. The second specifies a
complete list of challenges in §3. For the latter a response contains
the replies, code witnesses and the finite bounds from §3. Verifying
an alleged numerical code is bounded when the response includes a
transitive finite domain and the arithmetic tables described in
[note 30, §6](Tokens.md). A malformed response to a valid challenge
fails immediately. Malformed challenges can always pass.

A violation of a permanent condition has finite evidence. Use the
pattern's context r to inspect the unary prefix at any refinement of
the claimed stabilization context. Report a failure only on bits
actually supplied. A missing bit in a pattern does not signal failure.
A real violation can be displayed by choosing that refinement and
adding the finitely many relevant bits with their true signs. Conversely,
a fitting pattern that reports a violation witnesses a real error.
For θ and the copy tests the same inspection works without using r.

These checks yield a bounded table in the external parameters. The
shape of a fixed-arity tuple can be checked by bounded inspection of
its code. E therefore produces the error table P independently of
the chosen candidates. Truth of the original
formula is equivalent to the displayed condition in Tₙ. A formula ending
with a universal block is handled by complementing its negation. This
proves the claimed finite-prefix normal form.

## 5. All finite levels recover the observation scheme

Every Tₙ follows from O by substitution, expanding the unique-section
abbreviation. In the other direction a formula may mix token and record
quantifiers before prenexing. Replace each bound token variable by a
record variable coding it. For example decode a record to the least
token on which it answers yes in Ackermann order, with default 0 for
an empty record. This total map has a token-definable graph, and it is
onto by singleton records. Replace token arguments in atoms by their
unique decoded values, using token formulas for the decoding.

After this change all original quantifiers range over records, with
token formulas at the leaves. Prenex just the record quantifiers
treating the leaves as atoms. The matrix may still contain access atoms,
handled in §4. A fixed finite n now suffices. This conversion can increase
the number of record blocks. It does not commute number quantifiers
through a block of witnesses by assuming choice.

## 6. Calibration in both directions

In T₀ or above interpret upper subsets of the finite ordinals by
converging record names as in note 30. Arithmetic predicates of names
translate to token formulas. Hence T₀ gives arithmetic comprehension.
The induction axiom for each represented set follows by applying one
correct finite snapshot up to the target ordinal. Token induction in
F permits this argument. No full lower induction is assumed at finite
levels.

An upper prenex formula with n real blocks translates to a lower
formula with the same record blocks and a token matrix. Validity and
equality of names are token formulas. Restricting alternating quantifiers
by validity is harmless, since it is independent of later variables
and the domains are nonempty. By §4, Tₙ supplies observations of its
truth bits, hence an upper comprehension set. The honesty check is
unnecessary for this direction since this upper language is unmarked.

For the converse let the upper theory be ACA₀ at zero or Π¹ₙ-CA₀ at a
positive level. Use [note 23](PerfectIdeal.md) to interpret the records
by an **arithmetically** definable jump-cofinal ideal and access by
Turing reduction. The arithmetic definition, rather than just an
existential real definition, is important for preserving the block
count. In Honest, access between sections is an arithmetic comparison
of the two projected oracles. Their bits are obtained by direct queries
to the packed record, with no new real variables. Pattern fitting and
the remaining checks are arithmetic. The indicated upper comprehension
therefore provides the truth set for the test. Jump coverage gives its
lower approximation and finite maxima give simultaneous correctness,
exactly as in note 30. F, R, E and G follow from the same interpretation.

**Recovering the original upper model.** Start from an upper model
N, form its lower structure by note 23 and interpret the upper sorts
again. Internally, n maps to the token code of the finite ordinal n
by primitive recursion. This identifies the number sorts and preserves
successor, addition and multiplication. Map every valid name to the
set of numbers with eventual yes on these ordinals. Arithmetic
comprehension in N gives that set, since the definition uses only
token quantifiers with a fixed record parameter. Equality of outputs
is precisely the name equivalence. Every set of N occurs by jump
coverage and the conversion from times to contexts. The graphs of
these identifications are definable in N. Thus this composite recovers
N up to definable isomorphism, even for nonstandard numbers. It makes
no corresponding assertion about the composite starting at an
arbitrary lower structure with its own access relation.

Thus the one-candidate test T₁ already yields the upper perfect-kernel
and splitting-bound theory of [note 10](Worlds.md). This says nothing
about the lower domain possessing those sets. The gap forbids general
lower arithmetic comprehension even at the strongest level.

## 7. Scope

[Certificates.lean](Certificates.lean) checks uniqueness from a settled
unary prefix and equivalence between winning a fixed finite game and
passing all challenge lists with shared names, assuming availability
of the least-reply estimates. It uses ordinary numbers and times. The
finite-token compilation, production of the estimates, translations,
and all comparisons of theories are paper arguments. The hierarchy
uses standard logical operations and the established arithmetic
construction of note 23. Priority is not asserted for the normal form.
