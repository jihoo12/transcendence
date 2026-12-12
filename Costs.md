# How much revision does a diagonal need?

Research note 34 · [Permuting the rows](Permutations.md) · [Index](INDEX.md)

Fix a real B, use standard natural numbers, and take direct access to mean
Turing reducibility to B. We keep one list of all accessible records
throughout. Reordering its rows with different restrictions gives three
distinct sets of possible anti-diagonals.

| Rule for choosing an order | Exactly the attainable D |
| --- | --- |
| One B-computable permutation | The complement of D is B-c.e. and one-one complete among B-c.e. sets |
| B-computable successive permutations with a B-computable revision bound at each position | D is ω-c.e. relative to B and D ≰ₜ B |
| B-computable successive permutations with pointwise stabilization | D ≤ₜ B′ and D ≰ₜ B |

Here a set is B-c.e. if it can be enumerated using B. An ω-c.e. set
relative to B admits a total B-computable binary approximation with a
B-computable bound on the number of changes at each input. The bound may
depend on the input. For this terminology see [Downey and Greenberg,
§1](https://homepages.ecs.vuw.ac.nz/~downey/publications/bsl_big.pdf#page=3).
The first two answers depend on the specified presentation of the list.

## 1. The table and the order

Use an ordinary oracle programming system with effective compilation of
integer parameters and injective padding by unused instructions. Put
Kᴮ = {e : program e in B halts on e}, so B′ = Kᴮ. Identify sets with
their characteristic streams. Define

    W(e,n) = 1  iff  all runs of e in B on 0,…,n halt with binary
                     outputs and the output on n is 1.

Let Wₛ use the same test within s steps. This is a uniformly B-computable
approximation increasing at each bit. Every total binary program occurs
with its actual outputs. If a program first fails to give a binary answer
at m, its row has zeros from m onward. Thus every row is individually
B-computable, though the cutoff need not be found uniformly. Every
B-computable stream occurs, with repetitions. In particular we have
computably specified, pairwise distinct indices for arbitrarily many
constant-zero and constant-one programs.

A permutation π assigns old row π(n) to position n. The anti-diagonal is

    D(n) = 1 − W(π(n),n).

In the revisable versions we require a uniformly B-computable sequence
of permutations πₛ converging at every n to a **bijection** π. Pointwise
stabilization by itself would only guarantee an injection. The bound in
the second row counts stages with πₛ₊₁(n) ≠ πₛ(n), counting changes of
the integer itself. We impose no bound on changes of the inverse.
The observed table at stage s is Wₛ(πₛ(n),i) at row n, column i. Its
limit is W(π(n),i). Every final row is used once, including each separate
copy of a repeated row. The two revisable results still hold if every
πₛ must fix all positions at least s.

Since π is onto, D disagrees with every row and is never computable
from B. This observation applies in all three cases.

## 2. A single computable order

Write C for the complement of D. If π is B-computable, C is B-c.e.
by the finite positive test for W. For each q choose an index f(q)
for a program which waits for q to enter Kᴮ and then returns 1 on every
input. Use padding to make f injective. Its entire row is constant at
the truth bit of q ∈ Kᴮ. Hence

    q ∈ Kᴮ  iff  π⁻¹(f(q)) ∈ C.

The inverse is B-computable by search. Thus Kᴮ reduces to C by a total
injective B-computable map. This suffices for one-one completeness,
since every B-c.e. set reduces to Kᴮ by compiling a waiting program
with padding.

Conversely let C be B-c.e. and let h be a total B-computable injection
with q ∈ Kᴮ iff h(q) ∈ C. Build a finite matching between positions n
and rows e, requiring W(e,n) = C(n) for each assigned pair.

* At alternating steps take the least unused position n. Choose an
  unused padded program e which waits for n to enter C and then outputs
  1 on every input. Its row meets the requirement at n.
* At the other steps take the least unused row e. Compile a program
  which, on input x, computes h(x) using B and waits for the positive
  test W(e,h(x)) = 1, halting just when that test succeeds. Choose a
  padded index q of this program with n = h(q) still unused. Since h
  is injective, only finitely many indices are disallowed. Running this
  program on its own index gives

      C(h(q)) = 1  iff  q ∈ Kᴮ  iff  W(e,h(q)) = 1.

  Match e to n. No decision about whether the waiting program halts is
  needed to make the assignment.

The union is a bijection and the matching can be computed from B by
waiting for each requested position to be assigned. The complement
of C is its anti-diagonal. This is a matching argument related to
[Myhill's classical completeness theorem, Miller §14](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf#page=33).
Here the match must also respect the chosen row's bit at the assigned
position.

## 3. A stabilizing order

For necessity, the displayed stage tables give a B-computable
approximation to D, so D ≤ₜ B′. For sufficiency take any D ≤ₜ B′ with
D ≰ₜ B and choose a B-computable approximation Dₛ by the
[limit lemma](Limits.md). For the true order assign to n the least
unused e with W(e,n) ≠ D(n). The infinite-tableau matching method is
due to [Brlek, Mendès France, Robson and Rubey, §6, Theorem 11](https://arxiv.org/pdf/math/0308081#page=10).
We apply it to the complemented target.

Every position can be filled by the padded constant programs. For
surjectivity, any row left unused forever disagrees with D infinitely
often, since agreement except for finitely many bits would make D
computable from B. At each disagreement only a smaller unused row
could have prevented the selection of this row. There are only finitely
many smaller indices and none can be used twice.

At stage s, run the greedy construction on positions and rows below s,
using Wₛ and Dₛ. When there is no eligible unused row, assign the least
unused row anyway. Extend by the identity outside this square. Every
stage is an actual permutation. For a fixed initial segment of the true
assignment, take s larger than all its positions and selected indices,
and late enough that all bits used in the finitely many searches have
settled. The stage construction now makes precisely those assignments
by induction through the segment. Thus its limit is the required order.
This proves the third row of the table.

## 4. Bounding revisions

Suppose πₛ(n) changes at most k(n) times. Along each of the at most
k(n)+1 stretches of constant assignment the monotone Wₛ changes at most
once at that cell. Allow one more change at each switch. The total
number of changes of the anti-diagonal bit is at most 2k(n)+1.

Conversely suppose Dₛ changes at input i at most b(i) times, with b
B-computable. Use exactly the finite permutations of §3. For a position
m choose g(m) at least as large as the indices of m+1 padded programs
of each constant type. Take a B-computable stage s₀(m) larger than both
m and g(m) at which all those constant-one programs have visibly
returned 1 on every input through m. Such a stage can be found by
simulation. The zero programs have Wₛ bit 0 even before they halt.

From that stage onward, at every position i ≤ m at least one padded
program of either type is still unused at the moment i is assigned.
Consequently the entire assignment through m depends only on Dₛ
through m and on the rectangle of Wₛ with e ≤ g(m) and i ≤ m.
No fallback or larger index can intervene. Each cell of this rectangle
changes at most once. A bound for the changes of πₛ(m) is therefore

    s₀(m) + ∑_{i≤m} b(i) + (m+1)(g(m)+1).

This argument also covers a presentation in which a decidable reserved
set of constant programs has its correct bits displayed from stage zero.
There one can simply take s₀(m) = 1 + max(m,g(m)). Padding is used for
a known finite supply of constant rows and fresh indices, with ordinary
finite-time tests sufficient throughout.

## 5. Strictness

Kᴮ itself belongs to the second class by its one-change approximation.
It cannot belong to the first, since its complement is not B-c.e.

For the second separation enumerate all pairs (fₑ,bₑ) of partial
B-computable procedures, a proposed binary approximation and a proposed
numerical bound. Construct H(e) using B′. If bₑ(e) is undefined or
fₑ(e,0) fails to give a bit, use 0. Otherwise start at stage 0 with
that bit, and at most bₑ(e) times ask whether some later stage gives
a convergent opposite bit. This is a B-c.e. search question. Stop if
the answer is no, and if yes find such a later stage and adopt its bit.
Return the complement of the final adopted bit.

For a valid pair each move consumes at least one actual change in
disjoint successive time intervals. Upon stopping, even if the budget
was exhausted, the currently held bit is therefore the limit. So H
differs at e from every valid bounded approximation at its own index.
H ≤ₜ B′ and H is not ω-c.e. relative to B. It is in particular not
B-computable. Section 3 now realizes H as an anti-diagonal.

These are paper proofs for Turing access and the explicit truncated
list. The exact resource classifications are not asserted for arbitrary
preorders or other presentations of the same countable set of streams.
