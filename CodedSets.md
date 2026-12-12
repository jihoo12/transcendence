# Which sets can an observer world form?

Research note 11 · [World extension axiom](Worlds.md) · [Index](INDEX.md)

**Finding.** The least β-model of world extension gives a transitive
universe of hereditarily countable sets. It has bounded separation.
It fails an explicit instance of bounded collection, so one cannot claim
Kripke–Platek set theory for this interpretation. The missing collection
instance is exactly the one that would collect arbitrarily long finite
hyperjump histories into one set.

This is a semantic construction in ordinary mathematics. It concerns a
particular interpretation of the axioms, not a proof that no alternative
interpretation of KP exists. For background on coding countable sets by
trees see [Simpson, Set theoretic aspects of ATR₀](https://sgslogic.net/t20/papers/ATR0set.pdf).

## 1. Universe of decoded graphs

Let S be a β-model of Π¹₁-CA₀. Concretely the numbers are standard, and
the available reals form a Turing ideal closed under hyperarithmetic
reducibility and the hyperjump H. Path existence is correct for trees
whose codes belong to S. Take H(A) to be the set of indices of well-founded
trees in a fixed uniformly A-decidable family on finite sequences of
naturals, complete for Π¹₁(A). Use a primitive recursive oracle family
with uniform indices for subtrees and parameter substitution.

A code in S consists of a countable directed graph on natural-number
labels, a domain and a root. Edges point from a set to its members. Require
no infinite descending path. In the ambient metatheory interpret each
node v by well-founded recursion as

    val(v) = {val(w) | v has an edge to w}.

Let V(S) contain all possible root values. Distinct nodes may have equal
values. Re-rooting at a child shows transitivity. Correctness of path
existence ensures that the internal test for well-foundedness of a graph
does not admit spurious ill-founded codes.

**Equality.** Two nodes have the same value precisely when there is a
bisimulation relating them: each child on either side has a related child
on the other. Equality of values supplies such a relation externally.
Conversely induction on the first node proves equality for every related
pair. Existence of a bisimulation is a Σ¹₁ question in the graph codes.
It is absolute for S, and the simultaneous equality table belongs to S
by comprehension. This handles duplicate nodes. No assumption that
syntactic identity tests equality is used.

**Reals.** The subsets of ω belonging to V(S) are exactly S. A real in
S gives a graph with edges to the corresponding finite von Neumann
ordinals. Conversely compare the children of any code for a real with
the standard codes for all finite ordinals. The equality table and
arithmetic comprehension recover that real in S. This works uniformly
for all real-valued nodes of a given graph once the equality table is
available.

## 2. Positive set axioms and the first obstruction

The following statements hold in V(S).

* Extensionality and set induction hold by transitivity and external
  well-foundedness. Empty set and infinity have computable presentations.
* Pairing uses a fresh root over disjoint copies. Union connects a fresh
  root to the grandchildren of the old one. Transitive closure uses all
  nodes reachable by nonempty finite paths.
* For bounded separation, place the parameter graphs in one disjoint
  union. Atomic membership is equality to a child. Bounded quantifiers
  become number quantifiers over children. Each fixed bounded formula
  therefore has a truth table in S. Keep just the desired root edges.
* Each nonempty set admits a surjection from ω in V(S). Enumerate its
  child labels with repeats, using a fixed child for padding, and form
  the ordered-pair graph. Duplicates of values cause no problem.
* Arithmetic comprehension for reals holds, as does Π¹₁ comprehension
  for the two-sorted structure of numbers and reals. Quantification over
  reals can be expressed by the formula “x is a subset of ω” without a
  power set object.

There is no power set of ω in V(S). If a set of all its reals existed,
the surjection above would enumerate them. Bounded separation on ω with
that function as a parameter would form the omitted diagonal real.
In particular the interpretation does not satisfy ZFC.

## 3. A bounded verifier for a hyperjump

A key distinction is that a set-theoretic certificate may contain actual
ordinals. We do not pretend that testing a real code for a well-order is
an arithmetic computation.

Use the fixed parameters ω, Add and Mul. The last two are the graphs of
ordinary addition and multiplication on ω, represented as sets of ordered
triples. Both have computable presentations by attaching a node for each
true triple of finite ordinals to a fresh root. In particular these sets
are in V(S). Merely restricting variables to ω in the membership language
would supply the ordering of the integers without their arithmetic.

Write Step(A,Y,c) with those parameters suppressed. A and Y are subsets
of ω and c is a function on ω.
For each tree index e the entry c(e) has one of these forms:

* If e belongs to Y, it supplies an ordinal and a function from all nodes
  of the e-th tree relative to A into that ordinal, strictly decreasing
  on each child edge.
* Otherwise it supplies a function from ω to ω all of whose initial
  segments belong to that tree.

All finite strings and computations are coded by naturals. Quantifiers
about them are bounded by ω. The arithmetic formulas for finite strings,
oracle computations and indexing use Add and Mul. Each table lookup is
a bounded search in the supplied graph with a bounded test for the
Kuratowski triple. Entries of any finite tuple can be reached by bounded
membership chains of fixed length. Quantifiers about graph entries and ordinal
values are bounded by the supplied sets and their members. For example
an ordinal is checked by transitivity and transitivity of every member
in our well-founded universe. Functions and ordered pairs can be checked
with bounded formulas using the usual Kuratowski coding. There is no
unbounded search for a ranking inside Step.

The two kinds of certificate are mutually exclusive by external
well-foundedness. Thus any verified Y is exactly H(A).

**Witnesses exist in V(S).** For a well-founded tree use the
Kleene–Brouwer order on its nodes, with proper extensions smaller than
their prefixes and siblings ordered by the ordinary order on naturals.
It is a well-order: an infinite descent stabilizes successive coordinates
after passing to tails and would give a path. Use its order type as the
ordinal and the initial segment at each node as its value. A graph for
these ordinals is obtained by drawing edges to all strictly earlier
nodes and adding a root. No numerical computation of ordinal types is
needed. For an ill-founded tree, repeatedly choose the least child with
an ill-founded subtree by querying H(A). The resulting path is uniform
in A and H(A). Combining all components and the coding of pairs and
functions gives one well-founded graph recursive in A ⊕ H(A). A descending
path through it would eventually be confined to one well-founded component.
Hence a code for c belongs to S.

## 4. One instance of collection measures the missing limit

Keep ω, Add and Mul as parameters in the collection instance. Let
Hist(A,n,w) be the bounded formula saying that w supplies a finite
sequence Y₀,…,Yₙ starting at A and the n certificates for Step between
successive entries. Include the sequences in w, so that all quantifiers
apart from the outer witness are bounded. For each natural n such a w
exists by §3 and finite closure. Write

    H^ω(A) = ⊕_{n in ω} Hⁿ(A),       H⁰(A) = A.

For each A in S the following are equivalent.

1. There is a set b in V(S) containing at least one valid w for each n.
2. The single real H^ω(A) belongs to S.

**1 implies 2.** Work with one graph code for b. Its equality table and
the bounded truth test for Hist are available in S. For each n take the
least child label for a valid history. Read its last real uniformly by
the natural-number comparison test of §1. Arithmetic comprehension now
forms the join. This uses selection of least natural labels in a given
graph, not an assumed set-theoretic choice principle.

**2 implies 1.** The single join supplies each adjacent pair of columns
uniformly. The constructions of §3 give graphs for all certificates
uniformly in that join. Attach all finite histories under one root.
Every descent chooses one finite history, so the result is well-founded.
The root is the collecting set.

Now take the minimum β-model

    S_min = {X | X ≤ₕ Hⁿ(∅) for some n}.

The join H^ω(∅) cannot belong to S_min: its (n+1)-st column is not
hyperarithmetic in its n-th column. Consequently V(S_min) satisfies

    ∀ n ∈ ω  ∃ w  Hist(∅,n,w)

but fails

    ∃ b  ∀ n ∈ ω  ∃ w ∈ b  Hist(∅,n,w).

This is an instance of Δ₀ collection with parameters ω, Add and Mul. There is no
conflict with the existence of each separate admissible universe in
[note 09](Horizon.md). The universe V(S_min) pools many different
information levels and is not itself assumed admissible.

## 5. The same limit in the language of worlds

A recorded WE chain from A is one real coding columns Bₙ and bounds bₙ
with B₀ = A, Bₙ₊₁ = Bₙ ⊕ graph(bₙ), and bₙ a valid bound for U_{Bₙ}.
In any β-model as above such a recorded chain exists iff H^ω(A) is
available. Here the exact join convention avoids nonuniform recovery
of earlier columns.

Given H^ω(A), choose the maximizing bound of [note 10](Worlds.md)
at each stage. Its construction is uniform in Bₙ ⊕ H(Bₙ). If Bₙ is
computed by a known index from column Hⁿ(A), then H(Bₙ) reduces uniformly
to Hⁿ⁺¹(A) by substituting that index into the tree predicate. A computable
transformation of indices thus constructs the next reduction. Earlier
columns can be recovered uniformly from later ones, since H(X) computes X.

Conversely suppose a recorded chain C is available. The Pass test of
note 10 computes H(Bₙ) uniformly from Bₙ₊₁′. Inductively produce indices
computing Hⁿ(A) from Bₙ′. Given such an index, the corresponding
well-foundedness test is Π¹₁ relative to Bₙ, since Bₙ′ is arithmetic in
Bₙ. Uniform tree normal form reduces it to H(Bₙ), and hence to Bₙ₊₁′.
All these procedures can use the single oracle C′. Their index
transformations are effective, so the join belongs to S. This is a
semantic equivalence for β-models, with no formal equivalence over RCA₀
asserted here.

## 6. Scope

Run [`lean Collection.lean`](Collection.lean). It verifies the abstract order argument:
each finite level and its successor belong to the finite closure, no
one member dominates every level, and a family of finite certificates
with the stated extraction property cannot have a common code there.
The graph interpretation, bounded-formula expansions, Kleene–Brouwer
coding and uniform index arguments remain paper proofs. The β-model
description is classical, as cited in [note 10](Worlds.md).
