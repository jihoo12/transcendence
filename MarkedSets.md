# Sets and the predicate for available reals

Research note 27 · [Two levels](TwoLevels.md) · [Index](INDEX.md)

Let (N,M) satisfy draft 0.3, with N a β-model. Thus path existence
for trees coded in N is correct. Interpret a well-founded graph coded
in N by giving each node the set of the values of its children. Let
V(N) consist of all such root values. In the membership language add
a predicate P which holds precisely of subsets of ω belonging to M.

**Result.** V(N) has full separation in this expanded language. It has
full collection for that language exactly when (N,M) has countable
choice for formulas using M. In that case the unmarked universe
satisfies ZFC without Power Set, with Collection, and every nonempty
set is enumerable. No power set of ω exists in this universe.

The unmarked correspondence is classical. See [Gitman's discussion of
second-order choice and set theory without Power Set](https://victoriagitman.github.io/publications/2018/03/21/a-model-of-second-order-arithmetic-satisfying-AC-but-not-DC.html).
Here we spell out the effect of adding the predicate in the particular
graph interpretation of [note 11](CodedSets.md).

## 1. Separation

A root value is a real precisely when all its children denote natural
numbers. For this test place the graph alongside the standard codes of
all finite ordinals. The equality table is in N by full comprehension
and the bisimulation argument of note 11. The real, when it exists, is
read by asking for each n whether a child is equal to n. Thus P can
be translated by requiring that the value be a real and that its bit
set be marked. The code of the graph itself is not tested for marking.

Translate arbitrary set quantifiers to quantifiers over well-founded
graph codes in N. Atomic equality and membership use the equality table,
and P uses the preceding test. The interpretation is independent of
the selected presentations. For any fixed formula, comprehension in
(N,M) now selects the child labels of a given root satisfying that
formula. A fresh root over those children gives separation.

## 2. Collection and countable choice

Assume upper marked countable choice. For a nonempty input set enumerate
its members with repetitions by child labels of a graph, padding with
a fixed child. Given a total relation on these members, apply countable
choice to its graph translation to obtain one array of witness graphs.
Place disjoint copies beneath a common root. A descending sequence
would eventually stay in one copy, so this graph is well-founded and
its value collects the witnesses. The empty input needs no witnesses.

Conversely, translate a total choice problem over (N,M) into V(N) by
restricting number variables to ω and real variables to subsets of ω.
Use P for marked membership and the arithmetic operations as parameters
as in note 11. The available subsets of ω in V(N) are exactly N.
Collection gives a set containing a successful real for each n. In a
graph for that set, use upper comprehension on the translated formula
to select the least successful child label for each n. Read the bits
of the selected reals by equality with the numeral codes. Their joined
array belongs to N and witnesses choice.

The remaining elementary set operations and enumerations are those
of note 11. Collection plus separation gives replacement. An enumeration
of the union of any set of nonempty sets allows selection of the first
element encountered in each member. The choices and their graph are
sets by replacement. A set of all reals, however, would be enumerable
and would omit its diagonal real. The marked predicate is a predicate
on this universe, with no requirement that its extension be a set.

## 3. Why the distinction matters

The gap array W is a set in V(N). Each column is marked. If W itself
were marked it would be a marked bound for its columns, contradicting
the gap. Even collecting all the columns into an upper set cannot
make a marked common bound exist. This explains how the optional
choice axiom in draft 0.3 can hold at the same time as the gap.

A graph with a marked code can also denote an unmarked real. Choose
a marked A for which A′ is unmarked. Such an A exists because jump
closure together with coverage would give M = N. Give a fresh root
a child denoting n for every pair (n,t) witnessing that program n
on n halts in A by step t. The child subgraphs are standard finite
ordinals. The graph is computable in A, yet its value is A′. Thus an
oracle presenting edges need not decide membership of numerals in
the decoded set.

These assertions are paper proofs. [Graphs.lean](Graphs.lean) verifies
the abstract local equality and membership arguments under a given
decoding. It does not formalize the graph universe or the schemes above.
