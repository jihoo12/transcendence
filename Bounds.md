# What every valid bound computes

Research note 12 · [World extension axiom](Worlds.md) · [Index](INDEX.md)

Fix A and the universal binary tree U_A of note 10. Work in the full
standard universe. Let Ext(A) consist of B = A ⊕ graph(b) for all valid
bounds b for U_A. All extensions preserve A. Calling a world stronger
requires specifying the comparison relation.

## 1. Exact intersection of the information in all extensions

For every real X,

    (for all B in Ext(A), X ≤ₜ B)   ⇔   X ≤ₕ A.

Here ≤ₕ means hyperarithmetic reducibility. One direction even gives
a single Turing procedure for X on all such B, once a pair of definitions
of X is supplied.

**Lower inclusion.** If X is hyperarithmetic in A then X and its complement
are both analytic relative to A. Fix two uniform families of A-computable
trees on natural numbers, representing these two predicates by existence
of a path. For each n, exactly one of the corresponding tagged binary
components in U_A has a live root, by the coding in note 10. Given a
bound b, search for a failed finite bounded diagram on both tags, in
parallel. On the dead side some finite height fails. On the live side
all heights succeed. The first failure identifies the other side as the
correct answer. Thus X is computable from B. No jump is needed for this
two-sided test.

**Upper inclusion.** Choose any one valid bound b₀. Every larger strictly
increasing function is also valid. Given any g dominating b₀ pointwise,
replace it by

    h(n) = n + 1 + max {g(i) | i ≤ n}.

Then h is a valid bound and is computable from g. If X is computed by
every extension, it follows that X ≤ₜ A ⊕ g for every such g. The
relativized computable-encodability theorem of Solovay, Groszek and Slaman
implies X ≤ₕ A. Equivalently, every infinite set has an infinite subset
whose increasing enumeration dominates b₀, so X is encodable relative to A.
The unrelativized theorem is stated in [Cholak and Patey, theorem 2.4](https://academicweb.nd.edu/~cholak/papers/thin2.pdf#page=6).
Here all the computations and the encodability conclusion are relative
to the same fixed A. Finite changes to a dominating function do not change
its degree, so eventual versus pointwise domination makes no difference.

## 2. Least bound, least degree and least hyperdegree

* There is a pointwise least bound. At each n take the maximum of the
  least split lengths of the finitely many live nodes of length n,
  with default n+1. Raise it only as needed to exceed the previous
  bound. Any bound must dominate this function by induction, since
  endpoints of any valid witness are live. The whole set of live nodes
  witnesses validity of the resulting bound.
* There is **no least Turing degree** of extensions. A least extension B
  would be computable from every extension, hence hyperarithmetic in A
  by §1. Yet H(A) ≤ₜ B′ by note 10, which would make the hyperjump
  hyperarithmetic in A, a contradiction. In particular for every proposed
  B there exists another extension that does not compute B.
* There **is** a least hyperdegree, that of H(A). Each B computes H(A)
  using at most B′. Conversely, the pointwise least bound is computable
  in A ⊕ H(A) from the live set, and H(A) computes A. Hence the extension
  from the least bound has precisely the hyperdegree of H(A).

The order on integer values of functions and the order on computational
abilities yield different answers to “least.” This distinction matters
when interpreting the extension axiom as a rule for choosing a next world.

## 3. A sharp limit to direct recovery

Some B in Ext(A) fails to compute H(A), by §1 applied to X = H(A).
Nevertheless H(A) is c.e. relative to every B: search for finite failure
on the relevant tags for well-foundedness. Thus the one-jump upper bound
in note 10 cannot in general be replaced by direct computation. Other
extensions can compute H(A) directly: increase a valid bound recursively
to encode successive bits of H(A) in its parity. This does not yield a
uniform decoder for arbitrary valid bounds.

The proof uses the standard external meaning of well-foundedness. No
relativized encodability theorem has been proved in Lean here. The
finite-failure part is the result checked in Split.lean. The next
structural issue is how the picture changes if a world must provide
actual chosen splitting witnesses instead of a numerical bound.
