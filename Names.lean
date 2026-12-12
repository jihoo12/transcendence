import Std

namespace Names

-- Each atomic clause is evaluated with its arguments supplied.
inductive Sentence (R : Type) where
  | atom (p : Prop)
  | neg (a : Sentence R)
  | conj (a b : Sentence R)
  | num (body : Nat → Sentence R)
  | real (body : R → Sentence R)

variable {R D : Type}

def interpret (decode : D → R) : Sentence R → Prop
  | .atom p => p
  | .neg a => ¬ interpret decode a
  | .conj a b => interpret decode a ∧ interpret decode b
  | .num body => ∃ n, interpret decode (body n)
  | .real body => ∃ d, interpret decode (body (decode d))

theorem rename (decode : D → R) (onto : ∀ x, ∃ d, decode d = x)
    (a : Sentence R) :
    interpret decode a ↔ interpret id a := by
  induction a with
  | atom => rfl
  | neg a ih => exact not_congr ih
  | conj a b ih jh => exact and_congr ih jh
  | num f ih => exact exists_congr ih
  | real f ih =>
    constructor
    · rintro ⟨d,h⟩
      exact ⟨decode d,(ih _).mp h⟩
    · rintro ⟨x,h⟩
      obtain ⟨d,rfl⟩ := onto x
      exact ⟨d,(ih _).mpr h⟩

-- The least-index graph is described by a single predicate.
def first (p : Nat → Prop) (i : Nat) := p i ∧ ∀ j, j < i → ¬ p j

theorem least (p : Nat → Prop) (h : ∃ i, p i) : ∃ i, first p i := by
  obtain ⟨i,t⟩ := h
  suffices ∀ n, p n → ∃ k, first p k from this i t
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases e : ∃ j, j < n ∧ p j
    · obtain ⟨j,l,v⟩ := e
      exact ih j l v
    · exact ⟨n,hn,fun j l v => e ⟨j,l,v⟩⟩

theorem unique (p : Nat → Prop) {i j : Nat} (hi : first p i) (hj : first p j) :
    i = j := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun h => hi.2 _ h hj.1)
  · exact Nat.le_of_not_gt (fun h => hj.2 _ h hi.1)

-- A totalized enumeration is permitted. 'ok' records valid indices.
structure Oracles (R : Type) where
  below : R → R → Prop
  ok : R → Nat → Prop
  out : R → Nat → R
  index : ∀ x b, below x b → ∃ i, ok b i ∧ out b i = x
  sound : ∀ b i, ok b i → below (out b i) b
  lifted : R → (Nat → R) → Prop
  graphAtJump : R → (Nat → Nat → Prop) → Prop
  assemble : ∀ b c (f : Nat → Nat), (∀ n, ok b (f n)) →
    graphAtJump c (fun n i => f n = i) →
    ∃ z, below b z ∧ lifted z (fun n => out b (f n))

def eligible (o : Oracles R) (b : R) (p : Nat → R → Prop) (n i : Nat) :=
  o.ok b i ∧ p n (o.out b i)

theorem bounded (o : Oracles R) (b : R) (p : Nat → R → Prop)
    (total : ∀ n, ∃ x, o.below x b ∧ p n x)
    (trans : ∀ x y z, o.below x y → o.below y z → o.below x z)
    (liftGraph : ∃ c, o.graphAtJump c (fun n i => first (eligible o b p n) i)) :
    ∃ z w, o.lifted z w ∧ ∀ n, o.below (w n) z ∧ p n (w n) := by
  have ex : ∀ n, ∃ i, first (eligible o b p n) i := by
    intro n
    apply least
    obtain ⟨x,hx,hp⟩ := total n
    obtain ⟨i,ok,e⟩ := o.index x b hx
    exact ⟨i,ok,e.symm ▸ hp⟩
  let f := fun n => Classical.choose (ex n)
  have hf : ∀ n, first (eligible o b p n) (f n) :=
    fun n => Classical.choose_spec (ex n)
  have graph : ∀ n i, f n = i ↔ first (eligible o b p n) i := by
    intro n i
    constructor
    · intro eq
      exact eq ▸ hf n
    · exact unique _ (hf n)
  obtain ⟨c,hc⟩ := liftGraph
  have eq : (fun n i => f n = i) = (fun n i => first (eligible o b p n) i) :=
    funext fun n => funext fun i => propext (graph n i)
  rw [← eq] at hc
  obtain ⟨z,hz,hw⟩ := o.assemble b c f (fun n => (hf n).1.1) hc
  exact ⟨z,_,hw,fun n => ⟨trans _ _ _ (o.sound _ _ (hf n).1.1) hz,(hf n).1.2⟩⟩

end Names
