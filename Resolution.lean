import Std

namespace Resolution

abbrev Stream := Nat → Bool
abbrev Matrix := Nat → Nat → Bool

def Limit (a : Matrix) (x : Stream) : Prop :=
  ∀ i, ∃ s, ∀ t, s ≤ t → a i t = x i

def Prefix (a : Matrix) (x : Stream) : Prop :=
  ∀ k, ∃ s, ∀ t, s ≤ t → ∀ i, i < k → a i t = x i

theorem finiteResolution (a : Matrix) (x : Stream) :
    Limit a x ↔ Prefix a x := by
  constructor
  · intro h k
    induction k with
    | zero => exact ⟨0,fun _ _ i hi => False.elim (Nat.not_lt_zero i hi)⟩
    | succ k ih =>
      obtain ⟨s,f⟩ := ih
      obtain ⟨u,g⟩ := h k
      refine ⟨max s u,?_⟩
      intro t ht i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact g _ (Nat.le_trans (Nat.le_max_right _ _) ht)
      · exact f _ (Nat.le_trans (Nat.le_max_left _ _) ht) _ lt
  · intro h i
    obtain ⟨s,f⟩ := h (i+1)
    exact ⟨s,fun t ht => f _ ht i (Nat.lt_succ_self i)⟩

theorem unique {a : Matrix} {x y : Stream} (l : Limit a x) (r : Limit a y) :
    x = y := by
  funext i
  obtain ⟨s,h⟩ := l i
  obtain ⟨u,k⟩ := r i
  exact (h (max s u) (Nat.le_max_left _ _)).symm.trans
    (k _ (Nat.le_max_right _ _))

def constantName (x : Stream) : Matrix := fun i _ => x i

theorem represents (x : Stream) : Limit (constantName x) x :=
  fun _ => ⟨0,fun _ _ => rfl⟩

-- Abstract number domain. No induction on arbitrary predicates is assumed.
structure SnapshotDomain (D B : Type) where
  read : B → D → Bool
  start : D
  next : D → D
  le : D → D → Prop
  initial : ∀ m, le start m
  self : ∀ m, le m m
  -- Bounded propagation for one decidable snapshot.
  propagate : ∀ (b : B) (m : D), read b start = true →
    (∀ i, le i m → le (next i) m → read b i = true → read b (next i) = true) →
    read b m = true

variable {D B : Type} (d : SnapshotDomain D B)

theorem transfer (p : D → Prop)
    (snap : ∀ m, ∃ b : B, ∀ i, d.le i m → (d.read b i = true ↔ p i))
    (base : p d.start) (step : ∀ i, p i → p (d.next i)) (m : D) :
    p m := by
  obtain ⟨b,h⟩ := snap m
  apply (h m (d.self _)).mp
  apply d.propagate b m ((h _ (d.initial _)).mpr base)
  intro i il jl hi
  exact (h _ jl).mpr (step _ ((h _ il).mp hi))

end Resolution
