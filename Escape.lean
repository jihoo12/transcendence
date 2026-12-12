import Std

namespace Escape

-- Avoid the entries scheduled at each column.
theorem escape {I J Y : Type} (row : I → J → Y) (d : J → Y)
    (scheduled : I → J → Prop) (hit : ∀ i, ∃ j, scheduled i j)
    (avoid : ∀ i j, scheduled i j → d j ≠ row i j) :
    ∀ i, d ≠ row i := by
  intro i eq
  obtain ⟨j, h⟩ := hit i
  exact avoid i j h (congrFun eq j)

theorem cantor {I : Type} (row : I → I → Prop) :
    ∃ d, ∀ i, d ≠ row i := by
  refine ⟨fun j => ¬row j j, escape row _ Eq (fun i => ⟨i,rfl⟩) ?_⟩
  intro i j h
  subst j
  intro e
  have hn : ¬row i i := fun p => (Eq.mp e.symm p) p
  exact hn (Eq.mp e hn)

def peak (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (peak f n) (f (n+1))

theorem bound (f : Nat → Nat) {i n : Nat} (h : i ≤ n) : f i ≤ peak f n := by
  induction n with
  | zero => have : i = 0 := by omega
            subst i
            exact Nat.le_refl _
  | succ n ih =>
    rw [peak]
    by_cases e : i = n+1
    · subst i
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem dominate (row : Nat → Nat → Nat) :
    ∃ d : Nat → Nat, (∀ i j, i ≤ j → row i j < d j) ∧ ∀ i, d ≠ row i := by
  let d := fun j => peak (fun i => row i j) j + 1
  have h : ∀ i j, i ≤ j → row i j < d j :=
    fun i j hij => Nat.lt_succ_of_le (bound (fun k => row k j) hij)
  exact ⟨d, h, escape row d (· ≤ ·) (fun i => ⟨i,Nat.le_refl i⟩)
    (fun i j hij => (Nat.ne_of_lt (h i j hij)).symm)⟩

-- An abstract proof race. The arithmetic construction of r is external.
theorem race {I S : Type} (claim : I → S → Bool → Nat → Prop)
    (r : S)
    (consistent : ∀ i b s t, claim i r b s → ¬claim i r (!b) t)
    (reverseFirst : ∀ i b s, claim i r b s →
      (∀ j c t, claim j r c t → s ≤ t) → ∃ u, claim i r (!b) u) :
    ∀ i b s, ¬claim i r b s := by
  suffices aux : ∀ s i b, ¬claim i r b s from fun i b s => aux s i b
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro i b h
    obtain ⟨u,hu⟩ := reverseFirst i b s h (by
      intro j c t ht
      exact Nat.le_of_not_gt (fun lt => ih t lt j c ht))
    exact consistent i b s u h hu

-- A new bit that splits every finite cylinder splits every infinite
-- assignment, provided realizability is compact in these coordinates.
theorem residual {X : Type} (p : Nat → X → Bool) (q : X → Bool)
    (compact : ∀ (a : Nat → Bool) (b : Bool),
      (∀ n : Nat, ∃ x, q x = b ∧ ∀ i < n, p i x = a i) →
      ∃ x, q x = b ∧ ∀ i, p i x = a i)
    (split : ∀ (n : Nat) (a : Nat → Bool) (b : Bool),
      ∃ x, q x = b ∧ ∀ i < n, p i x = a i) :
    ∀ (a : Nat → Bool) b, ∃ x, q x = b ∧ ∀ i, p i x = a i :=
  fun a b => compact a b (fun n => split n a b)

end Escape

namespace Escape

def parity : List Bool → Bool
  | [] => false
  | b :: xs => b ^^ parity xs

-- Fix the entire visible prefix and suffix. The missing bit is unique.
theorem fill (pre post : List Bool) (goal : Bool) :
    ∃ bit, parity (pre ++ bit :: post) = goal ∧
      ∀ other, parity (pre ++ other :: post) = goal → other = bit := by
  induction pre generalizing goal with
  | nil =>
    refine ⟨goal ^^ parity post, ?_, ?_⟩
    · simp [parity]
    · intro other
      simp only [List.nil_append, parity]
      cases other <;> cases goal <;> cases parity post <;> decide
  | cons x xs ih =>
    cases x
    · simpa [parity] using ih goal
    · simpa [parity, Bool.not_eq_eq_eq_not] using ih (!goal)

end Escape

namespace Escape

-- Force a target answer on the positive half of each old cell.
theorem refineCell {X : Type} (cell : X → Prop) (r target : X → Bool)
    (b : Bool) (pos : ∃ x, cell x ∧ r x = true ∧ target x = b)
    (neg : ∃ x, cell x ∧ r x = false) :
    ∃ q : X → Bool, (∀ c, ∃ x, cell x ∧ q x = c) ∧
      ∀ x, cell x → q x = true → target x = b := by
  refine ⟨fun x => r x && (target x == b), ?_, ?_⟩
  · intro c
    cases c
    · obtain ⟨x,h,e⟩ := neg
      exact ⟨x,h,by simp [e]⟩
    · obtain ⟨x,h,e,t⟩ := pos
      exact ⟨x,h,by simp [e,t]⟩
  · intro x _ h
    exact of_decide_eq_true (by simpa using (Bool.and_eq_true _ _ |>.mp h).2)

end Escape
