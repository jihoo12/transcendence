import Std

namespace Support

-- Each world is covered by finitely many generators. A fresh generator
-- escapes the first block, and attaching later blocks preserves escape.
structure Family (R : Type) where
  below : R → R → Prop
  trans : ∀ x y z, below x y → below y z → below x z
  column : Nat → R
  core : List Nat → R
  fresh : ∀ s j, j ∉ s → ¬ below (column j) (core s)
  step : R → R → Prop
  preserve : ∀ j x y, step x y → ¬ below (column j) x → ¬ below (column j) y

variable {R : Type} (d : Family R)

inductive Chain (step : R → R → Prop) : R → R → Prop where
  | base (x : R) : Chain step x x
  | more {x y z : R} : Chain step x y → step y z → Chain step x z

theorem missing (s : List Nat) : ∃ i, i ∉ s := by
  suffices ∃ i, ∀ j ∈ s, j < i by
    obtain ⟨i,h⟩ := this
    exact ⟨i,fun m => Nat.lt_irrefl i (h i m)⟩
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons x s ih =>
    obtain ⟨i,h⟩ := ih
    refine ⟨max (x+1) i,?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl | a
    · exact Nat.le_max_left _ _
    · exact Nat.lt_of_lt_of_le (h _ a) (Nat.le_max_right _ _)

theorem survives {x y : R} (j : Nat) (c : Chain d.step x y)
    (h : ¬ d.below (d.column j) x) : ¬ d.below (d.column j) y := by
  induction c with
  | base => exact h
  | more _ step ih => exact d.preserve _ _ _ step ih

theorem unbounded (cover : ∀ b, ∃ s y, Chain d.step (d.core s) y ∧ d.below b y)
    (b : R) : ∃ j, ¬ d.below (d.column j) b := by
  obtain ⟨s,y,c,h⟩ := cover b
  obtain ⟨j,m⟩ := missing s
  exact ⟨j,fun l => survives d j c (d.fresh s j m) (d.trans _ _ _ l h)⟩

abbrev Bits := Nat → Bool

def recurrent (a : Nat → Nat → Bool) (x : Bits) :=
  ∀ i s, ∃ t, s ≤ t ∧ a i t = x i

theorem recover (a : Nat → Nat → Bool) (y : Bits)
    (limit : ∀ i, ∃ s, ∀ t, s ≤ t → a i t = y i) (x : Bits) :
    recurrent a x ↔ x = y := by
  constructor
  · intro h
    funext i
    obtain ⟨s,hs⟩ := limit i
    obtain ⟨t,u,v⟩ := h i s
    exact v.symm.trans (hs t u)
  · rintro rfl i s
    obtain ⟨k,h⟩ := limit i
    exact ⟨max s k,Nat.le_max_left _ _,h _ (Nat.le_max_right _ _)⟩

end Support
