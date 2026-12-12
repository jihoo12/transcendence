import Std

namespace Diagonal

-- A partial procedure may select at most one stream in its own tag.
-- The second condition relates that selection to total dense arrays.
variable {R S : Type} (hit : S → R → Prop)
  (tag : Nat → R → Prop) (chosen : Nat → R → Prop)

def survives (x : R) := ∃ e, tag e x ∧ ¬ chosen e x

theorem remainsDense
    (two : ∀ s, ∃ e x y, hit s x ∧ hit s y ∧ tag e x ∧ tag e y ∧ x ≠ y)
    (unique : ∀ e x y, chosen e x → chosen e y → x = y) :
    ∀ s, ∃ x, hit s x ∧ survives tag chosen x := by
  intro s
  obtain ⟨e,x,y,hx,hy,tx,ty,ne⟩ := two s
  by_cases c : chosen e x
  · exact ⟨y,hy,e,ty,fun d => ne (unique e x y c d)⟩
  · exact ⟨x,hx,e,tx,c⟩

theorem escapes
    (disjoint : ∀ e f x, tag e x → tag f x → e = f)
    (indexed : Nat → (Nat → R) → Prop)
    (captures : ∀ e z, indexed e z → (∀ s, ∃ i, hit s (z i)) →
      ∃ j, tag e (z j) ∧ chosen e (z j))
    (z : Nat → R) (dense : ∀ s, ∃ i, hit s (z i))
    (allSurvive : ∀ i, survives tag chosen (z i)) :
    ¬ ∃ e, indexed e z := by
  rintro ⟨e,w⟩
  obtain ⟨j,t,c⟩ := captures e z w dense
  obtain ⟨f,u,no⟩ := allSurvive j
  have h := disjoint e f _ t u
  subst f
  exact no c

end Diagonal
