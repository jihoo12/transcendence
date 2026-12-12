import Std

namespace Compact

-- In a tagged cylinder, keep all points outside the projection, and
-- restore each canonical point with an earlier canonical hit.
variable {R S : Type} (q : R → Prop) (a : Nat → R)

def keep (x : R) : Prop :=
  ¬ q x ∨ ∃ i j, x = a i ∧ j < i ∧ q (a j)

theorem dense (hit : S → R → Prop)
    (often : ∀ s k, ∃ i, k < i ∧ hit s (a i)) :
    ∀ s, ∃ x, hit s x ∧ keep q a x := by
  intro s
  by_cases h : ∃ j, q (a j)
  · obtain ⟨j,hj⟩ := h
    obtain ⟨i,lt,hi⟩ := often s j
    exact ⟨a i,hi,Or.inr ⟨i,j,rfl,lt,hj⟩⟩
  · obtain ⟨i,_,hi⟩ := often s 0
    exact ⟨a i,hi,Or.inl (fun m => h ⟨i,m⟩)⟩

theorem missed (inj : ∀ i j, a i = a j → i = j)
    (hne : ∃ x, q x) : ∃ x, q x ∧ ¬ keep q a x := by
  classical
  by_cases h : ∃ j, q (a j)
  · obtain ⟨j,hj⟩ := h
    suffices ∀ k, q (a k) → ∃ x, q x ∧ ¬ keep q a x from this j hj
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases b : keep q a (a k)
      · rcases b with no | ⟨i,l,eq,lt,hl⟩
        · exact False.elim (no hk)
        · have e := inj _ _ eq
          subst i
          exact ih l lt hl
      · exact ⟨a k,hk,b⟩
  · obtain ⟨x,hx⟩ := hne
    refine ⟨x,hx,?_⟩
    rintro (no | ⟨i,j,_,_,hj⟩)
    · exact no hx
    · exact h ⟨j,hj⟩

-- A nonempty input class can be refined by a nonempty fiber.
theorem refineFiber {P : Type} (input : P → Prop) (readout : P → R)
    (imageEq : ∀ x, q x ↔ ∃ p, input p ∧ readout p = x)
    (inj : ∀ i j, a i = a j → i = j) (hne : ∃ p, input p) :
    ∃ x, (∃ p, input p ∧ readout p = x) ∧ ¬ keep q a x := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨x,hx,no⟩ := missed q a inj
    ⟨readout p,(imageEq _).mpr ⟨p,hp,rfl⟩⟩
  exact ⟨x,(imageEq _).mp hx,no⟩

end Compact

namespace Compact

-- A noncomputable missed point need not define an effective fiber.
-- Either the entire projection is rejected, or a canonical fiber suffices.
theorem effectiveCase {R : Type} (q : R → Prop) (a : Nat → R)
    (inj : ∀ i j, a i = a j → i = j) :
    (∀ x, q x → ¬ keep q a x) ∨ ∃ i, q (a i) ∧ ¬ keep q a (a i) := by
  by_cases h : ∃ i, q (a i)
  · right
    obtain ⟨i,hi⟩ := h
    let r := fun x => q x ∧ ∃ j, x = a j
    obtain ⟨x,⟨hx,⟨j,rfl⟩⟩,no⟩ := missed r a inj ⟨a i,hi,i,rfl⟩
    refine ⟨j,hx,?_⟩
    rintro (absent | ⟨k,l,e,b,m⟩)
    · exact absent hx
    · exact no (Or.inr ⟨k,l,e,b,m,l,rfl⟩)
  · left
    intro x hx
    rintro (absent | ⟨k,l,_,_,m⟩)
    · exact absent hx
    · exact h ⟨l,m⟩

end Compact
