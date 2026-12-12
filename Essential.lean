import Std

namespace Essential

-- S is the space of completions of the coordinates shared by two tuples.
-- The numerical parameter in a run fixes how many nonshared bits to keep.
-- A left run uses the other coordinates of the first tuple, and a right
-- run those of the second. Each run may extend them arbitrarily.
structure Comparison (S : Type) where
  center : S
  near : Nat → S → Prop
  shrink : ∀ i j s, i ≤ j → near j s → near i s
  answer : Nat → Bool
  left : S → Nat → Nat → Bool → Prop
  right : S → Nat → Nat → Bool → Prop
  actual : ∀ k n, left center k n (answer n)
  stable : ∀ k n b, left center k n b →
    ∃ m, ∀ s, near m s → left s k n b
  -- A run on the candidate itself, without varying any coordinates.
  onCandidate : Nat → Bool → Prop
  faithful : ∀ n b, onCandidate n b → b = answer n
  -- A candidate need not be total on the actual shared coordinates.
  candidate : ∀ k n m, ∃ s b, near m s ∧ right s k n b
  -- Joint genericity for the c.e. open conflict test.
  decision :
    (∃ n b, onCandidate n b ∧ b ≠ answer n) ∨
    ∃ k, ∀ s n b c, near k s → left s k n b → right s k n c → b = c

variable {S : Type} (d : Comparison S)

def determined (k : Nat) :=
  ∀ n b, d.left d.center k n b → b = d.answer n

theorem fixed : ∃ k, determined d k := by
  rcases d.decision with ⟨n,b,r,ne⟩ | ⟨k,agree⟩
  · exact False.elim (ne (d.faithful n b r))
  refine ⟨k,?_⟩
  intro n b run
  obtain ⟨m,h⟩ := d.stable _ _ _ run
  obtain ⟨l,g⟩ := d.stable _ _ _ (d.actual k n)
  obtain ⟨s,c,u,v⟩ := d.candidate k n (max k (max m l))
  have top := d.shrink _ _ _ (Nat.le_max_left _ _) u
  have both := d.shrink _ _ _ (Nat.le_max_right _ _) u
  have a := h s (d.shrink _ _ _ (Nat.le_max_left m l) both)
  have t := g s (d.shrink _ _ _ (Nat.le_max_right m l) both)
  exact (agree s n b c top a v).trans (agree s n _ c top t v).symm

-- A total search among left runs using only the common coordinates
-- returns the true answer. The computable search itself is an application.
theorem searchCorrect (select : Nat → Nat → Bool)
    (run : ∀ k n, d.left d.center k n (select k n)) :
    ∃ k, select k = d.answer := by
  obtain ⟨k,h⟩ := fixed d
  exact ⟨k,funext (fun n => h n _ (run k n))⟩

theorem unique {T : Type} (primary candidate : T)
    (strict : candidate ≠ primary → ∀ k, ¬ determined d k) :
    candidate = primary := by
  by_cases e : candidate = primary
  · exact e
  obtain ⟨k,h⟩ := fixed d
  exact False.elim (strict e k h)

end Essential
