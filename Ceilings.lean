import Std

namespace Ceilings

-- The index i measures the finite stage. A world may be in many stages.
structure Stages (R : Type) where
  atStage : Nat → R → Prop
  inLower : R → Prop
  below : R → R → Prop
  solves : Nat → R → Prop
  located : ∀ b, inLower b → ∃ i, atStage i b
  downward : ∀ i b x, atStage i b → below x b → atStage i x
  ceiling : ∀ i x, atStage i x → ¬ solves (i+1) x
  individual : ∀ n, ∃ x, inLower x ∧ solves n x

variable {R : Type} (s : Stages R)

theorem escapes (i : Nat) (b : R) (hb : s.atStage i b) :
    ∀ x, s.solves (i+1) x → ¬ s.below x b :=
  fun x hx h => s.ceiling i x (s.downward i b x hb h) hx

theorem gap :
    (∀ n, ∃ x, s.inLower x ∧ s.solves n x) ∧
    ¬ ∃ b, s.inLower b ∧ ∀ n, ∃ x, s.below x b ∧ s.solves n x := by
  refine ⟨s.individual,?_⟩
  rintro ⟨b,hb,h⟩
  obtain ⟨i,t⟩ := s.located b hb
  obtain ⟨x,l,v⟩ := h (i+1)
  exact escapes s i b t x v l

-- Abstract forcing for one invariant statement per natural number.
structure Tail (P G : Type) where
  extendsBy : P → P → Prop
  move : G → P → P
  common : ∀ p q, ∃ g r, extendsBy (move g p) r ∧ extendsBy q r
  votes : P → Nat → Bool → Prop
  invariant : ∀ p g n b, votes p n b → votes (move g p) n b
  persist : ∀ p q n b, extendsBy p q → votes p n b → votes q n b
  consistent : ∀ p n b c, votes p n b → votes p n c → b = c

variable {P G : Type} (t : Tail P G)

theorem agree {p q : P} {n : Nat} {b c : Bool}
    (l : t.votes p n b) (r : t.votes q n c) : b = c := by
  obtain ⟨g,u,h,k⟩ := t.common p q
  exact t.consistent u n b c
    (t.persist _ _ _ _ h (t.invariant _ g _ _ l)) (t.persist _ _ _ _ k r)

theorem recover (actual : Nat → Bool)
    (truth : ∀ n, ∃ p, t.votes p n (actual n)) (n : Nat) :
    actual n = true ↔ ∃ p, t.votes p n true := by
  obtain ⟨p,h⟩ := truth n
  constructor
  · intro e
    exact ⟨p,e ▸ h⟩
  · rintro ⟨q,k⟩
    exact agree t h k

end Ceilings
