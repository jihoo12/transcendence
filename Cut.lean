import Std

namespace Gap

-- The index type is deliberately abstract. Lean's own naturals have no
-- proper inductive cut, and using their induction would beg the question.
variable {N : Type} (lt : N → N → Prop) (I : N → Prop)

-- A failed finite diagram passes a failure to one child. All tests except
-- "live" are left abstract so the implication uses no induction on height.
theorem lowerFailure {X : Type} (live : X → Prop) (test : X → N → Prop)
    (next : X → X → X → Prop)
    (move : ∀ x, live x → ∃ y z, next x y z ∧ live y ∧ live z)
    (assemble : ∀ n, (∀ u, test u n) ∨ ∃ k, lt k n ∧
      ∀ x y z, next x y z → test y k → test z k → test x n)
    (n : N) (h : ∃ x, live x ∧ ¬ test x n) :
    ∃ k, lt k n ∧ ∃ y, live y ∧ ¬ test y k := by
  obtain ⟨x,hx,f⟩ := h
  obtain ⟨y,z,e,a,b⟩ := move x hx
  rcases assemble n with allPass|⟨k,l,step⟩
  · exact False.elim (f (allPass x))
  refine ⟨k,l,?_⟩
  by_cases t : test y k
  · exact ⟨z,b,fun u => f (step x y z e t u)⟩
  · exact ⟨y,a,t⟩

-- first i = true denotes that the selector took the left alternative P.
-- A sentinel at a is allowed even when both alternatives fail.
theorem compress (noFirstOutside : ∀ n, ¬ I n → ∃ j, lt j n ∧ ¬ I j)
    (a : N) (outside : ¬ I a) (P : Prop) (first : N → Bool)
    (choose : ∀ n, P ∨ I n → if first n then P else I n)
    (f : N) (hit : first f = true ∨ f = a)
    (minimal : ∀ j, lt j f → first j = false) :
    P ↔ I f := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro out
    obtain ⟨j,ltj,bad⟩ := noFirstOutside f out
    have h := choose j (Or.inl p)
    simp [minimal j ltj] at h
    exact bad h
  · intro good
    rcases hit with h|h
    · have v := choose f (Or.inr good)
      simpa [h] using v
    · exact False.elim (outside (h ▸ good))

-- An arithmetic selector can minimize the bounded scores of *all*
-- candidates. Only downward closure of the cut is needed here.
theorem liftChoice {X : Type} (le : N → N → Prop)
    (down : ∀ i j, le i j → I j → I i)
    (P : X → Prop) (score : X → N) (ok : ∀ x, P x ↔ I (score x))
    (best : X) (least : ∀ x, le (score best) (score x)) :
    (∃ x, P x) → P best := by
  rintro ⟨x,h⟩
  exact (ok best).mpr (down _ _ (least x) ((ok x).mp h))

theorem forallScore {X : Type} (le : N → N → Prop)
    (down : ∀ i j, le i j → I j → I i)
    (P : X → Prop) (score : X → N) (ok : ∀ x, P x ↔ I (score x))
    (top : X) (greatest : ∀ x, le (score x) (score top)) :
    (∀ x, P x) ↔ I (score top) := by
  exact ⟨fun h => (ok top).mp (h top),
    fun h x => (ok x).mpr (down _ _ (greatest x) h)⟩

end Gap
