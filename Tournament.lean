import Std

namespace Tournament

variable {X : Type}

-- Strict comparison of two finite Boolean scorecards. Repetitions are harmless.
theorem moreWins (xs : List X) (a b : X → Bool)
    (sub : ∀ i ∈ xs, a i = true → b i = true) :
    xs.countP a ≤ xs.countP b ∧
    ((∃ i ∈ xs, a i = false ∧ b i = true) → xs.countP a < xs.countP b) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := sub x (by simp)
    obtain ⟨le,lt⟩ := ih (fun i hi => sub i (List.mem_cons_of_mem _ hi))
    have cur : (if a x then 1 else 0 : Nat) ≤ (if b x then 1 else 0 : Nat) := by
      cases h : a x
      · simp
      · simp [hx h]
    rw [List.countP_cons,List.countP_cons]
    refine ⟨by omega,?_⟩
    rintro ⟨i,mem,e,f⟩
    rcases List.mem_cons.mp mem with h|h
    · subst i
      rw [e,f]
      simp
      omega
    · have := lt ⟨i,h,e,f⟩
      omega

-- Existence of a score maximizer uses only the finite arithmetic data.
theorem maximumScore (score : X → Nat) (x : X) (xs : List X) :
    ∃ y ∈ x :: xs, ∀ z ∈ x :: xs, score z ≤ score y := by
  induction xs generalizing x with
  | nil => exact ⟨x,by simp,by simp⟩
  | cons a xs ih =>
    obtain ⟨y,m,h⟩ := ih a
    by_cases e : score x ≤ score y
    · refine ⟨y,List.mem_cons_of_mem _ m,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with eq|mem
      · exact eq.symm ▸ e
      · exact h z mem
    · refine ⟨x,by simp,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with eq|mem
      · exact Nat.le_of_eq (congrArg score eq)
      · have := h z mem
        omega

-- No induction on the external predicate P. Binary choices on equal-status
-- candidates may be arbitrary, even inconsistent between the two orders.
theorem pick (P : X → Prop) (wins : X → X → Bool)
    (diagonal : ∀ i, wins i i = false)
    (cross : ∀ i j, P i → ¬ P j → wins i j = true)
    (lose : ∀ i j, ¬ P i → P j → wins i j = false)
    (xs : List X) (someGood : ∃ i ∈ xs, P i)
    (y : X) (mem : y ∈ xs)
    (best : ∀ i ∈ xs, xs.countP (wins i) ≤ xs.countP (wins y)) : P y := by
  obtain ⟨x,m,hx⟩ := someGood
  apply Classical.byContradiction
  intro bad
  have sub : ∀ j ∈ xs, wins y j = true → wins x j = true := by
    intro j _ w
    apply cross x j hx
    intro hj
    have := lose y j bad hj
    simp [this] at w
  have strict := (moreWins xs (wins y) (wins x) sub).2 ⟨y,mem,diagonal y,cross x y hx bad⟩
  exact Nat.not_lt_of_ge (best x m) strict

end Tournament
