import Std

namespace Metric

abbrev Bits := Nat → Bool
abbrev Matrix := Nat → Bits
abbrev Copies := Nat → Nat → Bits

-- Count through positions strictly below n.
def count (p : Bits) : Nat → Nat
  | 0 => 0
  | n+1 => count p n + if p n then 1 else 0

def errors (x : Bool) (p : Bits) (n : Nat) : Nat :=
  count (fun i => decide (p i ≠ x)) n

def vote (p : Bits) (n : Nat) : Bool :=
  decide (n < 2 * count p n)

theorem trueErrors (p : Bits) (n : Nat) :
    count p n + errors true p n = n := by
  unfold errors
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count]
    simp at ih
    by_cases h : p n = true <;> simp [h] <;> omega

theorem falseErrors (p : Bits) (n : Nat) :
    errors false p n = count p n := by
  simp [errors]

theorem voteCorrect (x : Bool) (p : Bits) (n : Nat)
    (small : 2 * errors x p n < n) : vote p n = x := by
  unfold vote
  cases x with
  | false =>
    rw [falseErrors] at small
    exact decide_eq_false (by omega)
  | true =>
    have h := trueErrors p n
    exact decide_eq_true (by omega)

-- A stream per lane is presented in its local dyadic blocks.
-- The bit at local position 0 is not used.
structure Layout where
  code : Nat → Nat → Nat
  copy : Nat → Nat
  bit : Nat → Nat
  ge : ∀ j n, j ≤ code j n
  left : ∀ j n, copy (code j n) = j
  right : ∀ j n, bit (code j n) = n

abbrev Blocks := Nat → Nat → Bits

variable (d : Layout) (w : Matrix) (b : Blocks)

def damage (k t : Nat) : Nat := errors (w k (d.bit t)) (b k t) (2^t)

def prefixDamage (k : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => prefixDamage k t + damage d w b k t

def decoded : Copies := fun k j n =>
  vote (b k (d.code j n)) (2^(d.code j n))

def settles (v : Copies) (x : Matrix) : Prop :=
  ∀ k, ∃ i, ∀ j, i ≤ j → ∀ n, v k j n = x k n

-- Only the eventual local quarter-prefix bound is used.
theorem decodeCorrect
    (small : ∀ k, ∃ t₀, ∀ t, t₀ ≤ t →
      4 * prefixDamage d w b k (t+1) < 2^(t+1)) :
    settles (decoded d b) w := by
  intro k
  obtain ⟨t₀,hs⟩ := small k
  refine ⟨t₀,?_⟩
  intro j hj n
  have h := hs _ (Nat.le_trans hj (d.ge j n))
  rw [prefixDamage, Nat.pow_succ, damage, d.right] at h
  exact voteCorrect _ _ _ (by omega)

def stableAt (v : Copies) (k i : Nat) :=
  ∀ j, i ≤ j → ∀ n, v k j n = v k i n

theorem someStable {v : Copies} (h : settles v w) (k : Nat) :
    ∃ i, stableAt v k i := by
  obtain ⟨i,hi⟩ := h k
  exact ⟨i,fun j hj n => (hi j hj n).trans (hi i (Nat.le_refl _) n).symm⟩

theorem stableCorrect {v : Copies} (h : settles v w) {k i : Nat}
    (ok : stableAt v k i) : v k i = w k := by
  obtain ⟨j,hj⟩ := h k
  funext n
  exact (ok (max i j) (Nat.le_max_left _ _) n).symm.trans
    (hj (max i j) (Nat.le_max_right _ _) n)

theorem diagonal {v : Copies} (h : settles v w) (k : Nat) :
    ∃ i, ∀ n, i ≤ n → v k n n = w k n := by
  obtain ⟨i,hi⟩ := h k
  exact ⟨i,fun n hn => hi n hn n⟩

-- In the fast limit algorithm, finitely many tests have a common stage.
theorem finiteStage (p : Nat → Nat → Prop) (m : Nat)
    (h : ∀ i, i < m → ∃ t₀, ∀ t, t₀ ≤ t → p i t) :
    ∃ t₀, ∀ t, t₀ ≤ t → ∀ i, i < m → p i t := by
  induction m with
  | zero => exact ⟨0,fun _ _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ m ih =>
    obtain ⟨u,hu⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨v,hv⟩ := h m (Nat.lt_succ_self _)
    refine ⟨max u v,?_⟩
    intro t ht i hi
    by_cases l : i < m
    · exact hu t (by omega) i l
    · have e : i = m := by omega
      subst i
      exact hv t (by omega)

theorem eventuallyTrusted (ok : Nat → Nat → Nat → Prop) (pick : Nat → Nat)
    (pair : ∀ i j, i < j → ∃ u, ∀ t, u ≤ t → ok t i j)
    (valid : ∀ t i, i < pick t → ok t i (pick t))
    (largest : ∀ t j, j ≤ t → (∀ i, i < j → ok t i j) → j ≤ pick t)
    (m : Nat) : ∃ u, ∀ t, u ≤ t → ok t m (pick t) := by
  obtain ⟨v,hv⟩ := finiteStage (fun i t => ok t i (m+1)) (m+1)
    (fun i l => pair i (m+1) l)
  refine ⟨max v (m+1),?_⟩
  intro t ht
  exact valid t m (largest t (m+1) (by omega) (hv t (by omega)))

-- Here b is a denominator and a is a numerator of a block error bound.
-- startCount (t+1) counts discrepancies strictly before position 2^(t+1).
theorem prefixBound (a b u : Nat) (startCount block : Nat → Nat)
    (step : ∀ t, startCount (t+1) = startCount t + block t)
    (small : ∀ t, u ≤ t → b * block t ≤ a * 2^t) :
    ∀ t, u ≤ t → b * startCount t ≤ b * startCount u + a * 2^t := by
  intro t h
  induction h with
  | refl => exact Nat.le_add_right _ _
  | @step t h ih =>
    rw [step, Nat.mul_add, Nat.pow_succ, ← Nat.mul_assoc]
    have hs := small t h
    omega

-- A lane using at most stride times the number of local positions
-- inherits the quarter bound from global density zero.
theorem grows (t : Nat) : t + 1 ≤ 2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ]
    omega

theorem laneQuarter (stride : Nat) (h : 0 < stride) (total localCount : Nat → Nat)
    (density : ∀ q, 0 < q → ∃ u, ∀ m, u ≤ m → q * total m < m)
    (bound : ∀ t, localCount (t+1) ≤ total (stride * 2^(t+1))) :
    ∃ u, ∀ t, u ≤ t → 4 * localCount (t+1) < 2^(t+1) := by
  obtain ⟨u,hu⟩ := density (stride * 4) (by omega)
  refine ⟨u,?_⟩
  intro t ht
  have large : u ≤ stride * 2^(t+1) := by
    have hp := Nat.mul_le_mul_right (2^(t+1)) (show 1 ≤ stride from h)
    rw [Nat.one_mul] at hp
    have hg := grows (t+1)
    omega
  have hz := hu _ large
  rw [Nat.mul_assoc] at hz
  have hs := Nat.lt_of_mul_lt_mul_left hz
  have hl := bound t
  omega

theorem decodeFromGlobal
    (total : Nat → Nat) (stride : Nat → Nat) (pos : ∀ k, 0 < stride k)
    (density : ∀ q, 0 < q → ∃ u, ∀ m, u ≤ m → q * total m < m)
    (bound : ∀ k t, prefixDamage d w b k (t+1) ≤
      total (stride k * 2^(t+1))) : settles (decoded d b) w := by
  apply decodeCorrect
  intro k
  exact laneQuarter _ (pos k) _ _ density (bound k)

-- A finite check of the limiting target eventually has constant truth.
theorem cofinalCheck (p : Nat → Prop) (answer : Prop)
    (h : ∃ u, ∀ j, u ≤ j → (p j ↔ answer)) :
    (∀ s, ∃ t, s ≤ t ∧ p t) ↔ answer := by
  obtain ⟨u,hu⟩ := h
  constructor
  · intro often
    obtain ⟨t,l,v⟩ := often u
    exact (hu t l).mp v
  · intro v s
    exact ⟨max s u,Nat.le_max_left _ _,(hu _ (Nat.le_max_right _ _)).mpr v⟩

-- A late marker clears any tail that was started under an incorrect guess.
def mark (j₀ : Nat) (g : Nat → Nat) (j : Nat) : Prop :=
  j₀ ≤ j ∧ (j = j₀ ∨ j ≤ g j ∨ g j ≠ g (j-1))

theorem reached (j₀ h : Nat) (g : Nat → Nat) (t : Nat)
    (lo : j₀ ≤ t) (hi : h ≤ t) (guess : g t = h) :
    ∃ i, h ≤ i ∧ i ≤ t ∧ mark j₀ g i := by
  induction t with
  | zero => exact ⟨0,hi,Nat.le_refl _,lo,Or.inl (by omega)⟩
  | succ t ih =>
    by_cases m : mark j₀ g (t+1)
    · exact ⟨t+1,hi,Nat.le_refl _,m⟩
    · have no := fun a => m ⟨lo,a⟩
      simp at no
      obtain ⟨i,l,u,v⟩ := ih (by omega) (by omega) (by omega)
      exact ⟨i,l,by omega,v⟩

theorem lastBefore (p : Nat → Prop) (n : Nat) (ex : ∃ i, i ≤ n ∧ p i) :
    ∃ i, i ≤ n ∧ p i ∧ ∀ j, j ≤ n → p j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i,l,v⟩ := ex
    exact ⟨i,l,v,fun j hj _ => by omega⟩
  | succ n ih =>
    by_cases q : p (n+1)
    · exact ⟨n+1,Nat.le_refl _,q,fun _ hj _ => hj⟩
    · have smaller : ∀ j, j ≤ n+1 → p j → j ≤ n := by
        intro j l v
        by_cases e : j = n+1
        · exact False.elim (q (e ▸ v))
        · omega
      obtain ⟨k,l,v⟩ := ex
      obtain ⟨i,il,iv,h⟩ := ih ⟨k,smaller k l v,v⟩
      exact ⟨i,by omega,iv,fun j jl jv => h j (smaller j jl jv) jv⟩

theorem lateMarker (j₀ h : Nat) (g : Nat → Nat)
    (settled : ∃ u, ∀ t, u ≤ t → g t = h) :
    ∃ i, h ≤ i ∧ mark j₀ g i ∧ ∀ j, i < j → ¬ mark j₀ g j := by
  obtain ⟨u,hu⟩ := settled
  let n := max j₀ (max h u)
  have big : j₀ ≤ n ∧ h ≤ n ∧ u ≤ n := by unfold n; omega
  obtain ⟨k,l,r,v⟩ := reached j₀ h g n big.1 big.2.1 (hu _ big.2.2)
  obtain ⟨i,_,x,y⟩ := lastBefore (mark j₀ g) n ⟨k,r,v⟩
  refine ⟨i,Nat.le_trans l (y k r v),x,?_⟩
  intro j hj m
  by_cases le : j ≤ n
  · exact Nat.not_le_of_lt hj (y j le m)
  · have e := hu j (by omega)
    have f := hu (j-1) (by omega)
    unfold mark at m
    omega

end Metric
