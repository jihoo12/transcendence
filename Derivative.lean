import Std

namespace Fiber

abbrev Stream := Nat → Bool
def Agree (x y : Stream) (n : Nat) := ∀ i, i < n → x i = y i

-- Relative Cantor-Bendixson derivative in the prefix topology.
def D (S : Stream → Prop) (x : Stream) :=
  S x ∧ ∀ n, ∃ y, S y ∧ Agree x y n ∧ x ≠ y

def weight (x : Stream) : Nat → Nat
  | 0 => 0
  | n+1 => weight x n + if x n then 1 else 0

def K (m : Nat) (x : Stream) := ∀ n, weight x n ≤ m

theorem sameWeight {x y : Stream} {n : Nat} (h : Agree x y n) :
    weight x n = weight y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [weight, weight, h n (by omega), ih (fun i hi => h i (by omega))]

theorem frozen {x : Stream} {n m : Nat} (hx : K m x) (sat : weight x n = m) :
    ∀ i, n ≤ i → x i = false := by
  have full : ∀ i, n ≤ i → weight x i = m := by
    intro i hi
    induction hi with
    | refl => exact sat
    | @step j _ ih =>
      have := hx (j+1)
      rw [weight] at this ⊢
      omega
  intro i hi
  have a := full i hi
  have b := hx (i+1)
  rw [weight] at b
  cases e : x i <;> simp [e] at b ⊢
  omega

theorem unsaturated {m : Nat} {x : Stream} (h : D (K m) x) :
    ∀ n, weight x n < m := by
  intro n
  have le := h.1 n
  apply Classical.byContradiction
  intro e
  obtain ⟨y,hy,ag,ne⟩ := h.2 n
  apply ne
  funext i
  by_cases hi : i < n
  · exact ag i hi
  · have eq : weight x n = m := by omega
    rw [frozen h.1 eq i (by omega), frozen hy ((sameWeight ag).symm.trans eq) i (by omega)]

def flip (x : Stream) (n : Nat) : Stream :=
  fun i => if i = n then !(x i) else x i

theorem cheap (x : Stream) (n i : Nat) :
    weight (flip x n) i ≤ weight x i + 1 := by
  induction i with
  | zero => simp [weight]
  | succ i ih =>
    rw [weight, weight]
    by_cases e : i = n
    · have eq : weight (flip x n) i = weight x i :=
        sameWeight (fun j hj => by simp [flip, show j ≠ n by omega])
      split <;> split <;> omega
    · simp only [flip, ite_eq_right e] at *
      omega

theorem step (m : Nat) : D (K (m+1)) = K m := by
  funext x
  apply propext
  constructor
  · intro h n
    have := unsaturated h n
    omega
  · intro h
    refine ⟨fun n => Nat.le.step (h n), fun n => ⟨flip x n, ?_, ?_, ?_⟩⟩
    · intro i
      exact Nat.le_trans (cheap x n i) (Nat.add_le_add_right (h i) 1)
    · intro i hi
      simp [flip, Nat.ne_of_lt hi]
    · intro eq
      have e := congrFun eq n
      cases hx : x n <;> simp [flip,hx] at e

theorem last : D (K 0) = (fun _ => False) := by
  funext x
  apply propext
  exact ⟨fun h => Nat.not_lt_zero _ (unsaturated h 0), False.elim⟩

def iter (S : Stream → Prop) : Nat → Stream → Prop
  | 0 => S
  | n+1 => D (iter S n)

theorem stages (n m : Nat) : iter (K (m+n)) n = K m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [iter, show m + (n+1) = m+1+n by omega, ih (m+1), step]

theorem endStage (m : Nat) : iter (K m) (m+1) = (fun _ => False) := by
  have h := stages m 0
  rw [Nat.zero_add] at h
  rw [iter, h, last]

theorem perfect : D (fun _ => True) = (fun _ => True) := by
  funext x
  apply propext
  refine ⟨fun _ => trivial, fun _ => ⟨trivial, fun n => ⟨flip x n, trivial, ?_, ?_⟩⟩⟩
  · intro i hi
    simp [flip, Nat.ne_of_lt hi]
  · intro eq
    have e := congrFun eq n
    cases hx : x n <;> simp [flip,hx] at e

end Fiber
