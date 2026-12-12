import Std

namespace Horizon

abbrev Stream := Nat → Option Bool
def root : Stream := fun _ => none
def Agree (x y : Stream) (n : Nat) := ∀ i, i < n → x i = y i
def Frequent (x : Stream) := ∀ n, ∃ j, n ≤ j ∧ x j ≠ none
def Closed (P : Stream → Prop) :=
  ∀ x, (∀ n, ∃ y, P y ∧ Agree x y n) → P x
def DenseInItself (Q : Stream → Prop) :=
  ∀ x, Q x → ∀ n, ∃ y, Q y ∧ Agree x y n ∧ x ≠ y

-- The union of all subsets without isolated points is the largest such
-- subset. For a closed ambient class this is its perfect kernel.
def Kernel (P : Stream → Prop) (x : Stream) :=
  ∃ Q : Stream → Prop, (∀ y, Q y → P y) ∧ DenseInItself Q ∧ Q x

variable {P Q : Stream → Prop}

def flip (x : Stream) (j : Nat) : Stream :=
  fun i => if i = j then (x i).map Bool.not else x i

def pad (x : Stream) (n : Nat) : Stream :=
  fun i => if i < n then none else x (i-n)

theorem padFreq {x : Stream} (f : Frequent x) (n : Nat) :
    Frequent (pad x n) := by
  intro m
  obtain ⟨j,le,h⟩ := f m
  refine ⟨n+j,by omega,?_⟩
  simpa [pad,show ¬ n+j < n by omega] using h

theorem flipFreq {x : Stream} (f : Frequent x) (n : Nat) :
    Frequent (flip x n) := by
  intro m
  obtain ⟨j,le,h⟩ := f (m+n+1)
  exact ⟨j,by omega,by simpa [flip,show j ≠ n by omega] using h⟩

theorem enter (base : P root) (shift : ∀ x, P x → ∀ n, P (pad x n))
    (free : ∀ x, P x → ∀ j, P (flip x j))
    (path : ∃ x, P x ∧ Frequent x) : Kernel P root := by
  obtain ⟨x,hx,fx⟩ := path
  refine ⟨fun y => y = root ∨ (P y ∧ Frequent y),?_,?_,Or.inl rfl⟩
  · rintro y (rfl|h)
    · exact base
    · exact h.1
  · rintro y (rfl|⟨hy,fy⟩) n
    · have f := padFreq fx n
      refine ⟨pad x n,Or.inr ⟨shift x hx n,f⟩,?_,?_⟩
      · intro i hi
        simp [root,pad,hi]
      · obtain ⟨j,_,ne⟩ := f n
        exact fun eq => ne (congrFun eq.symm j)
    · obtain ⟨j,le,ne⟩ := fy n
      refine ⟨flip y j,Or.inr ⟨free y hy j,flipFreq fy j⟩,?_,?_⟩
      · intro i hi
        simp [flip,show i ≠ j by omega]
      · intro eq
        have h := congrFun eq j
        cases e : y j with
        | none => exact ne e
        | some b => cases b <;> simp [flip,e] at h

-- Advance a prefix to include a fresh marker. The new point need only
-- agree up to the old bound and can be chosen within Q.
theorem advance (dense : DenseInItself Q) (x : Stream) (hx : Q x) (n : Nat) :
    ∃ y, Q y ∧ Agree x y n ∧ ∃ j, n ≤ j ∧ y j ≠ none := by
  by_cases h : ∃ j, n ≤ j ∧ x j ≠ none
  · exact ⟨x,hx,fun _ _ => rfl,h⟩
  obtain ⟨y,hy,a,ne⟩ := dense x hx n
  refine ⟨y,hy,a,?_⟩
  apply Classical.byContradiction
  intro no
  apply ne
  funext j
  by_cases lt : j < n
  · exact a j lt
  have le : n ≤ j := by omega
  have xn : x j = none := Classical.byContradiction (fun e => h ⟨j,le,e⟩)
  have yn : y j = none := Classical.byContradiction (fun e => no ⟨j,le,e⟩)
  exact xn.trans yn.symm

theorem extract (cl : Closed P) {a : Stream} (k : Kernel P a) :
    ∃ x, P x ∧ Frequent x := by
  obtain ⟨Q,sub,dense,ha⟩ := k
  let State := {x : Stream // Q x} × Nat
  let nextEx := fun s : State => advance dense s.1.val s.1.property s.2
  let step := fun s : State =>
    (⟨⟨(nextEx s).choose,(nextEx s).choose_spec.1⟩,
       (nextEx s).choose_spec.2.2.choose + 1⟩ : State)
  let run : Nat → State := Nat.rec ⟨⟨a,ha⟩,0⟩ (fun _ => step)
  let b := fun n => (run n).2
  let y := fun n => (run n).1.val
  have rise : ∀ n, b n < b (n+1) :=
    fun n => Nat.lt_succ_of_le (nextEx (run n)).choose_spec.2.2.choose_spec.1
  have event : ∀ n, ∃ j, b n ≤ j ∧ j < b (n+1) ∧ y (n+1) j ≠ none := by
    intro n
    obtain ⟨le,ne⟩ := (nextEx (run n)).choose_spec.2.2.choose_spec
    exact ⟨_,le,Nat.lt_succ_self _,ne⟩
  have ag : ∀ n, Agree (y n) (y (n+1)) (b n) :=
    fun n => (nextEx (run n)).choose_spec.2.1
  have grows : ∀ n, n ≤ b n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (rise n)
  let x := fun i => y (i+1) i
  have fixed : ∀ n i, i < b n → x i = y n i := by
    intro n i hi
    have later : ∀ u v, i < b u → u ≤ v → y u i = y v i := by
      intro u v lt le
      induction le with
      | refl => rfl
      | @step v _ ih =>
        have mono : ∀ m, u ≤ m → b u ≤ b m := by
          intro m h
          induction h with
          | refl => exact Nat.le_refl _
          | step h ih => exact Nat.le_trans ih (Nat.le_of_lt (rise _))
        exact ih.trans (ag v i (Nat.lt_of_lt_of_le lt (mono v ‹u ≤ v›)))
    by_cases h : n ≤ i+1
    · exact (later _ _ hi h).symm
    · exact later (i+1) n (grows _) (by omega)
  refine ⟨x,cl x ?_,?_⟩
  · intro n
    exact ⟨y n,sub _ (run n).1.property,
      fun i hi => fixed n i (Nat.lt_of_lt_of_le hi (grows n))⟩
  · intro n
    obtain ⟨j,hj,lt,ne⟩ := event n
    exact ⟨j,Nat.le_trans (grows n) hj,by rw [fixed (n+1) j lt]; exact ne⟩

theorem markedPoint (cl : Closed P) (base : P root)
    (shift : ∀ x, P x → ∀ n, P (pad x n))
    (free : ∀ x, P x → ∀ j, P (flip x j)) :
    Kernel P root ↔ ∃ x, P x ∧ Frequent x :=
  ⟨extract cl, enter base shift free⟩

-- The union definition really gives a fixed point of the relative derivative.
def D (R : Stream → Prop) (x : Stream) :=
  R x ∧ ∀ n, ∃ y, R y ∧ Agree x y n ∧ x ≠ y

theorem kernelFixed (S : Stream → Prop) : D (Kernel S) = Kernel S := by
  funext x
  apply propext
  refine ⟨fun h => h.1, fun h => ⟨h,?_⟩⟩
  obtain ⟨R,sub,dense,hx⟩ := h
  intro n
  obtain ⟨y,hy,ag,ne⟩ := dense x hx n
  exact ⟨y,⟨R,sub,dense,hy⟩,ag,ne⟩

theorem greatestFixed (sub : ∀ x, Q x → P x) (fixed : D Q = Q) :
    ∀ x, Q x → Kernel P x := by
  intro x h
  refine ⟨Q,sub,?_,h⟩
  intro y hy
  have d : D Q y := by rw [fixed]; exact hy
  exact d.2

end Horizon
