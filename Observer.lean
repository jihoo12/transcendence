import Std

namespace Observer

abbrev C := Nat → Bool
abbrev W := C × C
abbrev Eval := W → W → Option Bool

def Agree (x y : C) (k : Nat) := ∀ i, i < k → x i = y i
def Often (p : Nat → Prop) := ∀ m, ∃ n, m ≤ n ∧ p n

-- Keep an unbounded set of indices when fixing the next bit.
theorem branch (p : Nat → Prop) (hp : Often p) (bit : Nat → Bool) :
    ∃ b, Often (fun n => p n ∧ bit n = b) := by
  by_cases t : Often (fun n => p n ∧ bit n = true)
  · exact ⟨true,t⟩
  refine ⟨false,?_⟩
  intro m
  apply Classical.byContradiction
  intro f
  apply t
  intro j
  obtain ⟨n,h,pn⟩ := hp (max m j)
  refine ⟨n,by omega,pn,?_⟩
  cases e : bit n with
  | true => rfl
  | false => exact False.elim (f ⟨n,by omega,pn,e⟩)

theorem cluster (a : Nat → C) :
    ∃ z : C, ∀ k, Often (fun n => Agree z (a n) k) := by
  let Pool := {p : Nat → Prop // Often p}
  let pick := fun (i : Nat) (s : Pool) => branch s.val s.property (fun n => a n i)
  let step := fun (i : Nat) (s : Pool) =>
    (⟨_,(pick i s).choose_spec⟩ : Pool)
  let pool : Nat → Pool := Nat.rec ⟨fun _ => True,fun m => ⟨m,Nat.le_refl _,trivial⟩⟩ step
  let z : C := fun i => (pick i (pool i)).choose
  refine ⟨z,?_⟩
  have good : ∀ k n, (pool k).val n → Agree z (a n) k := by
    intro k
    induction k with
    | zero => exact fun _ _ i hi => by omega
    | succ k ih =>
      intro n h i hi
      change (pool k).val n ∧ a n k = z k at h
      by_cases e : i = k
      · subst i
        exact h.2.symm
      · exact ih n h.1 i (by omega)
  intro k m
  obtain ⟨n,hn,p⟩ := (pool k).property m
  exact ⟨n,hn,good k n p⟩

-- Only the hidden coordinates need to vary in this stability hypothesis.
def Stable (E : Eval) :=
  ∀ x z y t b, E (x,z) (y,t) = some b →
    ∃ k, ∀ z' t', Agree z z' k → Agree t t' k → E (x,z') (y,t') = some b

def Blind (E : Eval) (o : W) := ∀ w, E o w = none

theorem blindInEveryFiber (E : Eval) (h : Stable E)
    (codes : ∀ x : C, ∀ i : Nat, ∃ z : C, ∀ w : W, E (x,z) w = some (w.2 i))
    (x : C) : ∃ z, Blind E (x,z) := by
  let a := fun i => (codes x i).choose
  obtain ⟨z,hz⟩ := cluster a
  refine ⟨z,?_⟩
  rintro ⟨y,t⟩
  cases e : E (x,z) (y,t) with
  | none => rfl
  | some b =>
    obtain ⟨k,hk⟩ := h x z y t b e
    obtain ⟨i,hi,ag⟩ := hz k k
    let u : C := fun j => if j = i then !b else t j
    have ht : Agree t u k := fun j hj => by simp [u,show j ≠ i by omega]
    have eq := (hk (a i) u ag ht).symm.trans ((codes x i).choose_spec (y,u))
    cases b <;> simp [u] at eq

-- This obstruction does not need topology.
theorem noDiagonalExtension (E : Eval) (f : W → Bool)
    (code : ∃ o, ∀ w, E o w = some (!(f w)))
    (extendsSelf : ∀ o b, E o o = some b → f o = b) : False := by
  obtain ⟨o,h⟩ := code
  have eq := extendsSelf o _ (h o)
  cases e : f o <;> simp [e] at eq

-- A unary code for the test index. The all-zero stream has no delimiter.
def Marker (z : C) (i : Nat) :=
  z i = true ∧ ∀ j, j < i → z j = false

theorem markerUnique {z : C} {i j : Nat} (a : Marker z i) (b : Marker z j) :
    i = j := by
  have h : ∀ i j, Marker z i → Marker z j → ¬ i < j := by
    intro i j m n lt
    have := (m.1.symm.trans (n.2 i lt))
    contradiction
  have := h i j a b
  have := h j i b a
  omega

noncomputable def unary (tests : Nat → W → Bool) : Eval := by
  classical
  exact fun o w => if h : ∃ i, Marker o.2 i then some (tests h.choose w) else none

theorem runs (tests : Nat → W → Bool) (x z : C) (i : Nat) (m : Marker z i) (w : W) :
    unary tests (x,z) w = some (tests i w) := by
  have ex : ∃ j, Marker z j := ⟨i,m⟩
  simp only [unary, dite_eq_left ex, markerUnique ex.choose_spec m]

theorem allCodes (tests : Nat → W → Bool) (x : C) (i : Nat) :
    ∃ z, ∀ w, unary tests (x,z) w = some (tests i w) := by
  let z : C := fun j => decide (j = i)
  refine ⟨z,runs tests x z i ?_⟩
  exact ⟨by simp [z],fun j hj => by simp [z,Nat.ne_of_lt hj]⟩

theorem exactlyOne (tests : Nat → W → Bool) (x z : C) :
    Blind (unary tests) (x,z) ↔ z = (fun _ => false) := by
  constructor
  · intro blind
    by_cases ex : ∃ j, Marker z j
    · obtain ⟨i,m⟩ := ex
      have := (runs tests x z i m (x,z)).symm.trans (blind (x,z))
      contradiction
    · funext i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        cases e : z i with
        | false => rfl
        | true => exact False.elim (ex ⟨i,e,ih⟩)
  · rintro rfl w
    have no : ¬ ∃ i, Marker (fun _ => false) i := by
      rintro ⟨i,m⟩
      exact Bool.false_ne_true m.1
    simp only [unary,dite_eq_right no]

theorem unaryStable (tests : Nat → W → Bool)
    (localTest : ∀ i y t, ∃ k, ∀ u, Agree t u k → tests i (y,t) = tests i (y,u)) :
    Stable (unary tests) := by
  intro x z y t b e
  by_cases ex : ∃ i, Marker z i
  · obtain ⟨i,m⟩ := ex
    obtain ⟨k,hk⟩ := localTest i y t
    refine ⟨max k (i+1),?_⟩
    intro z' u a g
    have m' : Marker z' i :=
      ⟨(a i (by omega)).symm.trans m.1,fun j hj => (a j (by omega)).symm.trans (m.2 j hj)⟩
    rw [runs tests x z' i m', ← hk u (fun j hj => g j (by omega))]
    exact (runs tests x z i m (y,t)).symm.trans e
  · simp only [unary,dite_eq_right ex] at e
    contradiction

end Observer
