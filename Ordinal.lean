import Std

namespace OrdinalTrace

abbrev Stream := Nat → Bool
def Agree (x y : Stream) (n : Nat) := ∀ i, i < n → x i = y i
def D (S : Stream → Prop) (x : Stream) :=
  S x ∧ ∀ n, ∃ y, S y ∧ Agree x y n ∧ x ≠ y

variable {I : Type} {r : I → I → Prop}

-- The stage just before i is the intersection of all previous post-stages.
-- Including S makes the empty intersection at the bottom equal to S.
noncomputable def stage (wf : WellFounded r) (S : Stream → Prop) :
    I → Stream → Prop :=
  wf.fix (fun i prev x => S x ∧ ∀ j (h : r j i), D (prev j h) x)

theorem stageEq (wf : WellFounded r) (S : Stream → Prop) (i : I) (x : Stream) :
    stage wf S i x ↔ S x ∧ ∀ j, r j i → D (stage wf S j) x := by
  unfold stage
  rw [WellFounded.fix_eq]

def before (r : I → I → Prop) (S : Stream → Prop)
    (live : I → Stream → Prop) (i : I) (x : Stream) :=
  S x ∧ ∀ j, r j i → live j x

-- A dead row can be recognized within this stage up to finitely many
-- decisions. A live row can be stopped beyond any prescribed prefix.
structure Rules (r : I → I → Prop) (S : Stream → Prop)
    (live : I → Stream → Prop) : Prop where
  trans : ∀ {i j k}, r i j → r j k → r i k
  isolate : ∀ i x, before r S live i x → ¬ live i x →
    ∃ n, ∀ y, before r S live i y → Agree x y n → x = y
  cut : ∀ i x, before r S live i x → live i x → ∀ n,
    ∃ y, before r S live i y ∧ Agree x y n ∧ ¬ live i y

variable {S : Stream → Prop} {live : I → Stream → Prop}

theorem localStep (rules : Rules r S live) (i : I) (x : Stream) :
    D (before r S live i) x ↔ before r S live i x ∧ live i x := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    apply Classical.byContradiction
    intro dead
    obtain ⟨n,sep⟩ := rules.isolate i x h.1 dead
    obtain ⟨y,hy,a,ne⟩ := h.2 n
    exact ne (sep y hy a)
  · rintro ⟨h,l⟩
    refine ⟨h,fun n => ?_⟩
    obtain ⟨y,hy,a,d⟩ := rules.cut i x h l n
    exact ⟨y,hy,a,fun eq => d (eq ▸ l)⟩

theorem classify (wf : WellFounded r) (rules : Rules r S live) (i : I) :
    stage wf S i = before r S live i := by
  induction i using wf.induction with
  | h i ih =>
    funext x
    apply propext
    rw [stageEq]
    constructor
    · rintro ⟨s,h⟩
      refine ⟨s,?_⟩
      intro j lt
      have d := h j lt
      rw [ih j lt] at d
      exact ((localStep rules j x).mp d).2
    · rintro ⟨s,h⟩
      refine ⟨s,?_⟩
      intro j lt
      rw [ih j lt,localStep rules]
      exact ⟨⟨s,fun k below => h k (rules.trans below lt)⟩,h j lt⟩

def finish (wf : WellFounded r) (S : Stream → Prop) (x : Stream) :=
  S x ∧ ∀ i, D (stage wf S i) x

theorem finalStage (wf : WellFounded r) (rules : Rules r S live) (x : Stream) :
    finish wf S x ↔ S x ∧ ∀ i, live i x := by
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,?_⟩
    intro i
    have d := h i
    rw [classify wf rules i,localStep rules] at d
    exact d.2
  · rintro ⟨s,h⟩
    refine ⟨s,?_⟩
    intro i
    rw [classify wf rules i,localStep rules]
    exact ⟨⟨s,fun j _ => h j⟩,h i⟩

theorem strict (wf : WellFounded r) (rules : Rules r S live)
    (x : Stream) (allLive : S x ∧ ∀ i, live i x) (i : I) :
    ∃ y, stage wf S i y ∧ ¬ D (stage wf S i) y := by
  rw [classify wf rules i]
  obtain ⟨y,h,_,d⟩ := rules.cut i x ⟨allLive.1,fun j _ => allLive.2 j⟩ (allLive.2 i) 0
  exact ⟨y,h,fun e => d ((localStep rules i y).mp e).2⟩

-- Labels are natural numbers, independent of the order of the rows.
-- A stalled lower row bounds BOTH the label and the frame number.
theorem gateBound (i j n count : Nat)
    (gate : i ≤ j+n → j+n ≤ count) :
    j ≤ max i count ∧ n ≤ max i count := by
  by_cases h : i ≤ j+n
  · have := gate h
    omega
  · omega

-- Once a prefix confines the stage to a finite list of possibilities,
-- a longer prefix separates the selected member.
theorem separateList (x : Stream) (ys : List Stream) :
    ∃ n, ∀ y ∈ ys, Agree x y n → x = y := by
  induction ys with
  | nil => exact ⟨0,by simp⟩
  | cons y ys ih =>
    obtain ⟨n,h⟩ := ih
    have one : ∃ k, Agree x y k → x = y := by
      by_cases eq : x = y
      · exact ⟨0,fun _ => eq⟩
      · have diff : ∃ i, x i ≠ y i := by
          apply Classical.byContradiction
          intro no
          exact eq (funext (fun i => Classical.byContradiction (fun ne => no ⟨i,ne⟩)))
        obtain ⟨i,ne⟩ := diff
        exact ⟨i+1,fun a => False.elim (ne (a i (by omega)))⟩
    obtain ⟨k,g⟩ := one
    refine ⟨max k n,?_⟩
    intro z mem a
    rcases List.mem_cons.mp mem with e|e
    · subst z
      exact g (fun j hj => a j (by omega))
    · exact h z e (fun j hj => a j (by omega))

theorem finiteIsolation (P : Stream → Prop) (x : Stream) (m : Nat)
    (ys : List Stream) (bound : ∀ y, P y → Agree x y m → y ∈ ys) :
    ∃ n, ∀ y, P y → Agree x y n → x = y := by
  obtain ⟨k,g⟩ := separateList x ys
  exact ⟨max m k, fun y hy a =>
    g y (bound y hy (fun i hi => a i (by omega))) (fun i hi => a i (by omega))⟩

theorem lastPoint (wf : WellFounded r) (rules : Rules r S live) (p : Stream)
    (hp : S p ∧ ∀ i, live i p)
    (det : ∀ x, S x → (∀ i, live i x) → x = p) :
    finish wf S = (fun x => x = p) ∧ D (finish wf S) = (fun _ => False) := by
  have last : finish wf S = (fun x => x = p) := by
    funext x
    apply propext
    rw [finalStage wf rules]
    exact ⟨fun h => det x h.1 h.2,fun e => e.symm ▸ hp⟩
  refine ⟨last,?_⟩
  rw [last]
  funext x
  apply propext
  refine ⟨fun d => ?_,False.elim⟩
  obtain ⟨y,e,_,ne⟩ := d.2 0
  exact ne (d.1.trans e.symm)

end OrdinalTrace
