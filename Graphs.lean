import Std

namespace Graphs

-- Edge u v says that u is a child of v, the orientation used by WellFounded.
variable {N V : Type} (edge : N → N → Prop) (mem : V → V → Prop) (val : N → V)

def Decodes := ∀ v z, mem z (val v) ↔ ∃ u, edge u v ∧ z = val u

def Matches (R : N → N → Prop) (x y : N) :=
  (∀ u, edge u x → ∃ v, edge v y ∧ R u v) ∧
  (∀ v, edge v y → ∃ u, edge u x ∧ R u v)

def Bisim (R : N → N → Prop) :=
  ∀ x y, R x y → Matches edge R x y

def ExactTable (R : N → N → Prop) :=
  ∀ x y, R x y ↔ Matches edge R x y

def Extensional (m : V → V → Prop) :=
  ∀ x y, (∀ z, m z x ↔ m z y) → x = y

theorem matchValues (d : Decodes edge mem val) (ext : Extensional mem) :
    ExactTable edge (fun x y => val x = val y) := by
  intro x y
  constructor
  · intro eq
    constructor
    · intro u h
      have e := (d x (val u)).mpr ⟨u,h,rfl⟩
      rw [eq] at e
      exact (d y _).mp e
    · intro v h
      have e := (d y (val v)).mpr ⟨v,h,rfl⟩
      rw [← eq] at e
      obtain ⟨u,hu,a⟩ := (d x _).mp e
      exact ⟨u,hu,a.symm⟩
  · rintro ⟨a,b⟩
    apply ext
    intro z
    rw [d x z,d y z]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact a _ hu
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨u,hu,e⟩ := b _ hv
      exact ⟨u,hu,e.symm⟩

theorem bisimSound (wf : WellFounded edge)
    (d : Decodes edge mem val) (ext : Extensional mem)
    (R : N → N → Prop) (b : Bisim edge R) :
    ∀ x y, R x y → val x = val y := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro y xy
    apply (matchValues edge mem val d ext x y).mpr
    obtain ⟨a,c⟩ := b x y xy
    constructor
    · intro u h
      obtain ⟨v,hv,e⟩ := a u h
      exact ⟨v,hv,ih u h v e⟩
    · intro v h
      obtain ⟨u,hu,e⟩ := c v h
      exact ⟨u,hu,ih u hu v e⟩

-- A table can be verified using both directions of the local equations.
-- This avoids negative existential claims for unequal pairs.
theorem tableCorrect (wf : WellFounded edge)
    (d : Decodes edge mem val) (ext : Extensional mem)
    (R : N → N → Prop) (table : ExactTable edge R) :
    ∀ x y, R x y ↔ val x = val y := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro y
    refine ⟨bisimSound edge mem val wf d ext R (fun u v => (table u v).mp) x y,?_⟩
    intro e
    apply (table x y).mpr
    obtain ⟨a,b⟩ := (matchValues edge mem val d ext x y).mp e
    constructor
    · intro u h
      obtain ⟨v,hv,eq⟩ := a _ h
      exact ⟨v,hv,(ih u h v).mpr eq⟩
    · intro v h
      obtain ⟨u,hu,eq⟩ := b _ h
      exact ⟨u,hu,(ih u hu v).mpr eq⟩

theorem memberTest (wf : WellFounded edge) (d : Decodes edge mem val)
    (ext : Extensional mem) (R : N → N → Prop) (t : ExactTable edge R)
    (x y : N) :
    mem (val x) (val y) ↔ ∃ z, edge z y ∧ R x z := by
  simp only [d y,tableCorrect edge mem val wf d ext R t]

end Graphs
