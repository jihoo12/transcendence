import Std

namespace Contexts

-- The input relations represent allowed finite certificates. Every
-- query has certificates of exactly one sign, possibly many of that sign.
structure Certificate (Q W : Type) where
  verify : Q → W → Bool → Prop
  total : ∀ q, ∃ w b, verify q w b
  agree : ∀ q w v b c, verify q w b → verify q v c → b = c

namespace Certificate
variable {Q W U V : Type} (c : Certificate Q W)

noncomputable def output (q : Q) :=
  Classical.choose (show ∃ b, ∃ w, c.verify q w b from by
    obtain ⟨w,b,h⟩ := c.total q
    exact ⟨b,w,h⟩)

theorem produces (q : Q) : ∃ w, c.verify q w (c.output q) := by
  unfold output
  exact Classical.choose_spec (p := fun b => ∃ w, c.verify q w b) _

theorem reads {q w b} (h : c.verify q w b) : b = c.output q := by
  obtain ⟨v,k⟩ := c.produces q
  exact c.agree _ _ _ _ _ h k

def restrictTo (tag : U → Q) : Certificate U W where
  verify q := c.verify (tag q)
  total q := c.total (tag q)
  agree q := c.agree (tag q)

theorem readsSection (tag : U → Q) (q : U) :
    (c.restrictTo tag).output q = c.output (tag q) := by
  obtain ⟨w,h⟩ := (c.restrictTo tag).produces q
  exact c.reads (q := tag q) (w := w) h

def pair (d : Certificate U V) : Certificate (Sum Q U) (Sum W V) where
  verify q w b := match q,w with
    | .inl x,.inl t => c.verify x t b
    | .inr y,.inr v => d.verify y v b
    | _,_ => False
  total q := by
    cases q with
    | inl x =>
      obtain ⟨w,b,h⟩ := c.total x
      exact ⟨.inl w,b,h⟩
    | inr y =>
      obtain ⟨v,b,h⟩ := d.total y
      exact ⟨.inr v,b,h⟩
  agree q u v b a := by
    cases q <;> cases u <;> cases v <;> simp
    · exact fun l r => c.agree _ _ _ _ _ l r
    · exact fun l r => d.agree _ _ _ _ _ l r

theorem pairLeft (d : Certificate U V) (x : Q) :
    (c.pair d).output (.inl x) = c.output x := by
  obtain ⟨w,h⟩ := c.produces x
  exact ((c.pair d).reads (q := .inl x) (w := .inl w) h).symm

theorem pairRight (d : Certificate U V) (y : U) :
    (c.pair d).output (.inr y) = d.output y := by
  obtain ⟨v,h⟩ := d.produces y
  exact ((c.pair d).reads (q := .inr y) (w := .inr v) h).symm

end Certificate

structure Directed (T : Type) where
  le : T → T → Prop
  common : ∀ s t, ∃ u, le s u ∧ le t u
  trans : ∀ s t u, le s t → le t u → le s u

namespace Directed
variable {T Q : Type} (d : Directed T)

def settles (A : Q → T → Bool) (X : Q → Bool) :=
  ∀ x, ∃ s, ∀ t, d.le s t → A x t = X x

theorem unique {A : Q → T → Bool} {X Y : Q → Bool}
    (h : d.settles A X) (g : d.settles A Y) : X = Y := by
  funext x
  obtain ⟨s,b⟩ := h x
  obtain ⟨t,c⟩ := g x
  obtain ⟨u,l,r⟩ := d.common s t
  exact (b u l).symm.trans (c u r)

theorem simultaneous (start : T) {A : Q → T → Bool} {X : Q → Bool}
    (h : d.settles A X) (questions : List Q) :
    ∃ s, ∀ t, d.le s t → ∀ x ∈ questions, A x t = X x := by
  induction questions with
  | nil => exact ⟨start,by simp⟩
  | cons x xs ih =>
    obtain ⟨s,f⟩ := h x
    obtain ⟨u,g⟩ := ih
    obtain ⟨v,m,n⟩ := d.common s u
    refine ⟨v,?_⟩
    intro t k y j
    rcases List.mem_cons.mp j with rfl | a
    · exact f t (d.trans s v t m k)
    · exact g t (d.trans u v t n k) _ a

end Directed

-- Abstract token domain. 'Local' is the permitted fragment of induction.
structure Frame (T : Type) where
  empty : T
  adjoin : T → T → T
  covers : T → T → Prop
  envelope : ∀ z, ∃ d, covers d z ∧ covers d empty ∧
    ∀ x y, covers d (adjoin x y) → covers d x ∧ covers d y
  Local : (T → Prop) → Prop
  induction : ∀ q, Local q → q empty →
    (∀ x y, q x → q y → q (adjoin x y)) → ∀ z, q z

namespace Frame
variable {T : Type} (f : Frame T)

theorem transfer (p : T → Prop)
    (snapshots : ∀ d, ∃ b : T → Bool,
      f.Local (fun x => f.covers d x → b x = true) ∧
      ∀ x, f.covers d x → (b x = true ↔ p x))
    (base : p f.empty)
    (step : ∀ x y, p x → p y → p (f.adjoin x y)) (z : T) :
    p z := by
  obtain ⟨d,hz,h0,down⟩ := f.envelope z
  obtain ⟨b,small,correct⟩ := snapshots d
  apply (correct z hz).mp
  refine f.induction _ small (fun _ => (correct _ h0).mpr base) ?_ z hz
  intro x y hx hy inside
  obtain ⟨u,v⟩ := down _ _ inside
  exact (correct _ inside).mpr
    (step _ _ ((correct _ u).mp (hx u)) ((correct _ v).mp (hy v)))

end Frame
end Contexts
