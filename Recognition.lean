import Std

namespace Recognition

abbrev Bits := Nat → Bool
abbrev Test := Bits → Prop

structure Cylinder where
  size : Nat
  prefixBits : Bits

def InC (p : Cylinder) (y : Bits) : Prop :=
  ∀ i, i < p.size → y i = p.prefixBits i

def Refines (q p : Cylinder) : Prop := ∀ y, InC q y → InC p y

def patch (p : Cylinder) (x : Bits) : Bits :=
  fun i => if i < p.size then p.prefixBits i else x i

theorem patchIn (p : Cylinder) (x : Bits) : InC p (patch p x) := by
  intro i hi
  simp [patch,hi]

def twist (n : Nat) (x y : Bits) : Bits :=
  fun i => if i < n then y i else Bool.xor (y i) (x (i - n))

def read (n : Nat) (y z : Bits) : Bits :=
  fun i => Bool.xor (y (n + i)) (z (n + i))

theorem twistIn (p : Cylinder) (x y : Bits) (h : InC p y) :
    InC p (twist p.size x y) := by
  intro i hi
  simp [twist,hi,h i hi]

theorem recover (n : Nat) (x y : Bits) : read n y (twist n x y) = x := by
  funext i
  have h : ¬ n + i < n := by omega
  have e : n + i - n = i := by omega
  simp only [read,twist,ite_eq_right h,e]
  cases y (n+i) <;> cases x i <;> rfl

-- All hypotheses concern one fixed world and its accessible records.
structure World where
  member : Test
  can : Test
  missing : ∃ x, member x ∧ ¬ can x
  finite : ∀ p, member (patch p (fun _ => false)) ∧ can (patch p (fun _ => false))
  edit : ∀ p x, member x → member (patch p x)
  undo : ∀ p x, can (patch p x) → can x
  translate : ∀ n x y, member x → member y → member (twist n x y)
  extract : ∀ n y z, can y → can z → can (read n y z)

variable (w : World)

def Mixed (p : Cylinder) (g : Test) : Prop :=
  (∃ y, w.member y ∧ InC p y ∧ g y ∧ w.can y) ∧
  (∃ z, w.member z ∧ InC p z ∧ g z ∧ ¬ w.can z)

theorem finiteMixed (p : Cylinder) : Mixed w p (fun _ => True) := by
  obtain ⟨x,hx,nx⟩ := w.missing
  exact ⟨⟨_,(w.finite p).1,patchIn _ _,trivial,(w.finite p).2⟩,
         ⟨_,w.edit p x hx,patchIn _ _,trivial,fun h => nx (w.undo p _ h)⟩⟩

-- These two inputs are furnished by effective Baire search.
theorem mixedBySearch (p : Cylinder) (g : Test)
    (single : ∃ y, w.member y ∧ InC p y ∧ g y ∧ w.can y)
    (paired : ∀ x, w.member x →
      ∃ y, w.member y ∧ InC p y ∧ g y ∧ g (twist p.size x y)) :
    Mixed w p g := by
  refine ⟨single,?_⟩
  obtain ⟨x,hx,nx⟩ := w.missing
  obtain ⟨y,hy,cy,gy,gt⟩ := paired x hx
  by_cases h : w.can y
  · refine ⟨_,w.translate p.size x y hx hy,twistIn p x y cy,gt,?_⟩
    intro ht
    have a := w.extract p.size _ _ h ht
    rw [recover] at a
    exact nx a
  · exact ⟨y,hy,cy,gy,h⟩

-- Large p g means g is an effective dense G-delta on cylinder p.
-- A test either holds on a smaller cylinder or has large complement.
structure Residual where
  large : Cylinder → Test → Prop
  full : ∀ p, large p (fun _ => True)
  restrict : ∀ p q g, Refines q p → large p g → large q g
  both : ∀ p g h, large p g → large p h → large p (fun y => g y ∧ h y)

variable (d : Residual)

def DecidablePiece (t : Test) : Prop :=
  ∀ p, (∃ q, Refines q p ∧ ∀ y, InC q y → t y) ∨ d.large p (fun y => ¬ t y)

theorem finiteRefinement (ts : List Test) (ok : ∀ t ∈ ts, DecidablePiece d t)
    (p : Cylinder) :
    ∃ q g, Refines q p ∧ d.large q g ∧
      ∀ x y, InC q x → InC q y → g x → g y → ∀ t ∈ ts, (t x ↔ t y) := by
  induction ts generalizing p with
  | nil => exact ⟨p,_,fun _ h => h,d.full p,by simp⟩
  | cons t ts ih =>
    have tail : ∀ u ∈ ts, DecidablePiece d u :=
      fun u hu => ok u (List.mem_cons_of_mem _ hu)
    rcases ok t (by simp) p with ⟨r,sub,yes⟩ | no
    · obtain ⟨q,g,qr,h,f⟩ := ih tail r
      refine ⟨q,g,fun z hz => sub z (qr z hz),h,?_⟩
      intro x y cx cy gx gy u hu
      rcases List.mem_cons.mp hu with rfl | a
      · exact ⟨fun _ => yes y (qr y cy),fun _ => yes x (qr x cx)⟩
      · exact f x y cx cy gx gy u a
    · obtain ⟨q,g,qp,h,f⟩ := ih tail p
      refine ⟨q,_,qp,d.both _ _ _ h (d.restrict p q _ qp no),?_⟩
      intro x y cx cy gx gy u hu
      rcases List.mem_cons.mp hu with rfl | a
      · exact ⟨fun e => False.elim (gx.2 e),fun e => False.elim (gy.2 e)⟩
      · exact f x y cx cy gx.1 gy.1 u a

theorem noClassification
    (mix : ∀ p g, d.large p g → Mixed w p g)
    (ts : List Test) (ok : ∀ t ∈ ts, DecidablePiece d t) (p : Cylinder) :
    ¬ ∀ x y, w.member x → w.member y → InC p x → InC p y →
      (∀ t ∈ ts, t x ↔ t y) → (w.can x ↔ w.can y) := by
  intro classify
  obtain ⟨q,g,sub,h,agree⟩ := finiteRefinement d ts ok p
  obtain ⟨⟨x,mx,cx,gx,ax⟩,⟨y,my,cy,gy,ny⟩⟩ := mix q g h
  exact ny ((classify x y mx my (sub x cx) (sub y cy)
    (agree x y cx cy gx gy)).mp ax)

end Recognition
