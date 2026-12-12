import Std

namespace Generic

-- Atomic formulas below are already interpreted at their real and number
-- arguments. Only the instances from a countable syntax are used in the paper.
inductive Formula (R : Type) where
  | atom (p : Prop)
  | both (left right : Formula R)
  | neg (sub : Formula R)
  | natEx (f : Nat → Formula R)
  | realEx (f : R → Formula R)

structure Frame (P R : Type) where
  ext : P → P → Prop
  refl : ∀ p, ext p p
  trans : ∀ {p q r}, ext p q → ext q r → ext p r
  has : P → R → Prop
  persist : ∀ {p q x}, ext p q → has p x → has q x

namespace Frame
variable {P R : Type} (d : Frame P R)

def forces : Formula R → P → Prop
  | .atom a, _ => a
  | .both u v, p => forces u p ∧ forces v p
  | .neg u, p => ∀ q, d.ext p q → ¬ forces u q
  | .natEx f, p => ∃ n, forces (f n) p
  | .realEx f, p => ∃ x, d.has p x ∧ forces (f x) p

theorem mono (a : Formula R) {p q : P} (h : d.ext p q) :
    d.forces a p → d.forces a q := by
  induction a with
  | atom _ => exact fun t => t
  | both _ _ i j => exact fun t => ⟨i t.1,j t.2⟩
  | neg _ _ => exact fun t r g => t r (d.trans h g)
  | natEx _ i =>
    rintro ⟨n,t⟩
    exact ⟨n,i n t⟩
  | realEx _ i =>
    rintro ⟨x,g,t⟩
    exact ⟨x,d.persist h g,i x t⟩

theorem decideDense (a : Formula R) (p : P) :
    ∃ q, d.ext p q ∧ (d.forces a q ∨ d.forces (.neg a) q) := by
  by_cases e : ∃ q, d.ext p q ∧ d.forces a q
  · obtain ⟨q,g,h⟩ := e
    exact ⟨q,g,Or.inl h⟩
  · exact ⟨p,d.refl p,Or.inr (fun q g h => e ⟨q,g,h⟩)⟩

variable (c : Nat → P)

def member (x : R) := ∃ i, d.has (c i) x

def truth : Formula R → Prop
  | .atom a => a
  | .both u v => truth u ∧ truth v
  | .neg u => ¬ truth u
  | .natEx f => ∃ n, truth (f n)
  | .realEx f => ∃ x, d.member c x ∧ truth (f x)

-- Decisions are required only for parameters present in the union.
def covered : Formula R → Prop
  | .atom _ => True
  | .both u v => covered u ∧ covered v
  | .neg u => covered u ∧ ∃ i, d.forces u (c i) ∨ d.forces (.neg u) (c i)
  | .natEx f => ∀ n, covered (f n)
  | .realEx f => ∀ x, d.member c x → covered (f x)

def Chain := ∀ i j, i ≤ j → d.ext (c i) (c j)

theorem truthLemma (h : d.Chain c) (a : Formula R) (ok : d.covered c a) :
    d.truth c a ↔ ∃ i, d.forces a (c i) := by
  induction a with
  | atom a =>
    exact ⟨fun t => ⟨0,t⟩,fun ⟨_,t⟩ => t⟩
  | both u v iu iv =>
    constructor
    · rintro ⟨l,r⟩
      obtain ⟨i,t⟩ := (iu ok.1).mp l
      obtain ⟨j,s⟩ := (iv ok.2).mp r
      exact ⟨max i j,d.mono u (h _ _ (Nat.le_max_left i j)) t,
        d.mono v (h _ _ (Nat.le_max_right i j)) s⟩
    · rintro ⟨i,t,s⟩
      exact ⟨(iu ok.1).mpr ⟨i,t⟩,(iv ok.2).mpr ⟨i,s⟩⟩
  | neg u iu =>
    constructor
    · intro no
      obtain ⟨i,t|s⟩ := ok.2
      · exact False.elim (no ((iu ok.1).mpr ⟨i,t⟩))
      · exact ⟨i,s⟩
    · rintro ⟨i,t⟩ s
      obtain ⟨j,g⟩ := (iu ok.1).mp s
      exact t _ (h _ _ (Nat.le_max_left i j))
        (d.mono u (h _ _ (Nat.le_max_right i j)) g)
  | natEx f ih =>
    constructor
    · rintro ⟨n,t⟩
      obtain ⟨i,g⟩ := (ih n (ok n)).mp t
      exact ⟨i,n,g⟩
    · rintro ⟨i,n,t⟩
      exact ⟨n,(ih n (ok n)).mpr ⟨i,t⟩⟩
  | realEx f ih =>
    constructor
    · rintro ⟨x,hx,t⟩
      obtain ⟨i,g⟩ := (ih x (ok x hx)).mp t
      obtain ⟨j,m⟩ := hx
      exact ⟨max i j,x,d.persist (h _ _ (Nat.le_max_right i j)) m,
        d.mono (f x) (h _ _ (Nat.le_max_left i j)) g⟩
    · rintro ⟨i,x,m,t⟩
      have hx : d.member c x := ⟨i,m⟩
      exact ⟨x,hx,(ih x (ok x hx)).mpr ⟨i,t⟩⟩

-- Cylinders are arbitrary external tests on reals. A sequence is itself
-- a real, and the application supplies its column projection.
variable {S : Type} (hit : S → R → Prop) (col : R → Nat → R)
  (test : R → Formula R)

def blocked (p : P) : Prop :=
  ∃ s, ∀ q, d.ext p q → ∀ x, d.has q x → hit s x → ¬ d.forces (test x) q

def supplied (p : P) : Prop :=
  ∃ z, d.has p z ∧ (∀ s, ∃ i, hit s (col z i)) ∧
    ∀ i, d.has p (col z i) ∧ d.forces (test (col z i)) p

theorem denseInUnion (chain : d.Chain c)
    (cover : ∀ x, d.member c x → d.covered c (test x))
    (met : ∃ i, d.blocked hit test (c i) ∨ d.supplied hit col test (c i))
    (dense : ∀ s, ∃ x, d.member c x ∧ hit s x ∧ d.truth c (test x)) :
    ∃ z, d.member c z ∧ (∀ s, ∃ i, hit s (col z i)) ∧
      ∀ i, d.member c (col z i) ∧ d.truth c (test (col z i)) := by
  obtain ⟨i,⟨s,stop⟩ | ⟨z,hz,hits,cert⟩⟩ := met
  · obtain ⟨x,hx,hs,t⟩ := dense s
    obtain ⟨j,f⟩ := (d.truthLemma c chain _ (cover x hx)).mp t
    obtain ⟨k,m⟩ := hx
    have step := chain j (max i (max j k))
      (Nat.le_trans (Nat.le_max_left j k) (Nat.le_max_right _ _))
    have avail := chain k (max i (max j k))
      (Nat.le_trans (Nat.le_max_right j k) (Nat.le_max_right _ _))
    exact False.elim (stop _ (chain i _ (Nat.le_max_left _ _)) x
      (d.persist avail m) hs (d.mono _ step f))
  · refine ⟨z,⟨i,hz⟩,hits,?_⟩
    intro n
    have m : d.member c (col z n) := ⟨i,(cert n).1⟩
    exact ⟨m,(d.truthLemma c chain _ (cover _ m)).mpr ⟨i,(cert n).2⟩⟩

end Frame
end Generic
