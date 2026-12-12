import Std

namespace Collection

-- Smaller means reducible to. The intended example is hyperarithmetic
-- reducibility with the hyperjump. No totality of the order is required.
structure Scale (R : Type) where
  below : R → R → Prop
  refl : ∀ x, below x x
  trans : ∀ {x y z}, below x y → below y z → below x z
  jump : R → R
  up : ∀ x, below x (jump x)
  strict : ∀ x, ¬ below (jump x) x
  mono : ∀ {x y}, below x y → below (jump x) (jump y)

variable {R : Type} (s : Scale R) (a : R)

def level : Nat → R
  | 0 => a
  | n+1 => s.jump (level n)

def inside (z : R) := ∃ n, s.below z (level s a n)

theorem each (n : Nat) : inside s a (level s a n) :=
  ⟨n,s.refl _⟩

theorem nextInside {x : R} (hx : inside s a x) : inside s a (s.jump x) := by
  obtain ⟨n,h⟩ := hx
  exact ⟨n+1,s.mono h⟩

theorem noCommonBound (z : R) (hz : inside s a z) :
    ¬ ∀ n, s.below (level s a n) z := by
  obtain ⟨k,hk⟩ := hz
  exact fun h => s.strict (level s a k) (s.trans (h (k+1)) hk)

-- An arbitrary chain can overshoot the least available successor.
theorem chainLower (b : Nat → R) (init : s.below a (b 0))
    (grow : ∀ n, s.below (s.jump (b n)) (b (n+1))) :
    ∀ n, s.below (level s a n) (b n) := by
  intro n
  induction n with
  | zero => exact init
  | succ n ih => exact s.trans (s.mono ih) (grow n)

theorem noChainCode (b : Nat → R) (init : s.below a (b 0))
    (grow : ∀ n, s.below (s.jump (b n)) (b (n+1)))
    (z : R) (hz : inside s a z) :
    ¬ ∀ n, s.below (b n) z :=
  fun bound => noCommonBound s a z hz (fun n =>
    s.trans (chainLower s a b init grow n) (bound n))

-- A member of a coded collection may have different extraction indices
-- for different n. This implication never assumes uniform choice.
theorem collectionGap {W : Type} (valid : Nat → W → Prop)
    (codedBy : R → W → Prop)
    (extract : ∀ n w z, valid n w → codedBy z w → s.below (level s a n) z)
    (finite : ∀ n, ∃ w z, valid n w ∧ inside s a z ∧ codedBy z w) :
    (∀ n, ∃ w z, valid n w ∧ inside s a z ∧ codedBy z w) ∧
    ¬ ∃ z, inside s a z ∧ ∀ n, ∃ w, valid n w ∧ codedBy z w := by
  refine ⟨finite,?_⟩
  rintro ⟨z,hz,h⟩
  apply noCommonBound s a z hz
  intro n
  obtain ⟨w,v,c⟩ := h n
  exact extract n w z v c

end Collection

namespace Collection

-- All stages use the same reducibility. Each new operation can recover
-- every finite iterate of the preceding operation on the same input.
structure Ladder (R : Type) where
  below : R → R → Prop
  refl : ∀ x, below x x
  trans : ∀ {x y z}, below x y → below y z → below x z
  op : Nat → R → R
  up : ∀ k x, below x (op k x)
  strict : ∀ k x, ¬ below (op k x) x
  mono : ∀ k {x y}, below x y → below (op k x) (op k y)
  columns : ∀ k x n, below (Nat.repeat (op k) n x) (op (k+1) x)

namespace Ladder

variable {R : Type} (d : Ladder R) (a : R)

def part (k : Nat) (x : R) := ∃ n, d.below x (Nat.repeat (d.op k) n a)
def pool (x : R) := ∃ k, d.part a k x

theorem opLe (j k : Nat) (h : j ≤ k) (x : R) :
    d.below (d.op j x) (d.op k x) := by
  induction h with
  | refl => exact d.refl _
  | step le ih => exact d.trans ih (d.columns _ x 1)

theorem nested (j k : Nat) (h : j ≤ k) (x : R) (hx : d.part a j x) :
    d.part a k x := by
  obtain ⟨n,hn⟩ := hx
  refine ⟨n,d.trans hn ?_⟩
  clear hn
  induction n with
  | zero => exact d.refl _
  | succ n ih =>
    exact d.trans (d.opLe j k h _) (d.mono k ih)

theorem closed (j : Nat) (x : R) (hx : d.pool a x) : d.pool a (d.op j x) := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨n,hn⟩ := d.nested a k (max j k) (Nat.le_max_right _ _) x hk
  exact ⟨max j k,n+1,d.trans (d.opLe j _ (Nat.le_max_left _ _) _) (d.mono _ hn)⟩

theorem outside (k : Nat) : ¬ d.part a k (d.op (k+1) a) := by
  rintro ⟨n,h⟩
  exact d.strict k _ (d.trans (d.columns k a (n+1)) h)

theorem missingJoin :
    (∀ k, d.pool a (d.op k a)) ∧
    ¬ ∃ z, d.pool a z ∧ ∀ k, d.below (d.op k a) z := by
  constructor
  · exact fun k => ⟨k,1,d.refl _⟩
  · rintro ⟨z,⟨k,n,h⟩,all⟩
    exact d.outside a k ⟨n,d.trans (all (k+1)) h⟩

end Ladder
end Collection
