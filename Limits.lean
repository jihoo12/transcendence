import Std

namespace Limits

abbrev Bits := Nat → Bool
abbrev ArrayCode := Nat → Bits

def settles (x : Bits) (b : Bool) := ∃ k, ∀ i, k ≤ i → x i = b

def approx (z : ArrayCode) (b : Bits) := ∀ e, settles (z e) (b e)

-- A tagged finite observation records its tag, length and prescribed bits.
structure Request where
  tag : Nat
  len : Nat
  bits : Bits

def patch (r : Request) (x : Bits) : Bits :=
  fun i => if i < r.len then r.bits i else x i

theorem stable (r : Request) {x : Bits} {b : Bool} (h : settles x b) :
    settles (patch r x) b := by
  obtain ⟨k,hk⟩ := h
  refine ⟨max k r.len,?_⟩
  intro i hi
  have ht := Nat.le_trans (Nat.le_max_right k r.len) hi
  simp [patch, Nat.not_lt.mpr ht, hk i (Nat.le_trans (Nat.le_max_left _ _) hi)]

theorem unique {x : Bits} {b c : Bool} (l : settles x b) (r : settles x c) :
    b = c := by
  obtain ⟨i,hi⟩ := l
  obtain ⟨j,hj⟩ := r
  exact (hi _ (Nat.le_max_left i j)).symm.trans (hj _ (Nat.le_max_right i j))

structure Layout where
  req : Nat → Request
  tagAt : Bits → Nat → Prop
  requested : ∀ e, ∃ n, (req n).tag = e
  tagged : ∀ n x, tagAt (patch (req n) x) (req n).tag
  unambiguous : ∀ x e f, tagAt x e → tagAt x f → e = f

variable (d : Layout)

def dense (z : ArrayCode) :=
  ∀ n, ∃ j, ∀ i, i < (d.req n).len → z j i = (d.req n).bits i

def valid (z : ArrayCode) (b : Bits) :=
  ∀ j, ∃ e, d.tagAt (z j) e ∧ settles (z j) (b e)

def expand (z : ArrayCode) : ArrayCode :=
  fun n => patch (d.req n) (z (d.req n).tag)

theorem produce {z : ArrayCode} {b : Bits} (h : approx z b) :
    dense d (expand d z) ∧ valid d (expand d z) b := by
  constructor
  · intro n
    refine ⟨n,?_⟩
    intro i hi
    simp [expand,patch,hi]
  · exact fun n => ⟨_,d.tagged n _, stable _ (h _)⟩

theorem allTags {z : ArrayCode} (h : dense d z) :
    ∀ e, ∃ j, d.tagAt (z j) e := by
  intro e
  obtain ⟨n,rfl⟩ := d.requested e
  obtain ⟨j,m⟩ := h n
  have eq : patch (d.req n) (z j) = z j := by
    funext i
    by_cases hi : i < (d.req n).len
    · simp [patch,hi,m i hi]
    · simp [patch,hi]
  exact ⟨j,eq ▸ d.tagged n (z j)⟩

theorem read {z : ArrayCode} {b : Bits} (h : valid d z b)
    (select : Nat → Nat) (hits : ∀ e, d.tagAt (z (select e)) e) :
    approx (fun e => z (select e)) b := by
  intro e
  obtain ⟨f,hf,lim⟩ := h (select e)
  have he := d.unambiguous _ _ _ hf (hits e)
  exact he ▸ lim

end Limits
