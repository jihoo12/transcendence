import Std

namespace Orders

-- Lists represent finite sets. All subsequent comparisons use membership.
structure Basis (R G : Type) where
  gen : G → R
  base : R → R → Prop
  combine : R → R → R
  cover : R → List G → Prop
  finite : ∀ x, ∃ s, cover x s
  enlarge : ∀ x s t, cover x s → s ⊆ t → cover x t
  meet : ∀ x s t, cover x s → cover x t → ∃ u, cover x u ∧ u ⊆ s ∧ u ⊆ t
  single : ∀ g s, cover (gen g) s ↔ g ∈ s
  inherit : ∀ x y s, base x y → cover y s → cover x s
  both : ∀ x y s, cover (combine x y) s ↔ cover x s ∧ cover y s

structure Lattice (L : Type) where
  le : L → L → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  anti : ∀ {a b}, le a b → le b a → a = b
  bottom : L
  least : ∀ a, le bottom a
  join : L → L → L
  lub : ∀ a b c, le (join a b) c ↔ le a c ∧ le b c

variable {R G L : Type}

namespace Basis
variable (b : Basis R G)

theorem leastSize (x : R) :
    ∃ s, b.cover x s ∧ ∀ t, b.cover x t → s.length ≤ t.length := by
  obtain ⟨s,h⟩ := b.finite x
  suffices ∀ k, (∃ r, b.cover x r ∧ r.length = k) →
      ∃ s, b.cover x s ∧ ∀ t, b.cover x t → s.length ≤ t.length from
    this _ ⟨s,h,rfl⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro ⟨r,c,eq⟩
    by_cases h : ∃ t, b.cover x t ∧ t.length < k
    · obtain ⟨t,f,lt⟩ := h
      exact ih _ lt ⟨t,f,rfl⟩
    · exact ⟨r,c,fun t d => eq.symm ▸ Nat.le_of_not_gt (fun lt => h ⟨t,d,lt⟩)⟩

noncomputable def support (x : R) := Classical.choose (b.leastSize x)

theorem supports (x : R) : b.cover x (b.support x) :=
  (Classical.choose_spec (b.leastSize x)).1

theorem least (x : R) (t : List G) (h : b.cover x t) : b.support x ⊆ t := by
  classical
  let s := b.support x
  let p : G → Bool := fun a => decide (a ∈ t)
  obtain ⟨u,c,l,r⟩ := b.meet x s t (b.supports x) h
  have inc : u ⊆ s.filter p := by
    intro a ha
    exact List.mem_filter.mpr ⟨l ha,decide_eq_true (r ha)⟩
  have bound : s.length ≤ (s.filter p).length :=
    (Classical.choose_spec (b.leastSize x)).2 _ (b.enlarge x _ _ c inc)
  have eq := Nat.le_antisymm (List.length_filter_le p s) bound
  intro g hg
  exact of_decide_eq_true (List.length_filter_eq_length_iff.mp eq g hg)

theorem supportMono {x y : R} (h : b.base x y) :
    b.support x ⊆ b.support y :=
  b.least x _ (b.inherit _ _ _ h (b.supports y))

theorem generator (g i : G) : i ∈ b.support (b.gen g) ↔ i = g := by
  constructor
  · intro h
    exact List.mem_singleton.mp
      (b.least _ [g] ((b.single _ _).mpr (by simp)) h)
  · rintro rfl
    exact (b.single _ _).mp (b.supports _)

theorem unionLaw (x y : R) (i : G) :
    i ∈ b.support (b.combine x y) ↔ i ∈ b.support x ∨ i ∈ b.support y := by
  constructor
  · intro hi
    have c : b.cover (b.combine x y) (b.support x ++ b.support y) :=
      (b.both _ _ _).mpr
        ⟨b.enlarge _ _ _ (b.supports x) (List.subset_append_left _ _),
         b.enlarge _ _ _ (b.supports y) (List.subset_append_right _ _)⟩
    exact List.mem_append.mp (b.least _ _ c hi)
  · have c := (b.both x y _).mp (b.supports _)
    exact fun h => h.elim (fun a => b.least x _ c.1 a) (fun a => b.least y _ c.2 a)

end Basis

namespace Lattice
variable (d : Lattice L) (tag : G → L)

def value : List G → L
  | [] => d.bottom
  | g :: rest => d.join (tag g) (value rest)

theorem universal (s : List G) (z : L) :
    d.le (d.value tag s) z ↔ ∀ i ∈ s, d.le (tag i) z := by
  induction s with
  | nil => exact ⟨fun _ _ a => False.elim (List.not_mem_nil a),fun _ => d.least _⟩
  | cons g s ih =>
    rw [value,d.lub,ih]
    constructor
    · rintro ⟨a,r⟩ i hi
      rcases List.mem_cons.mp hi with rfl | u
      · exact a
      · exact r i u
    · exact fun h => ⟨h _ (by simp),fun i a => h i (by simp [a])⟩

variable (b : Basis R G)

noncomputable def rankOf (x : R) := d.value tag (b.support x)

def access (x y : R) := d.le (d.rankOf tag b x) (d.rankOf tag b y)

theorem grade (g : G) : d.rankOf tag b (b.gen g) = tag g := by
  apply d.anti
  · apply (d.universal _ _ _).mpr
    intro i h
    have e := (b.generator g i).mp h
    subst i
    exact d.refl _
  · exact (d.universal tag (b.support (b.gen g)) _).mp
      (d.refl _) g ((b.generator g g).mpr rfl)

theorem monotone {x y : R} (h : b.base x y) : d.access tag b x y := by
  apply (d.universal _ _ _).mpr
  intro i hi
  exact (d.universal tag (b.support y) _).mp (d.refl _) i (b.supportMono h hi)

theorem joinLaw (x y : R) :
    d.rankOf tag b (b.combine x y) = d.join (d.rankOf tag b x) (d.rankOf tag b y) := by
  have eq : ∀ z, d.le (d.rankOf tag b (b.combine x y)) z ↔
       d.le (d.join (d.rankOf tag b x) (d.rankOf tag b y)) z := by
    intro z
    unfold rankOf
    rw [d.lub,d.universal,d.universal,d.universal]
    constructor
    · intro h
      exact ⟨fun i a => h i ((b.unionLaw _ _ _).mpr (Or.inl a)),
        fun i a => h i ((b.unionLaw _ _ _).mpr (Or.inr a))⟩
    · rintro ⟨p,q⟩ i u
      exact ((b.unionLaw _ _ _).mp u).elim (p i) (q i)
  exact d.anti ((eq _).mpr (d.refl _)) ((eq _).mp (d.refl _))

theorem sameDegree (x y : R) :
    d.access tag b x y ∧ d.access tag b y x ↔
      d.rankOf tag b x = d.rankOf tag b y := by
  unfold access
  constructor
  · exact fun h => d.anti h.1 h.2
  · intro h
    rw [h]
    exact ⟨d.refl _,d.refl _⟩

theorem represent (onto : ∀ a, ∃ g, tag g = a) (a : L) :
    ∃ x, d.rankOf tag b x = a := by
  obtain ⟨g,rfl⟩ := onto a
  exact ⟨_,d.grade tag b g⟩

theorem escapes (u : Nat → G) (h : ∀ a, ∃ n, ¬ d.le (tag (u n)) a)
    (x : R) : ∃ n, ¬ d.access tag b (b.gen (u n)) x := by
  obtain ⟨n,t⟩ := h (d.rankOf tag b x)
  exact ⟨n,by unfold access; rw [d.grade]; exact t⟩

end Lattice
end Orders
