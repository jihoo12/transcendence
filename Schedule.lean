import Std

namespace Schedule

-- A gate offers at most one reset edge. Along a path, "offer" says
-- that this path follows the offered edge at that step.
def count (rank : Nat → Nat) (offer : Nat → Prop) [DecidablePred offer] :
    Nat → Nat
  | 0 => 0
  | n + 1 =>
    let c := count rank offer n
    if offer n ∧ c < rank n then c+1 else c

def Bounded (f : Nat → Nat) := ∃ k, ∀ n, f n ≤ k
def Often (p : Nat → Prop) := ∀ k, ∃ n, k ≤ n ∧ p n

variable (r : Nat → Nat) (o : Nat → Prop) [DecidablePred o]

theorem monoCount : ∀ i j, i ≤ j → count r o i ≤ count r o j := by
  intro i j h
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [count]
    split <;> omega

theorem stable {f : Nat → Nat} (mono : ∀ i j, i ≤ j → f i ≤ f j)
    (h : Bounded f) : ∃ m, ∀ n, m ≤ n → f n = f m := by
  obtain ⟨k,hk⟩ := h
  induction k with
  | zero => exact ⟨0,fun n _ => by have := hk 0; have := hk n; omega⟩
  | succ k ih =>
    by_cases e : ∃ i, f i = k+1
    · obtain ⟨i,hi⟩ := e
      exact ⟨i,fun n h => by have := mono i n h; have := hk n; omega⟩
    · apply ih
      intro n
      have ne : f n ≠ k+1 := fun eq => e ⟨n,eq⟩
      have := hk n
      omega

theorem schedule (mono : ∀ i j, i ≤ j → r i ≤ r j)
    (outside : ¬Bounded r → Often o) :
    Bounded (count r o) ↔ Bounded r := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hu
    obtain ⟨m,hm⟩ := stable (monoCount r o) h
    apply hu
    refine ⟨count r o m, ?_⟩
    intro i
    obtain ⟨n,hn,on'⟩ := outside hu (max i m)
    have hr := mono i n (by omega)
    have e := hm (n+1) (by omega)
    rw [count] at e
    rw [hm n (by omega)] at e
    split at e
    · omega
    · rename_i no
      have := Nat.le_of_not_gt (fun lt => no ⟨on',lt⟩)
      omega
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    intro n
    induction n with
    | zero => simp [count]
    | succ n ih =>
      have := hk n
      rw [count]
      split <;> omega

end Schedule

namespace Schedule

abbrev Stream := Nat → Bool
def Agrees (x y : Stream) (n : Nat) := ∀ i, i < n → x i = y i

-- k n is the least index agreeing with the first n answers of x.
theorem leastMatch (d : Nat → Stream) (x : Stream) (k : Nat → Nat)
    (matchesAt : ∀ n, Agrees x (d (k n)) n)
    (least : ∀ n j, Agrees x (d j) n → k n ≤ j) :
    (∀ i j, i ≤ j → k i ≤ k j) ∧
    (Bounded k ↔ ∃ j, x = d j) ∧
    (¬Bounded k → Often (fun n => x n ≠ d (k n) n)) := by
  have mono : ∀ i j, i ≤ j → k i ≤ k j :=
    fun i j h => least i (k j) (fun t ht => matchesAt j t (by omega))
  refine ⟨mono, ⟨?_,?_⟩, ?_⟩
  · intro h
    obtain ⟨m,hm⟩ := stable mono h
    refine ⟨k m, ?_⟩
    funext i
    have e := matchesAt (m+i+1) i (by omega)
    rwa [hm (m+i+1) (by omega)] at e
  · rintro ⟨j,rfl⟩
    exact ⟨j,fun n => least n j (fun _ _ => rfl)⟩
  · intro hu m
    apply Classical.byContradiction
    intro no
    apply hu
    refine ⟨k m,?_⟩
    intro n
    induction n with
    | zero => exact mono 0 m (Nat.zero_le _)
    | succ n ih =>
      by_cases h : n < m
      · exact mono _ _ h
      have e : x n = d (k n) n :=
        Classical.byContradiction (fun ne => no ⟨n,by omega,ne⟩)
      apply Nat.le_trans _ ih
      apply least
      intro i hi
      by_cases eq : i = n
      · exact eq.symm ▸ e
      · exact matchesAt n i (by omega)

-- Each old hidden pattern stays feasible on both signs of a fresh bit
-- in the child where the reset test fails.
theorem preserve {X P : Type} (old : P → X → Prop) (r u goal : X → Bool)
    (split : ∀ p b, ∃ x, old p x ∧ r x = false ∧ u x = b) :
    ∀ p b, ∃ x, old p x ∧ (r x && goal x) = false ∧ u x = b := by
  intro p b
  obtain ⟨x,h,e,v⟩ := split p b
  exact ⟨x,h,by simp [e],v⟩

-- Unboundedly many resets determine every sentence.
theorem unique {X : Type} (test : Nat → X → Bool) (fiber : X → Prop)
    (sep : ∀ x y, (∀ i, test i x = test i y) → x = y)
    (reset : Nat → Prop) (often : Often reset)
    (fixed : ∀ n, reset n → ∀ i, i ≤ n → ∀ x y,
      fiber x → fiber y → test i x = test i y) :
    ∀ x y, fiber x → fiber y → x = y := by
  intro x y hx hy
  apply sep
  intro i
  obtain ⟨n,h,r⟩ := often i
  exact fixed n r i h x y hx hy

end Schedule

namespace Schedule

theorem prescribed (d : Nat → Stream) (x : Stream) (k : Nat → Nat)
    (matchAt : ∀ n, Agrees x (d (k n)) n)
    (least : ∀ n j, Agrees x (d j) n → k n ≤ j)
    (r : Nat → Nat) (mono : ∀ i j, i ≤ j → r i ≤ r j)
    (included : ∀ j, x = d j → Bounded r) :
    Bounded (count r (fun n => x n ≠ d (k n) n)) ↔ Bounded r := by
  obtain ⟨_,iffK,offers⟩ := leastMatch d x k matchAt least
  apply schedule _ _ mono
  intro hu
  apply offers
  intro hk
  obtain ⟨j,e⟩ := iffK.mp hk
  exact hu (included j e)

end Schedule
