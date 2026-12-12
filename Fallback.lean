import Std

namespace Fallback

abbrev Bits := Nat → Bool

def tail (x : Bits) (b : Nat) : Bits := fun i => x (b + i)

-- The number of tests completed strictly before time t.
def count (mark : Bits) : Nat → Nat
  | 0 => 0
  | t + 1 => count mark t + if mark t then 1 else 0

def start (mark : Bits) (b : Nat) : Prop :=
  b = 0 ∨ ∃ t, b = t + 1 ∧ mark t = true

def quiet (mark : Bits) (b n : Nat) : Prop :=
  ∀ i, i < n → mark (b + i) = false

-- U n x tests the first n bits. Checks at success times are supplied
-- separately, since they may also depend on projected input tracks.
structure Legal (U : Nat → Bits → Prop) (test : Nat → Nat → Prop)
    (mark fill : Bits) : Prop where
  success : ∀ t, mark t = true → test (count mark t) t
  waits : ∀ b n, start mark b → quiet mark b n → U n (tail fill b)

theorem unchanged (mark : Bits) (b n : Nat) (q : quiet mark b n) :
    count mark (b + n) = count mark b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i hi => q i (by omega))
    rw [← Nat.add_assoc, count, h, q n (by omega)]
    simp

theorem first (p : Nat → Prop) (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ i, i < n → ¬ p i := by
  obtain ⟨n,hn⟩ := h
  suffices ∀ j, p j → ∃ n, p n ∧ ∀ i, i < n → ¬ p i from this n hn
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro h
    by_cases e : ∃ i, i < j ∧ p i
    · obtain ⟨i,lt,hp⟩ := e
      exact ih i lt hp
    · exact ⟨j,h,fun i lt hp => e ⟨i,lt,hp⟩⟩

variable {U : Nat → Bits → Prop} {test : Nat → Nat → Prop}
    {mark fill : Bits}

-- Only the available tails have to fail to be paths. The full ambient
-- space may contain paths that do not occur among those tails.
theorem sound (ok : Legal U test mark fill)
    (noTail : ∀ b, ¬ ∀ n, U n (tail fill b)) :
    ∀ k, ∃ t, test k t := by
  have next : ∀ b, start mark b → ∃ n, quiet mark b n ∧ mark (b + n) = true := by
    intro b hb
    have has : ∃ i, mark (b + i) = true := by
      apply Classical.byContradiction
      intro no
      apply noTail b
      intro n
      apply ok.waits b n hb
      intro i _
      cases e : mark (b + i) with
      | false => rfl
      | true => exact False.elim (no ⟨i,e⟩)
    obtain ⟨n,h,least⟩ := first _ has
    refine ⟨n,?_,h⟩
    intro i hi
    cases e : mark (b + i) with
    | false => rfl
    | true => exact False.elim (least i hi e)
  have reach : ∀ k, ∃ b, start mark b ∧ count mark b = k := by
    intro k
    induction k with
    | zero => exact ⟨0,Or.inl rfl,rfl⟩
    | succ k ih =>
      obtain ⟨b,hb,hc⟩ := ih
      obtain ⟨n,q,yes⟩ := next b hb
      refine ⟨b + n + 1,Or.inr ⟨_,rfl,yes⟩,?_⟩
      rw [count, unchanged mark b n q, hc, yes]
      simp
  intro k
  obtain ⟨b,hb,hc⟩ := reach k
  obtain ⟨n,q,yes⟩ := next b hb
  have h := ok.success (b + n) yes
  rw [unchanged mark b n q, hc] at h
  exact ⟨_,h⟩

-- A proposed increasing schedule supplies the end of each wait.
def beginAt (stop : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => stop k + 1

def indexAt (stop : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => indexAt stop t + if stop (indexAt stop t) = t then 1 else 0

def flags (stop : Nat → Nat) : Bits := fun t => decide (stop (indexAt stop t) = t)

def filler (stop : Nat → Nat) (block : Nat → Bits) : Bits :=
  fun t => block (indexAt stop t) (t - beginAt stop (indexAt stop t))

theorem index_count (stop : Nat → Nat) (t : Nat) :
    indexAt stop t = count (flags stop) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [indexAt,count,← ih]
    simp [flags]

theorem time_bound (stop : Nat → Nat) (inc : ∀ k, stop k < stop (k+1)) (t : Nat) :
    t ≤ stop (indexAt stop t) := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [indexAt]
    by_cases e : stop (indexAt stop t) = t
    · rw [ite_eq_left e]
      have h := inc (indexAt stop t)
      omega
    · simp only [ite_eq_right e, Nat.add_zero]
      omega

theorem begin_eq (stop : Nat → Nat) (b : Nat) (hb : start (flags stop) b) :
    beginAt stop (indexAt stop b) = b := by
  rcases hb with rfl | ⟨t,rfl,h⟩
  · rfl
  · have e : stop (indexAt stop t) = t := by simpa [flags] using h
    rw [indexAt,ite_eq_left e,beginAt,e]

theorem complete (stop : Nat → Nat) (inc : ∀ k, stop k < stop (k+1))
    (pass : ∀ k, test k (stop k)) (block : Nat → Bits)
    (nodes : ∀ k n, n ≤ stop k - beginAt stop k → U n (block k))
    (samePrefix : ∀ n (x y : Bits), (∀ i, i < n → x i = y i) → U n x → U n y) :
    Legal U test (flags stop) (filler stop block) := by
  constructor
  · intro t h
    have e : stop (indexAt stop t) = t := by simpa [flags] using h
    rw [← index_count]
    have ok := pass (indexAt stop t)
    rw [e] at ok
    exact ok
  · intro b n hb q
    have constIndex : ∀ i, i ≤ n → indexAt stop (b+i) = indexAt stop b := by
      intro i hi
      rw [index_count,index_count]
      exact unchanged _ _ _ (fun j hj => q j (by omega))
    have hb' := begin_eq stop b hb
    have le := time_bound stop inc (b+n)
    rw [constIndex n (Nat.le_refl _)] at le
    apply samePrefix n (block (indexAt stop b))
    · intro i hi
      simp [tail,filler,constIndex i (by omega),hb']
    · apply nodes
      omega

theorem realize
    (eventual : ∀ k b : Nat, ∃ t, b ≤ t ∧ test k t)
    (arbitraryLength : ∀ n, ∃ x, U n x)
    (closed : ∀ n m x, n ≤ m → U m x → U n x)
    (samePrefix : ∀ n (x y : Bits), (∀ i, i < n → x i = y i) → U n x → U n y) :
    ∃ marks data, Legal U test marks data := by
  let pick := fun k b => Classical.choose (eventual k b)
  have hp : ∀ k b, b ≤ pick k b ∧ test k (pick k b) :=
    fun k b => Classical.choose_spec (eventual k b)
  let stop := fun k => Nat.rec (motive := fun _ => Nat) (pick 0 0)
    (fun j t => pick (j+1) (t+1)) k
  have inc : ∀ k, stop k < stop (k+1) := fun k => (hp (k+1) (stop k+1)).1
  have pass : ∀ k, test k (stop k) := by
    intro k
    cases k with
    | zero => exact (hp 0 0).2
    | succ k => exact (hp (k+1) (stop k+1)).2
  let block := fun k => Classical.choose (arbitraryLength (stop k - beginAt stop k))
  have nodes : ∀ k n, n ≤ stop k - beginAt stop k → U n (block k) :=
    fun k n le => closed n _ _ le (Classical.choose_spec (arbitraryLength _))
  exact ⟨_,_,complete stop inc pass block nodes samePrefix⟩

end Fallback
