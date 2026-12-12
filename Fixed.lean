import Std

namespace Fixed

abbrev Stream := Nat → Bool
def Same (u v : Stream) (n : Nat) := ∀ i, i < n → u i = v i

variable {W α : Type} (test : W → Nat → α) (view : W → Stream)
def Cell (w v : W) (n : Nat) := ∀ i, i < n → test w i = test v i
def Fiber (x : Stream) (w : W) := view w = x
def D (S : W → Prop) (w : W) :=
  S w ∧ ∀ n, ∃ v, S v ∧ Cell test w v n ∧ w ≠ v

-- Each next public bit splits every occupied finite cell at its level.
def Split := ∀ w n b, ∃ v, Cell test w v n ∧
  Same (view w) (view v) n ∧ view v n = b

-- Compactness for a fixed finite cell and a sequence of public answers.
def Compact := ∀ w n x,
  (∀ k, ∃ v, Cell test w v n ∧ Same (view v) x k) →
  ∃ v, Cell test w v n ∧ view v = x

theorem lift (s : Split test view) (c : Compact test view)
    (w : W) (n : Nat) (x : Stream) (h : Same (view w) x n) :
    ∃ v, Cell test w v n ∧ view v = x := by
  apply c w n x
  intro k
  suffices aux : ∃ v, Cell test w v n ∧ Same (view v) x (n+k) by
    obtain ⟨v,hv,e⟩ := aux
    exact ⟨v,hv,fun i hi => e i (by omega)⟩
  induction k with
  | zero => exact ⟨w,fun _ _ => rfl,h⟩
  | succ k ih =>
    obtain ⟨v,hv,e⟩ := ih
    obtain ⟨u,hu,g,b⟩ := s v (n+k) (x (n+k))
    refine ⟨u,fun i hi => (hv i hi).trans (hu i (by omega)),?_⟩
    intro i hi
    by_cases eq : i = n+k
    · subst i
      exact b
    · exact (g i (by omega)).symm.trans (e i (by omega))

-- Reserve a second bit inside each cell, independently of the public bit.
def Reserve := ∀ w n, ∃ v, Cell test w v n ∧
  Same (view v) (view w) (n+1) ∧ test v n ≠ test w n

theorem fixed (s : Split test view) (c : Compact test view)
    (r : Reserve test view) (x : Stream) :
    D test (Fiber view x) = Fiber view x := by
  funext w
  apply propext
  refine ⟨fun a => a.1, fun hw => ⟨hw,?_⟩⟩
  intro n
  obtain ⟨v,hv,e,ne⟩ := r w n
  obtain ⟨u,hu,g⟩ := lift test view s c v (n+1) (view w) e
  refine ⟨u,g.trans hw,fun i hi => (hv i hi).trans (hu i (by omega)),?_⟩
  intro eq
  subst u
  exact ne (hu n (by omega))

-- Finite additional observations that are locally determined preserve D.
theorem restrictFixed (S P : W → Prop) (h : D test S = S)
    (loc : ∀ w, P w → ∃ k, ∀ v, Cell test w v k → P v) :
    D test (fun w => S w ∧ P w) = (fun w => S w ∧ P w) := by
  funext w
  apply propext
  refine ⟨fun a => a.1, fun hw => ⟨hw,?_⟩⟩
  obtain ⟨k,hk⟩ := loc w hw.2
  have d : D test S w := h.symm ▸ hw.1
  intro n
  obtain ⟨v,hv,e,ne⟩ := d.2 (max n k)
  exact ⟨v,⟨hv,hk v (fun i hi => e i (by omega))⟩,
    fun i hi => e i (by omega),ne⟩

-- A joint local split supplies the reserve when each test stores its bit.
def PairSplit (secret : W → Stream) :=
  ∀ w n b d, ∃ v, Cell test w v n ∧ Same (view w) (view v) n ∧
    view v n = b ∧ secret v n = d

theorem reserveOfPair (secret : W → Stream)
    (stored : ∀ w v n, test w n = test v n → secret w n = secret v n)
    (s : PairSplit test view secret) : Reserve test view := by
  intro w n
  obtain ⟨v,hv,e,b,d⟩ := s w n (view w n) (!(secret w n))
  refine ⟨v,hv,?_,?_⟩
  · intro i hi
    by_cases eq : i = n
    · subst i
      exact b
    · exact (e i (by omega)).symm
  · intro eq
    have ne := d.symm.trans (stored v w n eq)
    cases h : secret w n <;> simp [h] at ne

theorem pairFixed (secret : W → Stream)
    (stored : ∀ w v n, test w n = test v n → secret w n = secret v n)
    (s : PairSplit test view secret) (c : Compact test view)
    (x : Stream) : D test (Fiber view x) = Fiber view x := by
  apply fixed test view _ c (reserveOfPair test view secret stored s)
  intro w n b
  obtain ⟨v,hv,e,g,_⟩ := s w n b false
  exact ⟨v,hv,e,g⟩

theorem singleton (a : W) :
    D test (fun w => w = a) = (fun _ => False) := by
  funext w
  apply propext
  refine ⟨?_,False.elim⟩
  intro h
  obtain ⟨v,e,_,ne⟩ := h.2 0
  exact ne (h.1.trans e.symm)

end Fixed
