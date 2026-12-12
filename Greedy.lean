import Std

namespace Greedy

abbrev Bits := Nat → Bool
abbrev Table := Nat → Bits

-- Edges are indexed by (position, row). The two sides may have
-- different patterns of compatibility.
def Rich (r : Table) := ∀ j m, ∃ e, m ≤ e ∧ r j e = true
def Often (r : Table) := ∀ e m, ∃ j, m ≤ j ∧ r j e = true

def test (r : Table) (j : Nat) (l : List Nat) : Bits :=
  fun i => r j i && !(l.contains i)

theorem test_iff {r : Table} {j i : Nat} {l : List Nat} :
    test r j l i = true ↔ r j i = true ∧ i ∉ l := by
  simp [test]

theorem bound (l : List Nat) : ∃ m, ∀ i ∈ l, i < m := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨max (x+1) m,?_⟩
    intro i a
    rcases List.mem_cons.mp a with rfl | u
    · exact Nat.le_max_left _ _
    · exact Nat.lt_of_lt_of_le (h _ u) (Nat.le_max_right _ _)

def First (f : Bits) (k : Nat) :=
  f k = true ∧ ∀ i, i < k → f i = false

theorem existsFirst (f : Bits) (w : ∃ k, f k = true) : ∃ k, First f k := by
  obtain ⟨k,h⟩ := w
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h' : ∃ i, i < k ∧ f i = true
    · obtain ⟨i,m,v⟩ := h'
      exact ih i m v
    · refine ⟨k,h,?_⟩
      intro i lt
      cases e : f i with
      | false => rfl
      | true => exact False.elim (h' ⟨i,lt,e⟩)

variable {r : Table}

theorem canPick (h : Rich r) (j : Nat) (l : List Nat) :
    ∃ k, First (test r j l) k := by
  obtain ⟨m,hard⟩ := bound l
  obtain ⟨e,a,v⟩ := h j m
  apply existsFirst
  exact ⟨e,test_iff.mpr ⟨v,fun u => Nat.not_lt_of_ge a (hard e u)⟩⟩

noncomputable def pick (h : Rich r) (j : Nat) (l : List Nat) :=
  Classical.choose (canPick h j l)

theorem firstPick (h : Rich r) (j : Nat) (l : List Nat) :
    First (test r j l) (pick h j l) :=
  Classical.choose_spec (canPick h j l)

noncomputable def used (h : Rich r) : Nat → List Nat
  | 0 => []
  | j+1 => pick h j (used h j) :: used h j

noncomputable def assign (h : Rich r) (j : Nat) := pick h j (used h j)

theorem memUsed (h : Rich r) (e j : Nat) :
    e ∈ used h j ↔ ∃ i, i < j ∧ assign h i = e := by
  induction j with
  | zero => simp [used]
  | succ j ih =>
    rw [used,List.mem_cons,ih]
    constructor
    · rintro (eq | ⟨i,lt,a⟩)
      · exact ⟨j,Nat.lt_succ_self _,eq.symm⟩
      · exact ⟨i,Nat.lt_succ_of_lt lt,a⟩
    · rintro ⟨i,lt,a⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | u
      · exact Or.inl a.symm
      · exact Or.inr ⟨i,u,a⟩

theorem assigned (h : Rich r) (j : Nat) :
    r j (assign h j) = true ∧ assign h j ∉ used h j :=
  test_iff.mp (firstPick h j _).1

theorem noRepeat (h : Rich r) {i j : Nat} (lt : i < j) :
    assign h i ≠ assign h j := by
  intro e
  exact (assigned h j).2 ((memUsed h _ j).mpr ⟨i,lt,e⟩)

theorem injective (h : Rich r) {i j : Nat} (eq : assign h i = assign h j) :
    i = j := by
  rcases Nat.lt_trichotomy i j with lt | a | gt
  · exact False.elim (noRepeat h lt eq)
  · exact a
  · exact False.elim (noRepeat h gt eq.symm)

theorem finiteMax (p : Nat → Nat → Prop) (n : Nat)
    (h : ∀ i, i < n → ∃ j, p i j) :
    ∃ m, ∀ i, i < n → ∃ j, j < m ∧ p i j := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨j,a⟩ := h n (Nat.lt_succ_self _)
    obtain ⟨m,u⟩ := ih (fun i l => h i (Nat.lt_succ_of_lt l))
    refine ⟨max m (j+1),?_⟩
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | lt
    · exact ⟨j,Nat.le_max_right _ _,a⟩
    obtain ⟨k,t,b⟩ := u i lt
    exact ⟨k,Nat.lt_of_lt_of_le t (Nat.le_max_left _ _),b⟩

theorem onto (h : Rich r) (o : Often r) (e : Nat) :
    ∃ j, assign h j = e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    obtain ⟨m,early⟩ := finiteMax (fun i j => assign h j = i) e ih
    obtain ⟨j,large,hit⟩ := o e m
    by_cases old : e ∈ used h j
    · obtain ⟨k,_,a⟩ := (memUsed h e j).mp old
      exact ⟨k,a⟩
    have ok := test_iff.mpr (show r j e = true ∧ e ∉ used h j from ⟨hit,old⟩)
    refine ⟨j,?_⟩
    rcases Nat.lt_trichotomy (assign h j) e with lt | a | gt
    · obtain ⟨k,b,u⟩ := early _ lt
      exact False.elim (noRepeat h (Nat.lt_of_lt_of_le b large) u)
    · exact a
    · have fail := (firstPick h j (used h j)).2 e gt
      simp [ok] at fail

-- A bounded algorithm, executable even on an inconsistent snapshot.
def scan (f : Bits) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := scan f n
    if f k then k else n+1

theorem scanEarly (f : Bits) (n : Nat) (h : ∀ i, i < n → f i = false) :
    scan f n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := ih (fun i t => h i (Nat.lt_succ_of_lt t))
    simp [scan,a,h n (Nat.lt_succ_self n)]

theorem scanStable {f : Bits} {k : Nat} (h : First f k) (n : Nat) (l : k ≤ n) :
    scan f n = k := by
  induction n with
  | zero =>
    have eq := Nat.eq_zero_of_le_zero l
    exact eq.symm
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le l with eq | lt
    · subst k
      exact scanEarly _ _ h.2
    · have a := ih (Nat.le_of_lt_succ lt)
      simp [scan,a,h.1]

def history (r : Table) (budget : Nat) : Nat → List Nat
  | 0 => []
  | j+1 =>
    let l := history r budget j
    scan (test r j l) budget :: l

def estimate (r : Table) (budget j : Nat) :=
  scan (test r j (history r budget j)) budget

def Converges (approx : Nat → Table) (r : Table) :=
  ∀ j e, ∃ m, ∀ t, m ≤ t → approx t j e = r j e

variable {approx : Nat → Table}

theorem stepStable (c : Converges approx r) (h : Rich r)
    (j : Nat) (l : List Nat) :
    ∃ m, ∀ t, m ≤ t → scan (test (approx t) j l) t = pick h j l := by
  let k := pick h j l
  have s : First (test r j l) k := firstPick h _ _
  obtain ⟨m,b⟩ := finiteMax (fun i a => ∀ t, a ≤ t → approx t j i = r j i)
    (k+1) (fun i _ => c j i)
  refine ⟨max m k,?_⟩
  intro t ht
  have same : ∀ i, i ≤ k → test (approx t) j l i = test r j l i := by
    intro i hi
    obtain ⟨a,am,agree⟩ := b i (Nat.lt_succ_of_le hi)
    have x := agree t (Nat.le_trans (Nat.le_of_lt am) (Nat.le_trans (Nat.le_max_left _ _) ht))
    simp [test,x]
  apply scanStable _ t (Nat.le_trans (Nat.le_max_right _ _) ht)
  exact ⟨(same k (Nat.le_refl _)).trans s.1,
    fun i lt => (same i (Nat.le_of_lt lt)).trans (s.2 i lt)⟩

theorem historyStable (c : Converges approx r) (h : Rich r) (j : Nat) :
    ∃ m, ∀ t, m ≤ t → history (approx t) t j = used h j := by
  induction j with
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨m,u⟩ := ih
    obtain ⟨n,v⟩ := stepStable c h j (used h j)
    refine ⟨max m n,?_⟩
    intro t ht
    have a := u t (Nat.le_trans (Nat.le_max_left _ _) ht)
    have b := v t (Nat.le_trans (Nat.le_max_right _ _) ht)
    simp [history,used,a,b]

theorem estimateStable (c : Converges approx r) (h : Rich r) (j : Nat) :
    ∃ m, ∀ t, m ≤ t → estimate (approx t) t j = assign h j := by
  obtain ⟨m,u⟩ := historyStable c h j
  obtain ⟨n,v⟩ := stepStable c h j (used h j)
  refine ⟨max m n,?_⟩
  intro t ht
  have a := u t (Nat.le_trans (Nat.le_max_left _ _) ht)
  have b := v t (Nat.le_trans (Nat.le_max_right _ _) ht)
  simp [estimate,assign,a,b]

-- Finish a finite list of proposed matches by transpositions. Each step
-- commits one more position and never disturbs the committed prefix.
def swap (a b x : Nat) := if x = a then b else if x = b then a else x

theorem undo (a b x : Nat) : swap a b (swap a b x) = x := by
  by_cases eq : a = b
  · subst b
    by_cases h : x = a <;> simp [swap,h]
  by_cases ha : x = a
  · simp [swap,ha,Ne.symm eq]
  by_cases hb : x = b
  · simp [swap,hb,Ne.symm eq]
  simp [swap,ha,hb]

def Permutes (p : Nat → Nat) :=
  (∀ i j, p i = p j → i = j) ∧ ∀ i, ∃ j, p j = i

def complete (want : Nat → Nat) : Nat → Nat → Nat
  | 0 => id
  | n+1 =>
    let p := complete want n
    if ∃ i < n, p i = want n then p else fun j => swap (p n) (want n) (p j)

theorem permutes (w : Nat → Nat) (n : Nat) : Permutes (complete w n) := by
  induction n with
  | zero => exact ⟨fun _ _ e => e,fun i => ⟨i,rfl⟩⟩
  | succ n h =>
    rw [complete]
    split
    · exact h
    · let p := complete w n
      constructor
      · intro i j e
        apply h.1
        have u := congrArg (swap (p n) (w n)) e
        simpa only [p,undo] using u
      · intro i
        obtain ⟨j,a⟩ := h.2 (swap (p n) (w n) i)
        exact ⟨j,by simp only [a,p,undo]⟩

theorem unchanged (w : Nat → Nat) {i n : Nat} (lt : i < n) :
    complete w (n+1) i = complete w n i := by
  rw [complete]
  split
  · rfl
  · rename_i free
    have a : complete w n i ≠ complete w n n :=
      fun eq => Nat.ne_of_lt lt ((permutes w n).1 _ _ eq)
    have b : complete w n i ≠ w n := fun eq => free ⟨i,lt,eq⟩
    simp [swap,a,b]

theorem correctPrefix (w : Nat → Nat) {i n : Nat} (lt : i < n)
    (good : ∀ j k, j < k → k ≤ i → w j ≠ w k) :
    complete w n i = w i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | u
    · subst i
      have fresh : ¬ ∃ j < n, complete w n j = w n := by
        rintro ⟨j,b,a⟩
        have e := ih b (fun v k vk kj => good v k vk (Nat.le_trans kj (Nat.le_of_lt b)))
        exact good j n b (Nat.le_refl _) (e.symm.trans a)
      simp [complete,fresh,swap]
    · exact (unchanged w u).trans (ih u good)

def reorder (approx : Nat → Table) (t : Nat) :=
  complete (estimate (approx t) t) t

theorem reorderStable (c : Converges approx r) (h : Rich r) (i : Nat) :
    ∃ m, ∀ t, m ≤ t → reorder approx t i = assign h i := by
  obtain ⟨m,a⟩ := finiteMax
    (fun j b => ∀ t, b ≤ t → estimate (approx t) t j = assign h j)
    (i+1) (fun j _ => estimateStable c h j)
  refine ⟨max m (i+1),?_⟩
  intro t high
  have st : ∀ j, j ≤ i → estimate (approx t) t j = assign h j := by
    intro j l
    obtain ⟨b,f,g⟩ := a j (Nat.lt_succ_of_le l)
    exact g t (Nat.le_trans (Nat.le_of_lt f) (Nat.le_trans (Nat.le_max_left _ _) high))
  unfold reorder
  have lt : i < t := Nat.le_trans (Nat.le_max_right _ _) high
  rw [correctPrefix _ lt,st i (Nat.le_refl _)]
  intro j k jk ki
  rw [st j (by omega),st k ki]
  exact noRepeat h jk

theorem scanCap (f : Bits) (n : Nat) : scan f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [scan]
    split <;> omega

theorem tailFixed (w : Nat → Nat) (cap : Nat) (hw : ∀ j, w j ≤ cap)
    (n : Nat) (small : n ≤ cap) (i : Nat) (large : cap < i) :
    complete w n i = i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := ih (by omega)
    have b : i ≠ complete w n n := by
      intro e
      have z := (permutes w n).1 i n (a.trans e)
      omega
    have v : i ≠ w n := by have := hw n; omega
    rw [complete]
    split
    · exact a
    · simp [a,swap,b,v]

theorem finitePermutation (approx : Nat → Table) (t : Nat) :
    Permutes (reorder approx t) ∧ ∀ i, t < i → reorder approx t i = i :=
  ⟨permutes _ _,tailFixed _ t (fun _ => scanCap _ _) t (Nat.le_refl _)⟩

def edges (rows : Table) (d : Bits) : Table :=
  fun j e => rows e j != d j

def swapRows (rows : Nat → Table) (target : Table) (t : Nat) : Table :=
  fun j => rows t (reorder (fun s => edges (rows s) (target s)) t j)

theorem pointwise {rows : Nat → Table} {target : Table} {a : Table} {d : Bits}
    (l : Converges rows a)
    (b : ∀ i, ∃ m, ∀ t, m ≤ t → target t i = d i) :
    Converges (fun s => edges (rows s) (target s)) (edges a d) := by
  intro j e
  obtain ⟨m,h⟩ := l e j
  obtain ⟨n,g⟩ := b j
  refine ⟨max m n,?_⟩
  intro t ht
  have x := h t (by omega)
  have y := g t (by omega)
  simp [edges,x,y]

theorem flipOfNe (x y : Bool) (h : (x != y) = true) : (!x) = y := by
  cases x <;> cases y <;> simp_all

theorem diagonal {rows : Nat → Table} {target : Table} {a : Table} {d : Bits}
    (l : Converges rows a)
    (b : ∀ i, ∃ m, ∀ t, m ≤ t → target t i = d i)
    (h : Rich (edges a d)) (o : Often (edges a d)) :
    ∃ p, Permutes p ∧ Converges (swapRows rows target) (fun i => a (p i)) ∧
         ∀ j, (!a (p j) j) = d j := by
  refine ⟨assign h,⟨fun _ _ => injective h,onto h o⟩,?_,?_⟩
  · intro j e
    obtain ⟨m,g⟩ := reorderStable (pointwise l b) h j
    obtain ⟨n,u⟩ := l (assign h j) e
    refine ⟨max m n,?_⟩
    intro t ht
    unfold swapRows
    rw [g t (by omega)]
    exact u t (by omega)
  · intro j
    exact flipOfNe _ _ (assigned h j).1

end Greedy
