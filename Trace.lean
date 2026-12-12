import Std

namespace Trace

abbrev Stream := Nat → Bool
def Agree (x y : Stream) (k : Nat) := ∀ i, i < k → x i = y i

def D (S : Stream → Prop) (x : Stream) :=
  S x ∧ ∀ k, ∃ y, S y ∧ Agree x y k ∧ x ≠ y

-- A terminal trace first differs from the required marker at position j.
-- Prefixes leading to a terminal trace need not have live extensions.
def Stop (markers : Nat → Prop) (j : Nat) (x : Stream) :=
  markers j ∧ x j = true ∧
  (∀ i, markers i → i < j → x i = false) ∧
  (∀ i, j < i → x i = false)

def cut (x : Stream) (j : Nat) : Stream :=
  fun i => if i < j then x i else decide (i = j)

theorem cutStop {M : Nat → Prop} {x : Stream}
    (clear : ∀ i, M i → x i = false) {j : Nat} (m : M j) :
    Stop M j (cut x j) := by
  refine ⟨m, by simp [cut], ?_, ?_⟩
  · intro i hi lt
    simp [cut,lt,clear i hi]
  · intro i lt
    simp [cut, Nat.ne_of_gt lt, Nat.not_lt_of_ge (Nat.le_of_lt lt)]

theorem isolate {M : Nat → Prop} {x y : Stream} {j k : Nat}
    (a : Stop M j x) (b : Stop M k y) (ag : Agree x y (j+1)) :
    x = y := by
  obtain ⟨mj,xj,bx,ax⟩ := a
  obtain ⟨mk,yk,by',ay⟩ := b
  have eq : j = k := by
    by_cases lt : j < k
    · have e := ag j (by omega)
      simp [xj,by' j mj lt] at e
    by_cases gt : k < j
    · have e := ag k (by omega)
      simp [yk,bx k mk gt] at e
    omega
  subst k
  funext i
  by_cases le : i < j+1
  · exact ag i le
  · exact (ax i (by omega)).trans (ay i (by omega)).symm

structure Layout (S L : Stream → Prop) (M : Nat → Prop) : Prop where
  late : ∀ n, ∃ j, n ≤ j ∧ M j
  live : ∀ x, L x → S x
  clear : ∀ x, L x → ∀ j, M j → x j = false
  breaks : ∀ x, S x → ¬ L x → ∃ j, Stop M j x
  cuts : ∀ x, L x → ∀ j, M j → S (cut x j)

theorem derivative {S L : Stream → Prop} {M : Nat → Prop}
    (h : Layout S L M) : D S = L := by
  funext x
  apply propext
  constructor
  · intro d
    apply Classical.byContradiction
    intro dead
    obtain ⟨j,a⟩ := h.breaks x d.1 dead
    obtain ⟨y,sy,ag,ne⟩ := d.2 (j+1)
    have ny : ¬ L y := by
      intro ly
      have e := ag j (by omega)
      simp [a.2.1,h.clear y ly j a.1] at e
    obtain ⟨k,b⟩ := h.breaks y sy ny
    exact ne (isolate a b ag)
  · intro l
    refine ⟨h.live x l,?_⟩
    intro n
    obtain ⟨j,le,m⟩ := h.late n
    refine ⟨cut x j,h.cuts x l j m,?_,?_⟩
    · intro i hi
      simp [cut,show i < j by omega]
    · intro e
      have f := congrFun e j
      simp [cut,h.clear x l j m] at f

-- Prefix continuity in each direction transports the relative derivative.
def ContOn (S : Stream → Prop) (f : Stream → Stream) :=
  ∀ x, S x → ∀ n, ∃ k, ∀ y, S y → Agree x y k → Agree (f x) (f y) n

def Image (f : Stream → Stream) (S : Stream → Prop) (y : Stream) :=
  ∃ x, S x ∧ f x = y

theorem transport {S : Stream → Prop} {f g : Stream → Stream}
    (back : ∀ x, S x → g (f x) = x)
    (cf : ContOn S f) (cg : ContOn (Image f S) g) :
    D (Image f S) = Image f (D S) := by
  funext y
  apply propext
  constructor
  · rintro ⟨⟨x,sx,rfl⟩,d⟩
    refine ⟨x,⟨sx,?_⟩,rfl⟩
    intro n
    obtain ⟨k,hk⟩ := cg (f x) ⟨x,sx,rfl⟩ n
    obtain ⟨_,⟨z,sz,rfl⟩,a,ne⟩ := d k
    have e := hk (f z) ⟨z,sz,rfl⟩ a
    rw [back x sx,back z sz] at e
    exact ⟨z,sz,e,fun eq => ne (congrArg f eq)⟩
  · rintro ⟨x,⟨sx,d⟩,rfl⟩
    refine ⟨⟨x,sx,rfl⟩,?_⟩
    intro n
    obtain ⟨k,hk⟩ := cf x sx n
    obtain ⟨z,sz,a,ne⟩ := d k
    refine ⟨f z,⟨z,sz,rfl⟩,hk z sz a,?_⟩
    intro eq
    have e := congrArg g eq
    rw [back x sx, back z sz] at e
    exact ne e

def iter (S : Stream → Prop) : Nat → Stream → Prop
  | 0 => S
  | n+1 => D (iter S n)

theorem shrinking (S : Stream → Prop) (n : Nat) (x : Stream)
    (h : iter S n x) : S x := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.1

structure Tower (S : Nat → Stream → Prop) (f g : Nat → Stream → Stream) : Prop where
  layer : ∀ i, D (S i) = Image (f i) (S (i+1))
  left : ∀ i x, S (i+1) x → g i (f i x) = x
  forward : ∀ i, ContOn (S (i+1)) (f i)
  inverse : ∀ i, ContOn (Image (f i) (S (i+1))) (g i)
  gain : ∀ i x y k, Agree x y k → Agree (f i x) (f i y) (k+1)

variable {S : Nat → Stream → Prop} {f g : Nat → Stream → Stream}

theorem unfoldLayer (t : Tower S f g) (i n : Nat) :
    iter (S i) (n+1) = Image (f i) (iter (S (i+1)) n) := by
  induction n with
  | zero => exact t.layer i
  | succ n ih =>
    rw [iter, ih]
    change D _ = Image (f i) (D (iter (S (i+1)) n))
    apply transport (g := g i)
    · exact fun x hx => t.left i x (shrinking _ _ _ hx)
    · intro x hx m
      obtain ⟨k,h⟩ := t.forward i x (shrinking _ _ _ hx) m
      exact ⟨k,fun y hy => h y (shrinking _ _ _ hy)⟩
    · intro x hx m
      have sub : ∀ y, Image (f i) (iter (S (i+1)) n) y →
          Image (f i) (S (i+1)) y := by
        rintro y ⟨z,hz,e⟩
        exact ⟨z,shrinking _ _ _ hz,e⟩
      obtain ⟨k,h⟩ := t.inverse i x (sub x hx) m
      exact ⟨k,fun y hy => h y (sub y hy)⟩

theorem narrow (t : Tower S f g) (n i : Nat) (x y : Stream)
    (hx : iter (S i) n x) (hy : iter (S i) n y) : Agree x y n := by
  induction n generalizing i x y with
  | zero => exact fun j hj => by omega
  | succ n ih =>
    rw [unfoldLayer t i n] at hx hy
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    exact t.gain i u v n (ih (i+1) u v hu hv)

def limitD (P : Stream → Prop) (x : Stream) := ∀ n, iter P n x

theorem omegaSingleton (t : Tower S f g) (p : Nat → Stream)
    (live : ∀ i, S i (p i)) (link : ∀ i, f i (p (i+1)) = p i) :
    limitD (S 0) = (fun x => x = p 0) := by
  have survives : ∀ n i, iter (S i) n (p i) := by
    intro n
    induction n with
    | zero => exact live
    | succ n ih =>
      intro i
      rw [unfoldLayer t i n]
      exact ⟨p (i+1),ih (i+1),link i⟩
  funext x
  apply propext
  constructor
  · intro h
    funext j
    exact narrow t (j+1) 0 x (p 0) (h _) (survives _ _) j (by omega)
  · rintro rfl n
    exact survives n 0

-- Unroll only n layers, with an arbitrary tail.
def approx (f : Nat → Stream → Stream) (i : Nat) : Nat → Stream → Stream
  | 0 => fun z => z
  | n+1 => fun z => f i (approx f (i+1) n z)

theorem stablePrefix (t : Tower S f g) (n i m : Nat) (le : n ≤ m)
    (x y : Stream) : Agree (approx f i n x) (approx f i m y) n := by
  induction n generalizing i m with
  | zero => exact fun j hj => by omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [approx,approx]
      exact t.gain i _ _ n (ih (i+1) m (by omega))

def survivor (f : Nat → Stream → Stream) (i : Nat) : Stream :=
  fun j => approx f i (j+1) (fun _ => false) j

theorem settled (t : Tower S f g) (i n : Nat) (x : Stream) :
    Agree (survivor f i) (approx f i n x) n := by
  intro j hj
  exact stablePrefix t (j+1) i n (by omega) (fun _ => false) x j (by omega)

theorem linked (t : Tower S f g) (i : Nat) :
    f i (survivor f (i+1)) = survivor f i := by
  funext j
  have e := t.gain i _ _ j (settled t (i+1) j (fun _ => false))
  exact e j (by omega)

-- Closed nonempty layers suffice. No surviving path is assumed.
def Closed (P : Stream → Prop) :=
  ∀ x, (∀ n, ∃ y, P y ∧ Agree x y n) → P x

theorem approxMem (t : Tower S f g) (i n : Nat) (x : Stream)
    (hx : S (i+n) x) : S i (approx f i n x) := by
  induction n generalizing i with
  | zero => exact hx
  | succ n ih =>
    rw [show i + (n+1) = i+1+n by omega] at hx
    have d : D (S i) (approx f i (n+1) x) := by
      rw [t.layer i]
      exact ⟨_,ih (i+1) hx,rfl⟩
    exact d.1

theorem omegaFromClosed (t : Tower S f g)
    (closed : ∀ i, Closed (S i)) (inh : ∀ i, ∃ x, S i x) :
    limitD (S 0) = (fun x => x = survivor f 0) := by
  apply omegaSingleton t _ _ (linked t)
  intro i
  apply closed i
  intro n
  obtain ⟨x,hx⟩ := inh (i+n)
  exact ⟨_,approxMem t i n x hx,settled t i n x⟩

end Trace
