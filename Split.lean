import Std

namespace Split

-- A move chooses two incomparable successors.  The unbounded relation
-- need not have a finite list of moves; a modulus supplies a finite menu.
variable {Node : Type}
abbrev Move (Node : Type) := Node × Node
abbrev Rule (Node : Type) := Node → Move Node → Prop
abbrev Menu (Node : Type) := Node → List (Move Node)

def Post (R : Rule Node) (P : Node → Prop) :=
  ∀ x, P x → ∃ a, R x a ∧ P a.1 ∧ P a.2

def Supported (R : Rule Node) (x : Node) :=
  ∃ P : Node → Prop, Post R P ∧ P x

def Depth (m : Menu Node) : Nat → Node → Prop
  | 0 => fun _ => True
  | n+1 => fun x => ∃ a ∈ m x, Depth m n a.1 ∧ Depth m n a.2

def Pass (m : Menu Node) (x : Node) := ∀ n, Depth m n x

structure Bounds (R : Rule Node) (m : Menu Node) : Prop where
  sound : ∀ x a, a ∈ m x → R x a
  covers : ∀ x, Supported R x →
    ∃ a ∈ m x, Supported R a.1 ∧ Supported R a.2

theorem smaller (m : Menu Node) (n : Nat) (x : Node) :
    Depth m (n+1) x → Depth m n x := by
  induction n generalizing x with
  | zero => exact fun _ => trivial
  | succ n ih =>
    rintro ⟨a,ha,l,r⟩
    exact ⟨a,ha,ih _ l,ih _ r⟩

-- Failure of every option has a single finite witness when the menu is finite.
theorem finiteFailure {X : Type} (xs : List X) (P : Nat → X → Prop)
    (down : ∀ n x, P (n+1) x → P n x)
    (no : ∀ x ∈ xs, ¬ ∀ n, P n x) :
    ∃ n, ∀ x ∈ xs, ¬ P n x := by
  have lower : ∀ i j, i ≤ j → ∀ x, P j x → P i x := by
    intro i j le
    induction le with
    | refl => exact fun _ h => h
    | step _ ih => exact fun x h => ih x (down _ x h)
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,hn⟩ := ih (fun y hy => no y (List.mem_cons_of_mem _ hy))
    have fail : ∃ i, ¬ P i x := by
      apply Classical.byContradiction
      intro none
      exact no x (by simp) (fun i => Classical.byContradiction (fun e => none ⟨i,e⟩))
    obtain ⟨i,hi⟩ := fail
    refine ⟨max i n,?_⟩
    intro y hy h
    rcases List.mem_cons.mp hy with e|e
    · subst y
      exact hi (lower i _ (Nat.le_max_left _ _) x h)
    · exact hn y e (lower n _ (Nat.le_max_right _ _) y h)

theorem passPost (m : Menu Node) :
    Post (fun x a => a ∈ m x) (Pass m) := by
  intro x hx
  let good := fun n (a : Move Node) => Depth m n a.1 ∧ Depth m n a.2
  apply Classical.byContradiction
  intro no
  have down : ∀ n a, good (n+1) a → good n a :=
    fun n a h => ⟨smaller m n _ h.1, smaller m n _ h.2⟩
  have bad : ∀ a ∈ m x, ¬ ∀ n, good n a :=
    fun a ha h => no ⟨a,ha,fun n => (h n).1,fun n => (h n).2⟩
  obtain ⟨n,hn⟩ := finiteFailure (m x) good down bad
  obtain ⟨a,ha,l,r⟩ := hx (n+1)
  exact hn a ha ⟨l,r⟩

theorem recover {R : Rule Node} {m : Menu Node} (b : Bounds R m) (x : Node) :
    Supported R x ↔ Pass m x := by
  constructor
  · intro s n
    induction n generalizing x with
    | zero => trivial
    | succ n ih =>
      obtain ⟨a,ha,l,r⟩ := b.covers x s
      exact ⟨a,ha,ih _ l,ih _ r⟩
  · intro p
    refine ⟨Pass m,?_,p⟩
    intro y hy
    obtain ⟨a,ha,l,r⟩ := passPost m y hy
    exact ⟨a,b.sound y a ha,l,r⟩

end Split

namespace Split
variable {Node : Type} {R : Rule Node} {m : Menu Node}

-- The axiom uses a whole bounded witness per root. Induction on depth
-- then uses one fixed witness as a parameter.
def BoundedWitness (m : Menu Node) (x : Node) :=
  Supported (fun y a => a ∈ m y) x

theorem boundedPass (x : Node) : BoundedWitness m x ↔ Pass m x := by
  constructor
  · rintro ⟨P,step,h⟩ n
    induction n generalizing x with
    | zero => trivial
    | succ n ih =>
      obtain ⟨a,ha,l,r⟩ := step x h
      exact ⟨a,ha,ih _ l,ih _ r⟩
  · exact fun h => ⟨Pass m,passPost m,h⟩

theorem recoverWhole (sound : ∀ x a, a ∈ m x → R x a)
    (cover : ∀ x, Supported R x → BoundedWitness m x) (x : Node) :
    Supported R x ↔ Pass m x := by
  constructor
  · exact fun h => (boundedPass x).mp (cover x h)
  · intro h
    obtain ⟨P,step,hx⟩ := (boundedPass x).mpr h
    refine ⟨P,?_,hx⟩
    intro y hy
    obtain ⟨a,ha,l,r⟩ := step y hy
    exact ⟨a,sound y a ha,l,r⟩

end Split
