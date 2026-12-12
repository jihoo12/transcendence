import Std

namespace Selectors

abbrev Word := List Bool

def firstOne : Word → Option Nat
  | [] => none
  | false :: tail => (firstOne tail).map Nat.succ
  | true :: _ => some 0

theorem within {x : Word} {i : Nat} (h : firstOne x = some i) : i < x.length := by
  induction x generalizing i with
  | nil => simp [firstOne] at h
  | cons b xs ih =>
    cases b with
    | true =>
      simp [firstOne] at h
      simp only [List.length_cons]
      omega
    | false =>
      cases e : firstOne xs with
      | none => simp [firstOne,e] at h
      | some j =>
        have := ih e
        simp [firstOne,e] at h
        simp only [List.length_cons]
        omega

theorem zeros {x : Word} (h : firstOne x = none) :
    x = List.replicate x.length false := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | true => simp [firstOne] at h
    | false =>
      have e : firstOne xs = none := by
        cases eq : firstOne xs with
        | none => rfl
        | some j => simp [firstOne,eq] at h
      simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      exact ih e

def Incompat (x y : Word) :=
  (¬ ∃ z, y = x ++ z) ∧ (¬ ∃ z, x = y ++ z)

theorem noTwoZeros {x y : Word} (sep : Incompat x y)
    (a : firstOne x = none) (b : firstOne y = none) : False := by
  have cat : ∀ n m : Nat, List.replicate (n+m) false =
      List.replicate n false ++ List.replicate m false := by
    intro n m
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]
  have extend : ∀ u v : Word, firstOne u = none → firstOne v = none →
      u.length ≤ v.length → ∃ z, v = u ++ z := by
    intro u v h g le
    refine ⟨List.replicate (v.length - u.length) false, ?_⟩
    calc
      v = List.replicate v.length false := zeros g
      _ = List.replicate u.length false ++ List.replicate (v.length - u.length) false := by
        rw [← cat, Nat.add_sub_of_le le]
      _ = _ := by rw [← zeros h]
  rcases Nat.le_total x.length y.length with h|h
  · exact sep.1 (extend x y a b h)
  · exact sep.2 (extend y x b a h)

-- A total decoder, including a default for an invalid pair.
def decode (x y : Word) : Nat :=
  match firstOne x with
  | some i => i
  | none => (firstOne y).getD 0

-- The live descendants which leave the zero spine enter a true tag.
def Tagged (P : Nat → Prop) (x : Word) := ∀ i, firstOne x = some i → P i

theorem getMember {P : Nat → Prop} {x y : Word} (sep : Incompat x y)
    (hx : Tagged P x) (hy : Tagged P y) :
    P (decode x y) ∧ decode x y < max x.length y.length := by
  cases a : firstOne x with
  | some i =>
    have := within a
    simp only [decode,a]
    exact ⟨hx _ a, by omega⟩
  | none =>
    cases b : firstOne y with
    | none => exact False.elim (noTwoZeros sep a b)
    | some i =>
      have := within b
      simp only [decode,a,b,Option.getD_some]
      exact ⟨hy _ b,by omega⟩

-- If the move exists only existentially, a depth bound yields a finite list.
theorem getBound {P : Nat → Prop} {d : Nat}
    (can : ∃ x y, Incompat x y ∧ Tagged P x ∧ Tagged P y ∧
      x.length ≤ d ∧ y.length ≤ d) :
    ∃ i, P i ∧ i < d := by
  obtain ⟨x,y,sep,a,b,l,r⟩ := can
  obtain ⟨m,h⟩ := getMember sep a b
  exact ⟨_,m,by omega⟩

-- Iterate a total choice of a next symbol.  A prefix is viable precisely
-- when the residual tree has a path. No decision about viability is used.
def buildSeq (choose : List Nat → Nat) : Nat → List Nat
  | 0 => []
  | n+1 => let u := buildSeq choose n; u ++ [choose u]

theorem produces (viable : List Nat → Prop) (choose : List Nat → Nat)
    (root : viable []) (step : ∀ u, viable u → viable (u ++ [choose u])) :
    ∀ n, viable (buildSeq choose n) := by
  intro n
  induction n with
  | zero => exact root
  | succ n ih => exact step _ ih

-- Rank each option by the initial segment of depths it can pass.
-- A violation of maximality is witnessed at a single finite depth.
variable {X : Type} (test : X → Nat → Prop)

def Beats (x y : X) := ∀ n, test y n → test x n

theorem compareTests (down : ∀ a i j, i ≤ j → test a j → test a i)
    (x y : X) : Beats test x y ∨ Beats test y x := by
  by_cases h : Beats test x y
  · exact Or.inl h
  right
  intro n hx
  apply Classical.byContradiction
  intro hy
  apply h
  intro k hk
  rcases Nat.le_total k n with le|le
  · exact down x k n le hx
  · exact False.elim (hy (down y n k le hk))

theorem maximumTest (down : ∀ a i j, i ≤ j → test a j → test a i)
    (xs : List X) (a : X) (mem : a ∈ xs) :
    ∃ x ∈ xs, ∀ y ∈ xs, Beats test x y := by
  induction xs generalizing a with
  | nil => simp at mem
  | cons z rest ih =>
    by_cases win : ∀ y ∈ rest, Beats test z y
    · refine ⟨z,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with h|h
      · subst y
        exact fun _ t => t
      · exact win y h
    · have ex : ∃ b, b ∈ rest := by
        apply Classical.byContradiction
        intro no
        exact win (fun y h => False.elim (no ⟨y,h⟩))
      obtain ⟨b,hb⟩ := ex
      obtain ⟨x,hx,best⟩ := ih b hb
      refine ⟨x,List.mem_cons_of_mem _ hx,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with h|h
      · subst y
        rcases compareTests test down x z with w|w
        · exact w
        · exact False.elim (win (fun v hv n t => w n (best v hv n t)))
      · exact best y h

theorem preservesInfinity {xs : List X} {x : X}
    (best : ∀ y ∈ xs, Beats test x y) (good : ∃ y ∈ xs, ∀ n, test y n) :
    ∀ n, test x n := by
  obtain ⟨y,hy,h⟩ := good
  exact fun n => best y hy n (h n)

end Selectors
