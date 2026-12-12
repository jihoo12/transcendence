import Std

namespace Jump

abbrev Stream := Nat → Bool
def Agree (x y : Stream) (n : Nat) := ∀ i, i < n → x i = y i

-- No finite test for self-definedness. "local" describes the admitted
-- total tests. A defined output has finite positive evidence.
def Local (g : Stream → Bool) :=
  ∀ x, ∃ k, ∀ y, Agree x y k → g x = g y

theorem noLocalDomain (E : Stream → Stream → Option Bool)
    (stable : ∀ x b, E x x = some b →
      ∃ k, ∀ y, Agree x y k → E y y = some b)
    (codes : ∀ g, Local g → ∃ o, ∀ y, E o y = some (g y)) :
    ¬ Local (fun x => (E x x).isSome) := by
  intro dom
  let g := fun x => !(E x x).getD false
  have lg : Local g := by
    intro x
    cases e : E x x with
    | some b =>
      obtain ⟨k,hk⟩ := stable x b e
      exact ⟨k,fun y a => by simp [g,e,hk y a]⟩
    | none =>
      obtain ⟨k,hk⟩ := dom x
      refine ⟨k,?_⟩
      intro y h
      have a := hk y h
      cases f : E y y <;> simp [g,e,f] at a ⊢
  obtain ⟨o,ho⟩ := codes g lg
  have e := ho o
  cases f : E o o with
  | none => simp [f] at e
  | some b => cases b <;> simp [g,f] at e

-- hit n reports an event at exactly step n. A finite scan suffices
-- to compute each bit of the transformed input.
def scan (hit : Stream) : Nat → Option Nat
  | 0 => if hit 0 then some 0 else none
  | n+1 => if hit (n+1) then some (n+1) else scan hit n

theorem scanNone (hit : Stream) (n : Nat) :
    scan hit n = none ↔ ∀ j, j ≤ n → hit j = false := by
  induction n with
  | zero => cases e : hit 0 <;> simp [scan,e]
  | succ n ih =>
    cases e : hit (n+1) with
    | true =>
      simp only [scan,e,ite_true]
      exact ⟨by intro h; contradiction,fun h => by have := h (n+1) (Nat.le_refl _); simp [e] at this⟩
    | false =>
      simp only [scan,e,Bool.false_eq_true,ite_false,ih]
      constructor
      · intro h j hj
        by_cases eq : j = n+1
        · exact eq.symm ▸ e
        · exact h j (by omega)
      · exact fun h j hj => h j (by omega)

def splice (x : Stream) (exit : Nat → Stream) (hit : Stream) : Stream :=
  fun n => match scan hit n with
    | none => x n
    | some t => exit t n

theorem spliceHit (x : Stream) (exit : Nat → Stream)
    (shares : ∀ t, Agree x (exit t) t)
    (hit : Stream) (t : Nat) (once : ∀ j, hit j = true ↔ j = t) :
    splice x exit hit = exit t := by
  have late : ∀ n, t ≤ n → scan hit n = some t := by
    intro n h
    induction h with
    | refl =>
      have ht := (once t).mpr rfl
      cases t <;> simp [scan,ht]
    | @step n le ih =>
      change t ≤ n at le
      have ne : n+1 ≠ t := by omega
      simp [scan,once,ne,ih]
  funext n
  by_cases h : t ≤ n
  · simp [splice,late n h]
  · have no : scan hit n = none := (scanNone hit n).mpr (by
      intro j hj
      cases e : hit j
      · rfl
      · have := (once j).mp e
        omega)
    simpa [splice,no] using shares t n (by omega)

theorem reduction (answers : Stream → Prop) (x : Stream)
    (silent : ¬ answers x) (exit : Nat → Stream)
    (shares : ∀ t, Agree x (exit t) t) (yes : ∀ t, answers (exit t))
    (hit : Stream) (unique : ∀ i j, hit i = true → hit j = true → i = j) :
    answers (splice x exit hit) ↔ ∃ t, hit t = true := by
  constructor
  · intro a
    apply Classical.byContradiction
    intro no
    have eq : splice x exit hit = x := by
      funext n
      have h : scan hit n = none := (scanNone hit n).mpr (by
        intro j _
        cases e : hit j
        · rfl
        · exact False.elim (no ⟨j,e⟩))
      simp [splice,h]
    exact silent (eq ▸ a)
  · rintro ⟨t,ht⟩
    have once : ∀ j, hit j = true ↔ j = t :=
      fun j => ⟨fun hj => unique j t hj ht,fun e => e.symm ▸ ht⟩
    rw [spliceHit x exit shares hit t once]
    exact yes t

-- A decision procedure b for the diagonal halting set cannot be in a
-- language that can also run the program "halt exactly when b says no".
theorem strict (halts : Nat → Nat → Prop) (b : Stream)
    (negProgram : ∃ i, ∀ j, halts i j ↔ b j = false) :
    ¬ (∀ i, halts i i ↔ b i = true) := by
  obtain ⟨i,hi⟩ := negProgram
  intro dec
  have e := (hi i).symm.trans (dec i)
  cases h : b i <;> simp [h] at e

-- No binary sequence in the program list avoids its own diagonal value.
theorem noListedAvoider (run : Nat → Nat → Option Bool) (z : Stream)
    (listed : ∃ i, ∀ j, run i j = some (z j)) :
    ¬ (∀ i, run i i ≠ some (z i)) := by
  obtain ⟨i,hi⟩ := listed
  exact fun h => h i (hi i)

-- In contrast the full stream space always contains such a sequence.
theorem existsAvoider (run : Nat → Nat → Option Bool) :
    ∃ z : Stream, ∀ i, run i i ≠ some (z i) := by
  refine ⟨fun i => !(run i i).getD false,?_⟩
  intro i
  cases e : run i i with
  | none => simp
  | some b => cases b <;> simp [e]

end Jump
