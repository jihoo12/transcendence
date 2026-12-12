import Std

namespace Certificates

-- Histories are stored in reverse order. n is the number of rounds
-- remaining, so each response depends only on what came before it.
abbrev Hist := List (Nat × Nat)
abbrev Payoff := Hist → Prop
abbrev Names := Nat → Hist → Nat → Nat → Nat → Bool

def win (p : Payoff) : Nat → Hist → Prop
  | 0, h => p h
  | n+1, h => ∀ u, ∃ v, win p n ((u,v)::h)

def unary (v i : Nat) : Bool := decide (i < v)

-- Only the prefix of length v+1 is certified permanently, including
-- its first zero. The rest of the row need not stabilize.
def names (a : Names) (n : Nat) (h : Hist) (u v : Nat) :=
  ∃ s, ∀ t, s ≤ t → ∀ i, i ≤ v → a n h u i t = unary v i

theorem unique {a : Names} {n u v w : Nat} {h : Hist}
    (p : names a n h u v) (q : names a n h u w) : v = w := by
  obtain ⟨s,l⟩ := p
  obtain ⟨r,k⟩ := q
  have bit : ∀ i, i ≤ v → i ≤ w → unary v i = unary w i :=
    fun i b c => (l _ (Nat.le_max_left s r) i b).symm.trans
       (k _ (Nat.le_max_right s r) i c)
  rcases Nat.lt_trichotomy v w with lt | eq | gt
  · have e := bit v (Nat.le_refl _) (Nat.le_of_lt lt)
    simp [unary,lt] at e
  · exact eq
  · have e := bit w (Nat.le_of_lt gt) (Nat.le_refl _)
    simp [unary,gt] at e

-- A certificate may be supplied separately for each complete challenge
-- list. The same names must be used on every list.
def passes (a : Names) (p : Payoff) : List Nat → Hist → Prop
  | [], h => p h
  | u::us, h => ∃ v, names a us.length h u v ∧ passes a p us ((u,v)::h)

def covers (a : Names) (p : Payoff) (n : Nat) (h : Hist) :=
  ∀ us : List Nat, us.length = n → passes a p us h

theorem sound {a : Names} {p : Payoff} {n : Nat} {h : Hist}
    (c : covers a p n h) : win p n h := by
  induction n generalizing h with
  | zero => exact c [] rfl
  | succ n ih =>
    intro u
    have l := c (u :: List.replicate n 0) (by simp)
    rw [passes,List.length_replicate] at l
    obtain ⟨v,good,_⟩ := l
    refine ⟨v,ih ?_⟩
    intro us eq
    have r := c (u :: us) (by simp [eq])
    rw [passes,eq] at r
    obtain ⟨w,t,k⟩ := r
    have e := unique good t
    subst w
    exact k

-- No existence of a uniform real choosing the winning replies is
-- required. Each reply has a finite least value defined by the formula.
def leastReply (p : Payoff) (n : Nat) (h : Hist) (u v : Nat) :=
  win p n ((u,v)::h) ∧ ∀ i, i < v → ¬win p n ((u,i)::h)

theorem least {p : Payoff} {n : Nat} {h : Hist} {u : Nat}
    (w : ∃ v, win p n ((u,v)::h)) : ∃ v, leastReply p n h u v := by
  obtain ⟨v,t⟩ := w
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases b : ∃ i, i < v ∧ win p n ((u,i)::h)
    · obtain ⟨i,m,k⟩ := b
      exact ih i m k
    · exact ⟨v,t,fun i m k => b ⟨i,m,k⟩⟩

theorem complete {a : Names} {p : Payoff}
    {n : Nat} {h : Hist}
    (approx : ∀ k, k < n → ∀ l u v, leastReply p k l u v → names a k l u v)
    (w : win p n h) : covers a p n h := by
  intro us eq
  subst n
  induction us generalizing h with
  | nil => exact w
  | cons u us ih =>
    obtain ⟨v,t⟩ := least (w u)
    exact ⟨v,approx _ (Nat.lt_succ_self _) _ _ _ t,
      ih (fun k m => approx k (Nat.lt_succ_of_lt m)) t.1⟩

theorem compression {p : Payoff} (available : Names → Prop)
    (n : Nat) (h : Hist)
    (supply : ∃ a, available a ∧
      ∀ k, k < n → ∀ l u v, leastReply p k l u v → names a k l u v) :
    win p n h ↔ ∃ a, available a ∧ covers a p n h := by
  constructor
  · intro w
    obtain ⟨a,b,c⟩ := supply
    exact ⟨a,b,complete c w⟩
  · rintro ⟨a,_,c⟩
    exact sound c

end Certificates
