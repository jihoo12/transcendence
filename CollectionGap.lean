import Std

/-!
An abstract collection layer for the access gap of draft 0.4.
The coverage and gap premises are inputs, not constructed here.
-/

namespace CollectionGap

def family {I V : Type} (row : I → V) (value : V) : Prop :=
  ∃ i, row i = value

def representedBelow {R V : Type} (access : R → R → Prop)
    (encode : R → V) (b : R) (value : V) : Prop :=
  ∃ r, encode r = value ∧ access r b

/-- A faithful encoding carries the original access gap to a collection of values. -/
theorem faithful_gap {I R V : Type} (access : R → R → Prop)
    (row : I → R) (encode : R → V)
    (faithful : ∀ {x y}, encode x = encode y → x = y)
    (gap : ∀ b, ∃ i, ¬ access (row i) b) :
    ∀ b, ∃ value, family (fun i => encode (row i)) value ∧
      ¬ representedBelow access encode b value := by
  intro b
  obtain ⟨i, unavailable⟩ := gap b
  refine ⟨encode (row i), ⟨i, rfl⟩, ?_⟩
  intro supplied
  obtain ⟨r, same, available⟩ := supplied
  have eq : r = row i := faithful same
  exact unavailable (eq ▸ available)

def StableOn {Q T : Type} (refines : T → T → Prop)
    (display : Q → T → Bool) (bits : Q → Bool) (queries : List Q) : Prop :=
  ∃ s, ∀ t, refines s t → ∀ q, q ∈ queries → display q t = bits q

/-- External coverage of all truth bits suffices for observation in an expansion.
The caller supplies a decidable truth predicate (classically, any predicate). -/
theorem observation_from_coverage {Q T R : Type} (refines : T → T → Prop)
    (display : R → Q → T → Bool)
    (coverage : ∀ bits : Q → Bool, ∃ a, ∀ qs, StableOn refines (display a) bits qs)
    (truth : Q → Prop) [DecidablePred truth] :
    ∃ a, ∀ qs : List Q, ∃ s, ∀ t, refines s t →
      ∀ q, q ∈ qs → (display a q t = true ↔ truth q) := by
  obtain ⟨a, tracks⟩ := coverage (fun q => decide (truth q))
  refine ⟨a, ?_⟩
  intro qs
  obtain ⟨s, agrees⟩ := tracks qs
  refine ⟨s, ?_⟩
  intro t hst q hq
  rw [agrees t hst q hq]
  simp

/-- Negative control: collapsing all records to one value erases the gap.
The representative 0 is accessible to every world, though arbitrary
natural-number records are not. -/
theorem collapse_control :
    (∀ b : Nat, ∃ i : Nat, ¬ i ≤ b) ∧
    (∀ b : Nat, ∀ value : Unit,
      family (fun _ : Nat => ()) value →
      representedBelow (fun r w : Nat => r ≤ w) (fun _ => ()) b value) := by
  constructor
  · intro b
    exact ⟨b + 1, Nat.not_succ_le_self b⟩
  · intro b value _
    cases value
    exact ⟨0, rfl, Nat.zero_le b⟩

#print axioms faithful_gap
#print axioms observation_from_coverage
#print axioms collapse_control

end CollectionGap
