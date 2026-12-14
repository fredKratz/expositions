import Mathlib

/-!
# Maximal d-spectra of arithmetic frames

Source: https://arxiv.org/abs/2606.08547.
The d-operator is the join of the double pseudocomplements of compact
elements below the argument. The spectrum consists of the maximal proper
fixed elements, with the opens of Definition 6.1.
-/

namespace OMA.S_arxiv_2606_08547

universe u

open Set TopologicalSpace

noncomputable def dOperator {L : Type u} [Order.Frame L] (a : L) : L :=
  sSup {b | ∃ k : L, IsCompactElement k ∧ k ≤ a ∧ b = kᶜᶜ}

def MaxDSpectrum (L : Type u) [Order.Frame L] :=
  {a : L // dOperator a = a ∧ a ≠ ⊤ ∧
    ∀ b : L, dOperator b = b → a < b → b = ⊤}

instance {L : Type u} [Order.Frame L] : TopologicalSpace (MaxDSpectrum L) :=
  TopologicalSpace.generateFrom (Set.range fun a : L => {p : MaxDSpectrum L | ¬ a ≤ p.val})

/-- Every compact Hausdorff space is homeomorphic to the maximal d-spectrum
of an arithmetic frame. -/
theorem main : ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    ∃ (L : Type u) (frame : Order.Frame L),
      letI := frame
      (∀ a : L, sSup {k : L | IsCompactElement k ∧ k ≤ a} = a) ∧
      (∀ k l : L, IsCompactElement k → IsCompactElement l → IsCompactElement (k ⊓ l)) ∧
      Nonempty (X ≃ₜ MaxDSpectrum L) := by sorry

end OMA.S_arxiv_2606_08547
