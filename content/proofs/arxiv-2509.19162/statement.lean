import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace OMA.S_arxiv_2509_19162

def HasDiameterBound (G : Type) [Group G] (D : ℕ) : Prop :=
  ∀ S : Set G, Subgroup.closure S = ⊤ →
    (∀ s ∈ S, s⁻¹ ∈ S) →
    ∀ g : G, ∃ w : List G, (∀ a ∈ w, a ∈ S) ∧ w.prod = g ∧ w.length ≤ D

/-- Conjecture 7 on the Cayley diameters of symmetric and alternating groups. -/
theorem main :
    ∀ n : ℕ,
      let D := n ^ 2 / 2 + 4 * n
      HasDiameterBound (Equiv.Perm (Fin n)) D ∧
        HasDiameterBound ↥(alternatingGroup (Fin n)) D := by
  sorry

end OMA.S_arxiv_2509_19162
