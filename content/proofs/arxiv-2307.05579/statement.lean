import Mathlib

namespace OMA.S_arxiv_2307_05579

/-- The Fitting subgroup is the join of the nilpotent normal subgroups. -/
def fittingSubgroup (G : Type) [Group G] : Subgroup G :=
  sSup {N : Subgroup G | N.Normal ∧ Group.IsNilpotent N}

/-- Conjecture C, the sharp logarithmic lower bound for the number of conjugacy classes. -/
theorem main :
    ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
      p ∣ (fittingSubgroup G).index →
      (p : ℝ) / Real.logb 2 (p : ℝ) ≤ (Nat.card (ConjClasses G) : ℝ) := by
  sorry

end OMA.S_arxiv_2307_05579
