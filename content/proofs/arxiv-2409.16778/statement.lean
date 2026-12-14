import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card

namespace OMA.S_arxiv_2409_16778

/-- Each edge is represented by its endpoints in increasing order. -/
def UniqueOnCliques {n m : ℕ} (t : ℕ) (color : Fin n → Fin n → Fin m) : Prop :=
  ∀ S : Finset (Fin n), S.card = t →
    ∃ u ∈ S, ∃ v ∈ S, u < v ∧
      ∀ x ∈ S, ∀ y ∈ S, x < y → color x y = color u v → x = u ∧ y = v

/-- The subpolynomial unique-colour conjecture for cliques, Conjecture 1.19. -/
theorem main :
    ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.rpow (n : ℝ) ε ∧
          ∃ color : Fin n → Fin n → Fin m, UniqueOnCliques t color := by
  sorry

end OMA.S_arxiv_2409_16778
