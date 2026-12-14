import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2510_17135

abbrev Matching (n : ℕ) :=
  {p : Equiv.Perm (Fin (2 * n)) // p * p = 1 ∧ ∀ u : Fin (2 * n), p u ≠ u}

noncomputable local instance (n : ℕ) : Fintype (Matching n) := Fintype.ofFinite _

/-- Include the singleton cycles from the common matching edges. -/
def Related {n : ℕ} (μ : Multiset ℕ) (p q : Matching n) : Prop :=
  let σ := p.val * q.val
  σ.cycleType + Multiset.replicate (2 * n - σ.support.card) 1 = μ + μ

noncomputable def adjacency {n : ℕ} (μ : Multiset ℕ) : Matrix (Matching n) (Matching n) ℝ := by
  classical
  exact fun p q => if Related μ p q then 1 else 0

noncomputable def neighborsWithEdge {n : ℕ} (μ : Multiset ℕ)
    (p : Matching n) (u v : Fin (2 * n)) : ℕ :=
  ({q | Related μ p q ∧ q.val u = v} : Set (Matching n)).ncard

/-- Conjecture 1.3, using the quotient eigenvalue of Proposition 5.2. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ μ : Multiset ℕ, μ.sum = n → (∀ t ∈ μ, 0 < t) →
      (2 ≤ μ.count 1 ∨ (n ≠ 4 ∧ μ = {n - 1, 1})) →
      ∀ (u v : Fin (2 * n)), u ≠ v → ∀ p q : Matching n, p.val u = v → q.val u ≠ v →
        let τ := (neighborsWithEdge μ p u v : ℝ) - (neighborsWithEdge μ q u v : ℝ)
        ∀ x : Matching n → ℝ, (∑ a : Matching n, x a) = 0 →
          dotProduct x ((adjacency μ).mulVec x) ≤ τ * (∑ a : Matching n, x a ^ 2) := by
  sorry

end OMA.S_arxiv_2510_17135
