import Mathlib

namespace OMA.S_arxiv_2607_15741

open Polynomial

/-- The three power relations in the integral polynomial ring. -/
noncomputable def powerRelations (N : ℕ) : Ideal (Polynomial ℤ) :=
  Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set (Polynomial ℤ))

abbrev RingAt (N : ℕ) := Polynomial ℤ ⧸ powerRelations N

/-- Problem 1 in Section 5.3 of https://arxiv.org/html/2607.15741. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∀ N : ℕ, 0 < N →
      Finite (RingAt N) ∧ Real.log (Nat.card (RingAt N) : ℝ) ≤ ε * (N : ℝ) ^ 2 + c := by
  sorry

end OMA.S_arxiv_2607_15741
