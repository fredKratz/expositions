import Mathlib

namespace OMA.S_arxiv_2010_03890

open scoped Matrix.Norms.Operator

/-- The product of the first k pairs, with later pairs on the left. -/
noncomputable def prefixProduct {d e : ℕ}
    (a : ℕ → Matrix (Fin d) (Fin e) ℝ) (b : ℕ → Matrix (Fin e) (Fin d) ℝ) :
    ℕ → Matrix (Fin d) (Fin d) ℝ
  | 0 => 1
  | k + 1 => (a k * b k) * prefixProduct a b k

/-- A response from B that keeps every nonempty prefix within the given bound,
measured in the operator norm induced by the vector sup norm. -/
def HasResponse {d e : ℕ} (B : Finset (Matrix (Fin e) (Fin d) ℝ))
    (a : ℕ → Matrix (Fin d) (Fin e) ℝ) (C : ℝ) : Prop :=
  ∃ b : ℕ → Matrix (Fin e) (Fin d) ℝ,
    (∀ k, b k ∈ B) ∧ ∀ k, ‖prefixProduct a b (k + 1)‖ ≤ C

/-- Kozyakin's Question 1 for finite sets of real rectangular matrices. -/
theorem main :
    ∀ (d e : ℕ), 0 < d → 0 < e →
    ∀ (A : Finset (Matrix (Fin d) (Fin e) ℝ)) (B : Finset (Matrix (Fin e) (Fin d) ℝ)),
    (∀ a : ℕ → Matrix (Fin d) (Fin e) ℝ, (∀ k, a k ∈ A) →
      ∃ C : ℝ, 0 < C ∧ HasResponse B a C) →
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ → Matrix (Fin d) (Fin e) ℝ,
      (∀ k, a k ∈ A) → HasResponse B a C := by
  sorry

end OMA.S_arxiv_2010_03890
