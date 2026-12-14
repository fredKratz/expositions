import Mathlib

/-!
# The transition between minima of σ-Brjuno functions

Source: Ayreena Bakhtawar, Carlo Carminati, and Stefano Marmi,
*On the minimum of σ-Brjuno functions*, Conjecture 1.5,
https://arxiv.org/abs/2603.08378.
-/

namespace OMA.S_arxiv_2603_08378

open scoped ENNReal

noncomputable def gaussMap (x : ℝ) : ℝ :=
  Int.fract (1 / x)

/-- The value of the σ-Brjuno function, extended by infinity at rational
points and when its nonnegative defining series diverges. -/
noncomputable def brjuno (σ x : ℝ) : ℝ≥0∞ := by
  classical
  exact if Irrational x then
    ∑' j : ℕ, ENNReal.ofReal
      ((∏ i ∈ Finset.range j, gaussMap^[i] x) *
        Real.rpow (gaussMap^[j] x) (-1 / σ))
  else ⊤

/-- The Gauss-map fixed point with every continued-fraction digit equal to `n`. -/
noncomputable def fixedPoint (n : ℕ) : ℝ :=
  (Real.sqrt ((n : ℝ) ^ 2 + 4) - n) / 2

/-- In each parameter interval there is a threshold at which the
minimizer switches between consecutive Gauss-map fixed points.
The parameter σ is positive, so the first interval excludes σ = 0. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ τ ∈ Set.Ioo ((n : ℝ) - 1) (n : ℝ),
        (∀ σ ∈ Set.Ico ((n : ℝ) - 1) τ, 0 < σ →
          IsMinOn (brjuno σ) (Set.Icc 0 1) (fixedPoint n)) ∧
        (∀ σ ∈ Set.Icc τ (n : ℝ),
          IsMinOn (brjuno σ) (Set.Icc 0 1) (fixedPoint (n + 1))) := by
  sorry

end OMA.S_arxiv_2603_08378
