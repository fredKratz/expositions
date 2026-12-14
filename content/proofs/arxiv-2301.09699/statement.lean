import Mathlib

namespace OMA.S_arxiv_2301_09699

open scoped BigOperators

/-- The divided difference on the first `n+1` logarithmic factorial nodes,
for the values `0, 1, …, n`. The constant offset of two is added separately. -/
noncomputable def newtonCoeff (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (k : ℝ) /
      ((∏ i ∈ Finset.range k,
        Real.log (((k + 1).factorial : ℝ) / ((i + 1).factorial : ℝ))) *
      (∏ i ∈ Finset.range (n - k),
        Real.log (((k + 1).factorial : ℝ) / ((k + i + 2).factorial : ℝ))))

noncomputable def newtonTerm (x : ℝ) (n : ℕ) : ℝ :=
  newtonCoeff n *
    ∏ i ∈ Finset.range n, Real.log (x / ((i + 1).factorial : ℝ))

/-- Conjecture 3.1 of the paper. The principal inverse lies to the right
of the unique positive stationary point of the gamma function.
Source: https://arxiv.org/html/2301.09699 -/
theorem main :
    ∀ a : ℝ, 0 < a → deriv Real.Gamma a = 0 →
      ∀ x : ℝ, Real.Gamma a < x →
        ∃ y : ℝ, a < y ∧ Real.Gamma y = x ∧ HasSum (newtonTerm x) (y - 2) := by
  sorry

end OMA.S_arxiv_2301_09699
