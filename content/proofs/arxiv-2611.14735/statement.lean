import Mathlib

namespace OMA.S_arxiv_2611_14735

open scoped BigOperators

private def countBin {N n : ℕ} (draw : Fin N → Fin n) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j => (draw j).val = i).card

private def linearStatistic {N n : ℕ} (draw : Fin N → Fin n) : ℕ :=
  ∑ i ∈ Finset.range (n - 1),
    ((countBin draw (i + 1) : ℤ) - (countBin draw i : ℤ)).natAbs

/-- All labelled draws are equally likely, so their count vector
has the uniform multinomial distribution. The statistic uses only
consecutive bin pairs of the open chain. -/
private noncomputable def linearVariance (N n : ℕ) : ℝ :=
  let outcomes := (Finset.univ : Finset (Fin N → Fin n))
  let mean := (∑ draw ∈ outcomes, (linearStatistic draw : ℝ)) / (n : ℝ) ^ N
  (∑ draw ∈ outcomes, ((linearStatistic draw : ℝ) - mean) ^ 2) / (n : ℝ) ^ N

private def isMaximizer (N n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → linearVariance N m ≤ linearVariance N n

/-- Banić and Elezović, arXiv:2611.14735
(https://arxiv.org/html/2611.14735), Section 4.
The exact maximizing bin counts lie in a common compact window on the
square-root scale. Maximizing the variance is equivalent to maximizing
the paper's normalized dispersion at a fixed positive sample size. -/
theorem main :
    ∃ lower upper : ℝ, 0 < lower ∧ lower ≤ upper ∧
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        (∃ n : ℕ, isMaximizer N n) ∧
        ∀ n : ℕ, isMaximizer N n →
          lower * Real.sqrt (N : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ upper * Real.sqrt (N : ℝ) := by
  sorry

end OMA.S_arxiv_2611_14735
