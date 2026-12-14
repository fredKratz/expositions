import Mathlib

namespace OMA.S_arxiv_2610_17046

open Filter
open scoped BigOperators Topology

/-- The expectation of the product of the two absolute adjacent count
differences in the uniform three-bin multinomial model of (5.1). -/
private noncomputable def adjacentMoment (l : ℕ) : ℝ :=
  (∑ x ∈ Finset.range (l + 1), ∑ y ∈ Finset.range (l - x + 1),
    let z := l - x - y
    (l.choose x : ℝ) * ((l - x).choose y : ℝ) *
      |(y : ℝ) - (x : ℝ)| * |(z : ℝ) - (y : ℝ)|) / (3 : ℝ) ^ l

private noncomputable def scaledRemainder (l : ℕ) : ℝ :=
  let leading := 2 * Real.sqrt 3 / (3 * Real.pi) + 1 / 9
  let firstCorrection := -(2 * Real.sqrt 3) / (9 * Real.pi)
  (l : ℝ) * (adjacentMoment l - leading * (l : ℝ) - firstCorrection)

/-- Banić and Elezović, arXiv:2610.17046, Conjecture 7.7
(https://arxiv.org/html/2610.17046).
The exact residue-class coefficients in Lemma 7.3 give the stated
closed form for the averaged second-order adjacent constant. -/
theorem main :
    Tendsto (fun k : ℕ => scaledRemainder (3 * k)) atTop
      (𝓝 (32 * Real.sqrt 3 / (81 * Real.pi))) ∧
    Tendsto (fun k : ℕ => scaledRemainder (3 * k + 1)) atTop
      (𝓝 (-(22 * Real.sqrt 3) / (81 * Real.pi))) ∧
    Tendsto (fun k : ℕ => scaledRemainder (3 * k + 2)) atTop
      (𝓝 (-(22 * Real.sqrt 3) / (81 * Real.pi))) := by
  sorry

end OMA.S_arxiv_2610_17046
