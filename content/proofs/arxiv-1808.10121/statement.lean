import Mathlib

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.S_arxiv_1808_10121

/-- Indices 2j-2 and 2j-1 represent (j,j) and (j+1,j).
The second coordinate supplies the unnormalized Gibbs weight. -/
private noncomputable def weight (x : ℕ) : ℝ :=
  1 / ((x / 2 + 1 : ℕ) : ℝ) ^ 2

private noncomputable def transition (a : ℝ) (x y : ℕ) : ℝ≥0∞ :=
  let up := (1 / 2 + 4 / a) * (weight (x + 1) / (weight x + weight (x + 1)))
  let down := if x = 0 then 0 else
    (1 / 2 - 4 / a) * (weight (x - 1) / (weight x + weight (x - 1)))
  ENNReal.ofReal (if y = x then 1 - up - down else
    if y = x + 1 then up else if y + 1 = x then down else 0)

/-- Finite path probabilities for the walk starting at (1,1).
The direction weights follow Equation (4) in Łatuszyński, Roberts and
Rosenthal and the flattened transitions in Lemma 4.1 of Li and Rosenthal. -/
private def HasStairLaw (a : ℕ → ℝ) (μ : Measure (ℕ → ℕ)) : Prop :=
  ∀ (n : ℕ) (segment : Fin (n + 1) → ℕ),
    μ {path | ∀ i : Fin (n + 1), path i.val = segment i} =
      if segment 0 = 0 then
        ∏ i : Fin n, transition (a (i.val + 1)) (segment i.castSucc) (segment i.succ)
      else 0

/-- The open conjecture in Definition 1.2 of Li and Rosenthal.
The walk has a nondecreasing deterministic schedule tending to infinity
and its position tends to infinity almost surely. -/
theorem main :
    ∃ a : ℕ → ℝ, (∀ n, 8 ≤ a n) ∧ Monotone a ∧ Tendsto a atTop atTop ∧
      ∃ μ : Measure (ℕ → ℕ), IsProbabilityMeasure μ ∧ HasStairLaw a μ ∧
        μ {path | Tendsto path atTop atTop} = 1 := by
  sorry

end OMA.S_arxiv_1808_10121
