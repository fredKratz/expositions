import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory

namespace OMA.S_arxiv_2503_23286

/-- The multiple zeta-star value of an admissible positive-depth index. -/
noncomputable def zetaStar {r : ℕ} (k : Fin (r + 1) → ℕ) : ℝ :=
  ∑' n : {n : Fin (r + 1) → ℕ // Antitone n ∧ ∀ i, 0 < n i},
    1 / ∏ i : Fin (r + 1), (n.val i : ℝ) ^ k i

def approximable (f : ℕ → ℝ) : Set ℝ :=
  {x | 1 ≤ x ∧ ∀ R : ℕ,
    ∃ (r : ℕ) (k : Fin (r + 1) → ℕ),
      R ≤ r + 1 ∧ 2 ≤ k 0 ∧ (∀ i, 1 ≤ k i) ∧
      |x - zetaStar k| <
        1 / Real.rpow 2 ((↑(∑ i : Fin (r + 1), k i) : ℝ) + f (r + 1))}

/-- Li, Conjecture 1.3, on full measure for approximation by multiple
zeta-star values when the series of depth-dependent weights diverges. -/
theorem main :
    ∀ f : ℕ → ℝ, (∀ r : ℕ, 0 < r → 1 ≤ f r) →
      ¬ Summable (fun r : ℕ => 1 / Real.rpow 2 (f (r + 1))) →
      volume (Set.Ioi (1 : ℝ) \ approximable f) = 0 := by
  sorry

end OMA.S_arxiv_2503_23286
