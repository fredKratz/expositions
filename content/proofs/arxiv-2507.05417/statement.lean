import Mathlib

/-!
# Exponential singularity bounds for random band matrices with bandwidth above the square-root scale

Source: https://arxiv.org/abs/2507.05417 (Yi Han, Remark 1.7)

Use deterministic integer offsets everywhere and independent uniform signs
inside the central band. The bound is uniform in the offsets. This covers
independent random backgrounds by averaging over deterministic profiles.
-/

namespace OMA.S_arxiv_2507_05417

/-- Put independent signs on the band, then add the integer background. -/
def shiftedBand {n : ℕ} (d : ℕ) (background : Matrix (Fin n) (Fin n) ℤ)
    (signs : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => background i j +
    if ((i.val : ℤ) - (j.val : ℤ)).natAbs ≤ d then
      if signs i j then 1 else -1
    else 0

/-- Count sign assignments giving a singular matrix and divide by the total
number of equally likely assignments. Signs outside the band are ignored. -/
noncomputable def singularProbability {n : ℕ} (d : ℕ)
    (background : Matrix (Fin n) (Fin n) ℤ) : ℝ :=
  (Set.ncard {signs : Fin n → Fin n → Bool |
    (shiftedBand d background signs).det = 0} : ℝ) / (2 : ℝ) ^ (n * n)

theorem main : ∀ α : ℝ, 1 / 2 < α → α < 1 → ∀ β : ℝ, 0 < β →
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∃ N : ℕ,
      ∀ (n d : ℕ), N ≤ n → (n : ℝ) ^ α ≤ (d : ℝ) →
        (d : ℝ) ≤ (n : ℝ) ^ (1 - β) →
        ∀ background : Matrix (Fin n) (Fin n) ℤ,
          singularProbability d background ≤ Real.exp (-c * (n : ℝ) ^ γ) := by
  sorry

end OMA.S_arxiv_2507_05417
