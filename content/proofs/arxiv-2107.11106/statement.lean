import Mathlib

/-!
# Monotonicity of the minimal travelling-wave speed

Colson, Sánchez-Garduño, Byrne, Maini and Lorenzi, arXiv:2107.11106.
Source: https://arxiv.org/abs/2107.11106
Credit: @SaveEnergy

We use the desingularized travelling-wave system (2.11) and the region
(2.13). The change of independent variable (2.7) preserves the wave speed.
At zero far-field density the matrix profile vanishes (Remark 2.1).
The conjecture in the abstract concerns the minimal speed for far-field
densities below one (Lemma 3.14 and Figure 2). At density one waves exist
at every positive speed, and the speed selected in simulations is a
different quantity (Section 4.1).
-/

namespace OMA.S_arxiv_2107_11106

open Filter
open scoped Topology

/-- Speeds admitting a heteroclinic profile with the specified far-field density. -/
def waveSpeeds (κ density : ℝ) : Set ℝ :=
  {c | 0 < c ∧ ∃ n p m : ℝ → ℝ,
    (∀ y, HasDerivAt n (p y) y ∧
      HasDerivAt p (-c * p y - (1 - n y) * n y * (1 - m y)) y ∧
      HasDerivAt m (κ / c * m y * (1 - m y) * n y) y) ∧
    (∀ y, 0 < n y ∧ n y < 1 ∧ p y < 0 ∧
      ((density = 0 ∧ m y = 0) ∨ (0 < m y ∧ m y < density))) ∧
    Tendsto (fun y => (n y, p y, m y)) atBot (𝓝 (1, 0, 0)) ∧
    Tendsto (fun y => (n y, p y, m y)) atTop (𝓝 (0, 0, density))}

/-- The lower endpoint of the admissible wave speeds. -/
noncomputable def minimalSpeed (κ density : ℝ) : ℝ :=
  sInf (waveSpeeds κ density)

/-- The minimal speed is nondecreasing in the degradation rate and
nonincreasing in the density ahead of the front. -/
theorem main :
    (∀ density ∈ Set.Ico (0 : ℝ) 1, MonotoneOn (fun κ => minimalSpeed κ density) (Set.Ioi 0)) ∧
    (∀ κ ∈ Set.Ioi (0 : ℝ), AntitoneOn (minimalSpeed κ) (Set.Ico 0 1)) := by
  sorry

end OMA.S_arxiv_2107_11106
