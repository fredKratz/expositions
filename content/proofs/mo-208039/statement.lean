import Mathlib

/-! Source: https://mathoverflow.net/questions/208039 -/

namespace OMA.S_mo_208039

/-- The posted update after multiplying by the time step and using D = dy² / dt. -/
noncomputable def step (dx dy dt : ℝ) (p : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  p i j + (p i (j + 1) - 2 * p i j + p i (j - 1)) / 2 -
    (if j < 0 then ((j : ℝ) * dy * dt / dx) * (p i j - p (i - 1) j) else 0) -
    (if 0 < j then ((j : ℝ) * dy * dt / dx) * (p (i + 1) j - p i j) else 0)

/-- Initial mass concentrated at the origin. -/
def origin (i j : ℤ) : ℝ := if i = 0 ∧ j = 0 then 1 else 0

/-- The stated Langevin stencil produces a negative mass after two steps from the origin. -/
theorem main : ∀ dx dy dt : ℝ, 0 < dx → 0 < dy → 0 < dt →
    step dx dy dt (step dx dy dt origin) (-1) 1 = -(dy * dt / (2 * dx)) ∧
    ¬ ∃ p : ℕ → ℤ → ℤ → ℝ,
      p 0 = origin ∧ (∀ n, p (n + 1) = step dx dy dt (p n)) ∧
      ∀ n i j, 0 ≤ p n i j := by sorry

end OMA.S_mo_208039
