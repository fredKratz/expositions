import Mathlib

/-!
# Critical and turning shadowing distances

Source https://arxiv.org/abs/2208.13627

Definitions 3.13 and 3.15, and Conjecture 5.1.
-/

namespace OMA.S_arxiv_2208_13627

open Filter Set
open scoped Topology ContDiff

/-- Region bounded by the curve in polar coordinates about an interior point. -/
def radialRegion (r : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t s : ℝ, 0 ≤ s ∧ s ≤ r t ∧ p = (s * Real.cos t, s * Real.sin t)}

/-- Equation (2.9) in the relative angle, with the front track parametrized
by its polar angle. The absolute angle is the relative angle plus time. -/
def IsShadowRotation (r ρ : ℝ → ℝ) : Prop :=
  ∀ R > 0, ∃ x : ℝ → ℝ, x 0 = 0 ∧
    (∀ t, HasDerivAt x (deriv r t / R * Real.sin (x t) -
      (1 + r t / R * Real.cos (x t))) t) ∧
    Tendsto (fun t : ℝ ↦ 1 + x t / t) atTop (𝓝 (ρ R))

noncomputable def critical (ρ : ℝ → ℝ) : ℝ :=
  sSup {R₀ | 0 < R₀ ∧ ∀ R ∈ Ioc 0 R₀, ρ R = 1}

noncomputable def turning (ρ : ℝ → ℝ) : ℝ :=
  sInf {R₀ | critical ρ ≤ R₀ ∧ (∀ R > R₀, ρ R ≠ 1) ∧
    (MonotoneOn ρ (Ioi R₀) ∨ AntitoneOn ρ (Ioi R₀))}

/-- Critical and turning shadowing distances agree for a smooth strictly convex closed curve. -/
theorem main : ∀ r ρ : ℝ → ℝ, ContDiff ℝ ∞ r →
    Function.Periodic r (2 * Real.pi) → (∀ t, 0 < r t) →
    StrictConvex ℝ (radialRegion r) → IsShadowRotation r ρ →
    critical ρ = turning ρ := by
  sorry

end OMA.S_arxiv_2208_13627
