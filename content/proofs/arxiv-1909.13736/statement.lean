import Mathlib

namespace OMA.S_arxiv_1909_13736

open Filter MeasureTheory
open scoped Topology ContDiff

noncomputable abbrev intervalMeasure (a b : ℝ) : Measure ℝ :=
  volume.restrict (Set.Ioo a b)

noncomputable abbrev IntervalL2 (a b : ℝ) := Lp ℝ 2 (intervalMeasure a b)

/-- On a bounded interval, an L² function belongs to Hʳ when its r-th
distributional derivative also belongs to L². -/
def IsWeakDerivative {a b : ℝ} (r : ℕ) (f g : IntervalL2 a b) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.Ioo a b →
    (∫ x, f x * iteratedDeriv r φ x ∂(intervalMeasure a b)) =
      (-1 : ℝ)^r * (∫ x, g x * φ x ∂(intervalMeasure a b))

/-- The optimal approximation constant in equation (1), taking the infimum
over constants certified by an n-dimensional linear subspace of L²(a,b). -/
noncomputable def width (a b : ℝ) (r n : ℕ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∃ V : Submodule ℝ (IntervalL2 a b),
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V = n ∧
    ∀ f g : IntervalL2 a b, IsWeakDerivative r f g →
      Metric.infDist f (V : Set (IntervalL2 a b)) ≤ C * ‖g‖}

/-- Conjecture 1 of Bressan, Floater and Sande, "On best constants in L²
approximation", https://arxiv.org/abs/1909.13736. -/
theorem main : ∀ (a b : ℝ), a < b → ∀ r : ℕ, 1 ≤ r →
    Tendsto (fun n : ℕ =>
      |Real.rpow (width a b r n) (-(1 : ℝ) / r) -
        ((n : ℝ) - ((r : ℝ) - 1) / 2) * Real.pi / (b - a)|)
      atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_1909_13736
