import Mathlib

/-!
# Instantaneous absorption for the direction-dependent telegraph process

Enzo Orsingher and Manfred Marvin Marchione, *One-dimensional and planar random
motions with variable propagation speeds*, the hydrodynamic-limit conjecture
in the abstract and Section 5, with the particular speeds in equation (63).
https://arxiv.org/abs/2601.17541

The sign is the fair initial direction flipped at each Poisson arrival. The
position is the variation-of-constants solution of equations (65) and (66).
The hydrodynamic scaling keeps the squared speed scale divided by the switching
rate bounded. Absorption at positive times is stated as convergence in
probability to the point one half, equivalently convergence in law to that
point mass. The point one half is forced by equation (75).
-/

namespace OMA.S_arxiv_2601_17541

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

structure PoissonSwitches {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (rate : NNReal) (N : ℝ → Ω → ℕ) (initial : Ω → Bool) : Prop where
  joint : Measurable (Function.uncurry N)
  start : ∀ ω, N 0 ω = 0
  monotone : ∀ ω, Monotone (fun t ↦ N t ω)
  rightContinuous : ∀ t ≥ 0, ∀ ω, ContinuousWithinAt (fun s ↦ N s ω) (Ici t) t
  increments : HasIndepIncrements (fun t : NNReal ↦ N (t : ℝ)) μ
  poisson : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    Measure.map (fun ω ↦ N t ω - N s ω) μ = poissonMeasure (rate * Real.toNNReal (t - s))
  initialMeasurable : Measurable initial
  fair : μ {ω | initial ω = true} = 1 / 2
  independent : IndepFun initial (fun ω ↦ fun t : NNReal ↦ N (t : ℝ) ω) μ

def direction {Ω : Type} (N : ℝ → Ω → ℕ) (initial : Ω → Bool) (t : ℝ) (ω : Ω) : ℝ :=
  (if initial ω then 1 else -1) * (-1 : ℝ) ^ N t ω

noncomputable def position {Ω : Type} (c x₀ : ℝ) (N : ℝ → Ω → ℕ)
    (initial : Ω → Bool) (t : ℝ) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) + (x₀ - 1 / 2) * Real.exp (-c * t) +
    (∫ s in Ioc 0 t, c * Real.exp (-c * (t - s)) * direction N initial s ω) / 2

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ],
    ∀ (x₀ : ℝ), x₀ ∈ Ioo 0 1 → ∀ (c : ℕ → ℝ) (rate : ℕ → NNReal)
    (N : ℕ → ℝ → Ω → ℕ) (initial : ℕ → Ω → Bool),
    (∀ k, 0 < c k ∧ 0 < rate k ∧ PoissonSwitches μ (rate k) (N k) (initial k)) →
    Tendsto c atTop atTop → Tendsto (fun k ↦ (rate k : ℝ)) atTop atTop →
    (∃ bound : ℝ, ∀ᶠ k in atTop, (c k) ^ 2 / (rate k : ℝ) ≤ bound) →
    ∀ t : ℝ, 0 < t →
      TendstoInMeasure μ (fun k ↦ position (c k) x₀ (N k) (initial k) t) atTop
        (fun _ ↦ (1 / 2 : ℝ)) := by
  sorry

end OMA.S_arxiv_2601_17541
