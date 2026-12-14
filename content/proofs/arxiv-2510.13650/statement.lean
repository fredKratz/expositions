import Mathlib

/-!
Parker and Goluskin, Conjecture 4.1 (https://arxiv.org/abs/2510.13650).
For a compact invariant set, smooth functions on the set are viewed as
restrictions of functions smooth on a neighborhood (equivalently of globally
smooth functions, using a cutoff). The first components of the observable are
the original coordinates, up to reordering. A positive definite symmetric
bilinear form represents the matrix Q. The weak-* closed convex hull condition
is stated in its equivalent separation form using bounded continuous tests.
-/

open MeasureTheory
open scoped Interval BoundedContinuousFunction

namespace OMA.S_arxiv_2510_13650

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure FlowOn (Ω : Set E) (f : E → E) where
  apply : ℝ → E → E
  continuous : Continuous (Function.uncurry apply)
  at_zero : ∀ x ∈ Ω, apply 0 x = x
  mapsTo : ∀ t ≥ 0, Set.MapsTo (apply t) Ω Ω
  solves : ∀ x ∈ Ω, ∀ t ≥ 0,
    HasDerivWithinAt (fun s => apply s x) (f (apply t x)) (Set.Ici 0) t

def IsPeriod {Ω : Set E} {f : E → E} (Φ : FlowOn Ω f) (x : E) (t : ℝ) : Prop :=
  x ∈ Ω ∧ f x ≠ 0 ∧ 0 < t ∧ Φ.apply t x = x

noncomputable def orbitAverage {Ω : Set E} {f : E → E} (Φ : FlowOn Ω f)
    (g : E →ᵇ ℝ) (x : E) (t : ℝ) : ℝ :=
  (∫ s in 0..t, g (Φ.apply s x)) / t

def WeakApproximation [MeasurableSpace E] {Ω : Set E} {f : E → E}
    (Φ : FlowOn Ω f) : Prop :=
  ∀ μ : ProbabilityMeasure E, (μ : Measure E) Ωᶜ = 0 →
    (∀ t ≥ 0, Measure.map (Φ.apply t) (μ : Measure E) = μ) →
    (μ : Measure E) ({x | f x = 0}ᶜ) ≠ 0 →
    ∀ (g : E →ᵇ ℝ) (b : ℝ),
    (∀ x t, IsPeriod Φ x t → orbitAverage Φ g x t ≤ b) →
    ∫ x, g x ∂(μ : Measure E) ≤ b

noncomputable def along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → E) (w : E → F) (x : E) : F :=
  fderiv ℝ w x (f x)

def observable {m : ℕ} (w : E → (Fin m → ℝ)) (x : E) : E × (Fin m → ℝ) :=
  (x, w x)

theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (Ω : Set E) (f : E → E) (Φ : FlowOn Ω f),
    IsCompact Ω → ContDiff ℝ 2 f → WeakApproximation Φ →
    (∃ x t, IsPeriod Φ x t) →
    ∀ T : ℝ, 0 < T → (∀ x t, IsPeriod Φ x t → T ≤ t) →
    ∀ B : ℝ, (2 * Real.pi / T) ^ 2 < B →
    ∃ (m : ℕ) (V : E → ℝ) (w : E → (Fin m → ℝ))
      (Q : (E × (Fin m → ℝ)) →L[ℝ] (E × (Fin m → ℝ)) →L[ℝ] ℝ),
      ContDiff ℝ 1 V ∧ ContDiff ℝ 2 w ∧
      (∀ x y, Q x y = Q y x) ∧ (∀ x ≠ 0, 0 < Q x x) ∧
      ∀ x ∈ Ω,
        let a := along f (observable w)
        0 ≤ B * Q (a x) (a x) - Q (along f a x) (along f a x) + along f V x := by
  sorry

end OMA.S_arxiv_2510_13650
