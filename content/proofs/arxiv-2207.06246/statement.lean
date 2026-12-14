import Mathlib

/-!
# Normalized gradient flow optimization in the training of ReLU artificial neural networks

Source: https://arxiv.org/abs/2207.06246, Abstract and Section 1
(Simon Eberle, Arnulf Jentzen, Adrian Riekert, and Georg Weiss)

In Section 3 (Theorem 3.10), Eberle, Jentzen, Riekert, and Weiss prove that for shallow ReLU
artificial neural networks with one-dimensional layers `(L, ℓ₀, ℓ₁, ℓ₂) = (2, 1, 1, 1)` and
uniformly distributed input data, every trajectory of their normalized gradient flow on the
unit-norm submanifold is globally bounded for every Lipschitz continuous target function.
In the Abstract and Introduction, they pose the open problem of proving or disproving the
global boundedness of trajectories of the standard unconstrained gradient flow on the entire
parameter space `ℝ⁴` for every Lipschitz continuous target function on `[a, b]`, even in this
shallow `(2, 1, 1, 1)` situation.

Here a parameter vector `θ : Fin 4 → ℝ` encodes `(w, b, v, c) = (θ 0, θ 1, θ 2, θ 3)`, the
network realization is `s ↦ v * max (w * s + b) 0 + c`, the `L²`-risk on `[a, b]` with respect
to Lebesgue measure is `∫ s in a..b, (realization θ s - f s)^2`, and `grad a b f θ` is the
generalized gradient obtained as the pointwise limit of smooth ReLU approximations
(Setting 2.1, using `1_{(0, ∞)}` as the weak derivative of ReLU). A standard gradient flow
trajectory satisfies `Θ t = Θ 0 - ∫ u in 0..t, grad a b f (Θ u)` for all `t ≥ 0`.
-/

namespace OMA.S_arxiv_2207_06246

open MeasureTheory

/-- Realization of a shallow `(2, 1, 1, 1)` ReLU network with parameters
`θ = (w, b, v, c) : Fin 4 → ℝ`. -/
noncomputable def realization (θ : Fin 4 → ℝ) (s : ℝ) : ℝ :=
  θ 2 * max (θ 0 * s + θ 1) 0 + θ 3

/-- Generalized gradient of the `L²`-risk `θ ↦ ∫ s in a..b, (realization θ s - f s)^2`
with respect to Lebesgue measure on `[a, b]`, matching Setting 2.1 of arXiv:2207.06246. -/
noncomputable def grad (a b : ℝ) (f : ℝ → ℝ) (θ : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![2 * θ 2 * ∫ s in a..b, (realization θ s - f s) * s *
      (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0),
    2 * θ 2 * ∫ s in a..b, (realization θ s - f s) *
      (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0),
    2 * ∫ s in a..b, (realization θ s - f s) * max (θ 0 * s + θ 1) 0,
    2 * ∫ s in a..b, (realization θ s - f s)]

/-- Every trajectory of the standard unconstrained gradient flow for a shallow `(2, 1, 1, 1)`
ReLU network trained on `[a, b]` with Lebesgue measure and a Lipschitz continuous target
function `f` is globally bounded. -/
theorem main :
    ∀ (a b : ℝ), a < b →
    ∀ (f : ℝ → ℝ), (∃ L : NNReal, LipschitzOnWith L f (Set.Icc a b)) →
    ∀ (Θ : ℝ → Fin 4 → ℝ),
      (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t) →
      (∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u)) →
      ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖Θ t‖ ≤ C := by
  sorry

end OMA.S_arxiv_2207_06246
