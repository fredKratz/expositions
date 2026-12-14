import Mathlib

/-!
# A compound Poisson perspective of Ewens-Pitman sampling model

Dolera and Favaro, https://arxiv.org/abs/2111.02731, Section 3.
The EPPF coefficients for the conditional stable Poisson–Kingman law are
given by Pitman, https://arxiv.org/abs/math/0210396, Sections 5.3–5.4.
At index one half the formula is Pitman's Corollary 16 with the Hermite
integral (102). The conditioning parameter is positive, with total mass
`t = (sqrt 2 * ell) ^ (-1 / alpha)`.

For both laws the same positive block-size factors multiply the EPPF
coefficient for a partition with `k` blocks. Equality of the frequency
laws is therefore equivalent to equality of these coefficients. The scale
of the gamma variable is absorbed into its independent mixing factor.
-/

open MeasureTheory Set Real Filter ProbabilityTheory
open scoped BigOperators Topology

namespace OMA.S_arxiv_2111_02731

noncomputable section

def levyDensity (t : ℝ) : ℝ :=
  if 0 < t then exp (-(1 / (4 * t))) / (2 * sqrt π * t ^ (3 / 2 : ℝ)) else 0

def StableDensity (α : ℝ) (f : ℝ → ℝ) : Prop :=
  if α = 1 / 2 then f = levyDensity
  else ContinuousOn f (Ioi 0) ∧ (∀ t > 0, 0 < f t) ∧
    (∀ s ≥ 0, (∫ t in Ioi 0, exp (-(s * t)) * f t) = exp (-(s ^ α)))

def hermite (m : ℕ) (ell : ℝ) : ℝ :=
  if m = 0 then 1 else
    (2 : ℝ) ^ ((m : ℝ) / 2 - 1) / (m - 1).factorial *
      ∫ x in Ioi (0 : ℝ), (exp (-x) * x ^ ((m : ℝ) / 2 - 1)) * exp (-(ell * sqrt (2 * x)))

def pkWeight (α : ℝ) (f : ℝ → ℝ) (ell : ℝ) (n k : ℕ) : ℝ :=
  if α = 1 / 2 then
    (2 : ℝ) ^ (n - k) * ell ^ (k - 1) * hermite (2 * n - k - 1) ell
  else
    let t := (sqrt 2 * ell) ^ (-(1 / α))
    α ^ k / (t ^ n * Gamma ((n : ℝ) - k * α) * f t) *
      ∫ x in Ioo 0 t, f x * (t - x) ^ ((n : ℝ) - k * α - 1)

def factorialCoefficient (α : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => ((n : ℝ) - α * (k + 1 : ℕ)) *
      factorialCoefficient α n (k + 1) + α * factorialCoefficient α n k

def cpWeight (α : ℝ) (n : ℕ) (z : ℝ) (k : ℕ) : ℝ :=
  (α * z) ^ k / ∑ j ∈ Finset.range (n + 1), factorialCoefficient α n j * z ^ j

def mittagLeffler (α : ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  Measure.map (fun t : ℝ => t ^ (-α)) ((volume.restrict (Ioi 0)).withDensity
    (fun t => ENNReal.ofReal (f t)))

def GammaScaleMixture (α : ℝ) (f : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  ∃ (shape : ℝ) (_ : 0 < shape) (transform : ℝ → ℝ), Measurable transform ∧
    let ν := Measure.map transform (mittagLeffler α f)
    (∀ᵐ z ∂ν, 0 < z) ∧
      μ = Measure.map (fun p : ℝ × ℝ => p.1 * p.2) ((gammaMeasure shape 1).prod ν)

def Representation (α : ℝ) (f : ℝ → ℝ) (γ : Measure ℝ) (n : ℕ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, 0 < z) ∧ GammaScaleMixture α f μ ∧
    ∀ k, 1 ≤ k → k ≤ n →
      Integrable (fun z => cpWeight α n z k) μ ∧
        (∫ ell, pkWeight α f ell n k ∂γ) = ∫ z, cpWeight α n z k ∂μ

theorem main : ∀ (α : ℝ) (f : ℝ → ℝ), 0 < α → α < 1 → StableDensity α f →
    ∀ γ : Measure ℝ, IsProbabilityMeasure γ → (∀ᵐ ell ∂γ, 0 < ell) →
    ∀ n ≥ 1, Representation α f γ n := by sorry

end
end OMA.S_arxiv_2111_02731
