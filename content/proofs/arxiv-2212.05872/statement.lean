import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The minimal amplitude question for continuous layered coefficients

Assia Benabdallah, Matania Ben-Artzi and Yves Dermenjian,
*Concentration and non-concentration of eigenfunctions of second-order elliptic
operators in layered media*, Remark 1.3 and Definitions 2.5–2.6.
https://arxiv.org/html/2212.05872

For a fixed positive nonconstant continuous coefficient, the question is
whether the normalized separated modes have a uniform positive lower bound
for their squared amplitude. The transverse eigenvalue is the square of the
paper's parameter μ. The non-guided sector uses the weak inequality in
Definition 2.5, and the normalization uses the measure c⁻¹ dy.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2212_05872

open MeasureTheory Set
open scoped ContDiff Interval Laplacian

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A bounded smooth domain, described by a regular defining function. -/
def IsSmoothDomain {d : ℕ} (Ω : Set (Space d)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∃ ρ : Space d → ℝ, ContDiff ℝ ∞ ρ ∧ Ω = {x | ρ x < 0} ∧
      ∀ x ∈ frontier Ω, fderiv ℝ ρ x ≠ 0

/-- The transverse Dirichlet spectrum of the ordinary Laplacian. -/
def IsTransverseEigenvalue {d : ℕ} (Ω : Set (Space d)) (m : ℝ) : Prop :=
  0 < m ∧ ∃ φ : Space d → ℝ,
    ContDiffOn ℝ ∞ φ Ω ∧ ContinuousOn φ (closure Ω) ∧
    (∀ x ∈ frontier Ω, φ x = 0) ∧ (∫ x in Ω, φ x ^ 2) = 1 ∧
    ∀ x ∈ Ω, -(Δ φ) x = m * φ x

/-- The normalized Dirichlet eigenfunction of the reduced operator
`c(y) (m - d²/dy²)`, with `m = μ²`. -/
def IsNormalizedMode (H : ℝ) (c : ℝ → ℝ) (m eigenvalue : ℝ) (u : ℝ → ℝ) : Prop :=
  let slab := Icc (0 : ℝ) H
  ContDiffOn ℝ 2 u slab ∧ u 0 = 0 ∧ u H = 0 ∧
    (∫ y in (0 : ℝ)..H, u y ^ 2 / c y) = 1 ∧
    ∀ y ∈ Ioo (0 : ℝ) H,
      c y * (m * u y - derivWithin (fun z => derivWithin u slab z) slab y) = eigenvalue * u y

/-- A positive lower bound for (2.13), including the endpoints of the slab. -/
def MinimalAmplitude {d : ℕ} (Ω : Set (Space d)) (H : ℝ) (c : ℝ → ℝ)
    (ε : ℝ) : Prop :=
  let slab := Icc (0 : ℝ) H
  let cM := sSup (c '' slab)
  ∃ lower : ℝ, 0 < lower ∧
    ∀ (m eigenvalue : ℝ) (u : ℝ → ℝ), IsTransverseEigenvalue Ω m →
      (cM + ε) * m ≤ eigenvalue → IsNormalizedMode H c m eigenvalue u →
      ∀ y ∈ slab, lower ≤ u y ^ 2 + (derivWithin u slab y) ^ 2

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ Ω : Set (Space d), IsSmoothDomain Ω →
    ∀ (H : ℝ), 0 < H → ∀ c : ℝ → ℝ, ContinuousOn c (Icc 0 H) →
      (∀ y ∈ Icc (0 : ℝ) H, 0 < c y) →
      (∃ y ∈ Icc (0 : ℝ) H, ∃ z ∈ Icc (0 : ℝ) H, c y < c z) →
      ∀ ε : ℝ, 0 < ε → MinimalAmplitude Ω H c ε := by
  sorry

end

end OMA.S_arxiv_2212_05872
