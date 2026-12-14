import Mathlib

/-!
# Equilateral hyperbolic triangles minimise condenser capacity among triangles of equal area

Source: https://arxiv.org/abs/2010.09704
Credit: Sudharsan Rajendiran

arXiv:2010.09704 (Isoperimetric properties of condenser capacity) studies the capacity
`cap(𝔻, E)` of condensers formed by the unit disk `𝔻` and a compact set `E ⊆ 𝔻`. From numerical
experiments the authors conjecture that among all hyperbolic triangles with the same hyperbolic
area, the equilateral triangle has the least capacity.

Conventions.
* The disk is the open unit disk of `ℂ` (Poincaré model). A hyperbolic triangle is described by
  its vertices `a b c` in the Klein model (where geodesics are chords), required non-collinear; the
  closed triangle in the Poincaré disk is the image of the Euclidean convex hull under the standard
  Klein-to-Poincaré map `k ↦ k / (1 + √(1 - |k|²))`.
* Hyperbolic area is the integral of the density `4 / (1 - |z|²)²` (curvature `-1`).
* The triangle is equilateral when its three hyperbolic side lengths agree; since
  `cosh d(z,w) = 1 + 2|z-w|² / ((1-|z|²)(1-|w|²))`, this is equality of the three quantities
  `δ(z,w) = |z-w|² / ((1-|z|²)(1-|w|²))` for the Poincaré vertices.
* `cap(𝔻, E)` is the infimum of the Dirichlet energy `∫ |∇u|²` over `C¹` functions `u` with compact
  support contained in `𝔻` and `u ≥ 1` on `E` (the same infimum as over smooth functions; any
  positive normalising constant would not affect the comparison).
-/

namespace OMA.S_arxiv_2010_09704

open MeasureTheory

/-- The Klein-to-Poincaré map on the unit disk. -/
noncomputable def kleinToPoincare (k : ℂ) : ℂ :=
  k / ((1 + Real.sqrt (1 - ‖k‖ ^ 2) : ℝ) : ℂ)

/-- The closed hyperbolic triangle (in the Poincaré disk) with Klein-model vertices `a b c`. -/
def hypTriangle (a b c : ℂ) : Set ℂ :=
  kleinToPoincare '' convexHull ℝ {a, b, c}

/-- Hyperbolic area (curvature `-1`) of a subset of the Poincaré disk. -/
noncomputable def hypArea (E : Set ℂ) : ℝ :=
  ∫ z in E, 4 / (1 - ‖z‖ ^ 2) ^ 2

/-- `δ(z,w) = |z-w|² / ((1-|z|²)(1-|w|²))`, a strictly increasing function of hyperbolic distance. -/
noncomputable def delta (z w : ℂ) : ℝ :=
  ‖z - w‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))

/-- Admissible data: Klein vertices in the open unit disk, not collinear. -/
def IsTriangle (a b c : ℂ) : Prop :=
  ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ ‖c‖ < 1 ∧ ¬ Collinear ℝ ({a, b, c} : Set ℂ)

/-- The triangle with Klein vertices `a b c` is hyperbolically equilateral. -/
def IsEquilateral (a b c : ℂ) : Prop :=
  delta (kleinToPoincare a) (kleinToPoincare b) = delta (kleinToPoincare b) (kleinToPoincare c) ∧
    delta (kleinToPoincare b) (kleinToPoincare c) = delta (kleinToPoincare c) (kleinToPoincare a)

/-- The condenser capacity `cap(𝔻, E)`. -/
noncomputable def cap (E : Set ℂ) : ℝ :=
  sInf {t : ℝ | ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
    tsupport u ⊆ Metric.ball 0 1 ∧ (∀ z ∈ E, 1 ≤ u z) ∧ t = ∫ z, ‖fderiv ℝ u z‖ ^ 2}

theorem main : ∀ a b c a' b' c' : ℂ, IsTriangle a b c → IsTriangle a' b' c' →
    IsEquilateral a' b' c' → hypArea (hypTriangle a' b' c') = hypArea (hypTriangle a b c) →
    cap (hypTriangle a' b' c') ≤ cap (hypTriangle a b c) := by
  sorry

end OMA.S_arxiv_2010_09704
