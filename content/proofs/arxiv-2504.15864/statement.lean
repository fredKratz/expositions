import Mathlib

/-!
# Independence of the membrane limit from pressure

Source: https://arxiv.org/abs/2504.15864v2 (equations (0.1) and (2.1)).
Credit: @marcusbuffett

The conjecture compares the Morrey quasiconvex envelopes after minimizing
out the third column, with and without the pressure term. The membrane
hypotheses require the orientation constraint, continuity as an extended
real density, and the lower and upper growth bounds of (1.8).
-/

open scoped NNReal ENNReal ENat BigOperators
open MeasureTheory Set Filter

namespace OMA.S_arxiv_2504_15864

abbrev BulkMatrix := Matrix (Fin 3) (Fin 3) ℝ
abbrev Strain := Matrix (Fin 3) (Fin 2) ℝ
abbrev Plane := ℝ × ℝ

def square : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

noncomputable def squareVolume : Measure Plane := volume.restrict square

def direction (j : Fin 2) : Plane := if j = 0 then (1, 0) else (0, 1)

/-- A Lipschitz zero-boundary variation and a representative of its weak gradient.
Both are extended by zero outside the closed unit square. -/
structure Variation where
  displacement : Plane → Fin 3 → ℝ
  gradient : Plane → Strain
  lipschitz : ∃ K : ℝ≥0, LipschitzWith K displacement
  displacement_zero : ∀ x ∉ square, displacement x = 0
  gradient_zero : ∀ x ∉ square, gradient x = 0
  integrable_gradient : ∀ i j, Integrable (fun x => gradient x i j)
  weak_gradient : ∀ (test : Plane → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) test → HasCompactSupport test →
    ∀ i j, (∫ x, test x * gradient x i j) =
      -(∫ x, displacement x i * fderiv ℝ test x (direction j))

noncomputable def extendedIntegral (f : Plane → EReal) : EReal :=
  ((∫⁻ x, (f x).toENNReal ∂squareVolume) : EReal) -
    ((∫⁻ x, (-f x).toENNReal ∂squareVolume) : EReal)

/-- Morrey quasiconvexity, tested on the unit square, whose area is one. -/
def MorreyQuasiconvex (f : Strain → EReal) : Prop :=
  @Measurable _ _ (borel Strain) _ f ∧ ∀ (ξ : Strain) (u : Variation),
    f ξ ≤ extendedIntegral (fun x => f (ξ + u.gradient x))

noncomputable def quasiconvexEnvelope (f : Strain → EReal) (ξ : Strain) : EReal :=
  sSup ((fun g => g ξ) '' {g : Strain → EReal | MorreyQuasiconvex g ∧ g ≤ f})

def appendColumn (ξ : Strain) (a : Fin 3 → ℝ) : BulkMatrix :=
  fun i j => Fin.lastCases (a i) (ξ i) j

noncomputable def reduced (W : BulkMatrix → EReal) (ξ : Strain) : EReal :=
  ⨅ a : Fin 3 → ℝ, W (appendColumn ξ a)

noncomputable def loaded (W : BulkMatrix → EReal) (pressure : ℝ) (F : BulkMatrix) : EReal :=
  W F + ((pressure * F.det : ℝ) : EReal)

noncomputable def frobenius (F : BulkMatrix) : ℝ :=
  Real.sqrt (∑ j, ∑ i, F i j ^ 2)

/-- The membrane hypotheses (1.8) and the pressure restriction in Theorem 1.4. -/
def Admissible (W : BulkMatrix → EReal) (pressure : ℝ) : Prop :=
  Continuous W ∧ (∀ F, W F = ⊤ ↔ F.det ≤ 0) ∧
    ∃ p c₁ c₂ : ℝ, 3 ≤ p ∧ 0 < c₁ ∧ 0 < c₂ ∧ (p = 3 → -c₁ < pressure) ∧
      (∀ F, ((c₁ * frobenius F ^ p - c₂ : ℝ) : EReal) ≤ W F) ∧
      ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
        ∀ F, δ ≤ F.det → W F ≤ ((C * (1 + frobenius F ^ p) : ℝ) : EReal)

/-- Equations (0.1) and (2.1) of the paper. -/
def PressureIndependence : Prop :=
  ∀ (W : BulkMatrix → EReal) (pressure : ℝ), Admissible W pressure →
    ∃ c : ℝ, ∀ ξ, quasiconvexEnvelope (reduced (loaded W pressure)) ξ =
      quasiconvexEnvelope (reduced W) ξ + (c : EReal)

theorem main : PressureIndependence := by sorry

end OMA.S_arxiv_2504_15864
