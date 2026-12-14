import Mathlib

/-!
# Spectral optimisation of Dirac rectangles

Conjecture 2 in Briet and Krejčiřík, https://arxiv.org/html/2103.08881.
We use the squared eigenvalue via the Rayleigh–Ritz formula in Section 4.
For a rectangle, the Sobolev domain in equation (5) can be expressed using
absolutely continuous representatives on almost every coordinate line.
The endpoint values of those representatives are the traces on the four sides.
-/

namespace OMA.S_arxiv_2103_08881

open MeasureTheory Set
open scoped ENNReal

abbrev Spinor := ℂ × ℂ
abbrev SpinorField := ℝ × ℝ → Spinor

def sideInterval (length : ℝ) : Set ℝ := Ioo (-(length / 2)) (length / 2)

noncomputable def rectangleMeasure (a b : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (sideInterval a ×ˢ sideInterval b)

/-- An absolutely continuous line representative with derivative `dg`
and the prescribed relation between spinor components at each endpoint. -/
def HasLineTraces (length : ℝ) (g dg : ℝ → Spinor) (lower upper : ℂ) : Prop :=
  let left := -(length / 2)
  let right := length / 2
  IntervalIntegrable dg volume left right ∧
    ∃ atLeft : Spinor,
      atLeft.2 = lower * atLeft.1 ∧
      (∀ᵐ t ∂volume.restrict (sideInterval length),
        g t = atLeft + ∫ s in left..t, dg s) ∧
      let atRight := atLeft + ∫ s in left..right, dg s
      atRight.2 = upper * atRight.1

/-- The Sobolev domain with infinite-mass conditions, using weak partial
derivatives `dx` and `dy` along the two coordinate directions. -/
def IsDiracDomain (a b : ℝ) (u dx dy : SpinorField) : Prop :=
  let μ := rectangleMeasure a b
  MemLp u 2 μ ∧ MemLp dx 2 μ ∧ MemLp dy 2 μ ∧
    (∀ᵐ y ∂volume.restrict (sideInterval b),
      HasLineTraces a (fun x => u (x, y)) (fun x => dx (x, y)) (-Complex.I) Complex.I) ∧
    (∀ᵐ x ∂volume.restrict (sideInterval a),
      HasLineTraces b (fun y => u (x, y)) (fun y => dy (x, y)) 1 (-1))

noncomputable def dirac (m : ℝ) (u dx dy : Spinor) : Spinor :=
  ((m : ℂ) * u.1 - Complex.I * dx.2 - dy.2, -(m : ℂ) * u.2 - Complex.I * dx.1 + dy.1)

noncomputable def normSq (u : Spinor) : ℝ := Complex.normSq u.1 + Complex.normSq u.2

/-- The lowest strictly positive eigenvalue squared. -/
noncomputable def lowestEigenvalueSq (m a b : ℝ) : ℝ :=
  sInf {r | ∃ u dx dy : SpinorField,
    IsDiracDomain a b u dx dy ∧
    let μ := rectangleMeasure a b
    let normSqU := ∫ z, normSq (u z) ∂μ
    0 < normSqU ∧
      r = (∫ z, normSq (dirac m (u z) (dx z) (dy z)) ∂μ) / normSqU}

theorem main : ∀ m : ℝ, 0 ≤ m →
    (∀ a : ℝ, 0 < a → lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a a⁻¹) ∧
    (∀ a : ℝ, 0 < a → a < 2 → lowestEigenvalueSq m 1 1 ≤ lowestEigenvalueSq m a (2 - a)) := by
  sorry

end OMA.S_arxiv_2103_08881
