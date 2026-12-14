import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A Riemann–Hilbert problem on a hyperbolic pentagon

Left to Solve: https://lefttosolve.com/p/mo-322751
Misha, MathOverflow: https://mathoverflow.net/questions/322751/riemann-hilbert-type-problem

The vertices are given in Klein coordinates, where geodesic sides are
straight. The holomorphic functions are expressed in Poincaré coordinates.
-/

open scoped BigOperators

namespace OMA.S_mo_322751

def disk : Set ℂ := {z | ‖z‖ < 1}

/-- Klein-to-Poincaré transformation on the open unit disk. -/
noncomputable def poincare (z : ℂ) : ℂ :=
  z / ((1 + Real.sqrt (1 - Complex.normSq z) : ℝ) : ℂ)

private def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

private def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- The Klein metric up to the positive factor (1 − ‖x‖²)^(-2);
that factor cancels when computing an angle. -/
private def kleinMetric (x u v : ℂ) : ℝ :=
  (1 - Complex.normSq x) * dot u v + dot x u * dot x v

/-- Strictly convex counterclockwise pentagon of interior angles π/3. -/
structure Pentagon where
  vertex : Fin 5 → ℂ
  vertex_mem : ∀ i, vertex i ∈ disk
  left_of_side : ∀ i j, j ≠ i → j ≠ i + 1 →
    0 < cross (vertex (i + 1) - vertex i) (vertex j - vertex i)
  angle : ∀ i,
    let x := vertex i
    let u := vertex (i - 1) - x
    let v := vertex (i + 1) - x
    2 * kleinMetric x u v =
      Real.sqrt (kleinMetric x u u) * Real.sqrt (kleinMetric x v v)

/-- Side j as a hyperbolic geodesic segment in Poincaré coordinates. -/
def Pentagon.side (P : Pentagon) (j : Fin 5) : Set ℂ :=
  {z | ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
    z = poincare (((1 - t : ℝ) : ℂ) * P.vertex j + (t : ℂ) * P.vertex (j + 1))}

noncomputable def tau : ℂ :=
  Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)

/-- A tuple of functions on the disk, represented by ambient functions.
No conditions outside the disk are imposed. -/
abbrev Tuple := Fin 5 → ℂ → ℂ

/-- The equation has right hand side c. c=1 is the original problem;
c=0 is its real-linear homogeneous system. -/
def IsSolution (P : Pentagon) (c : ℂ) (f : Tuple) : Prop :=
  (∀ j, DifferentiableOn ℂ (f j) disk) ∧
  (∀ z ∈ disk, (∑ j, f j z) = c) ∧
  ∀ j z, z ∈ P.side j →
    (f j z).im = 0 ∧
    (tau * f (j + 1) z).im = 0 ∧
    ((star tau) * f (j - 1) z).im = 0 ∧
    (f (j + 1) z + f (j - 2) z).im = 0 ∧
    (f (j - 1) z + f (j + 2) z).im = 0

/-- The affine solution set is empty or its translation space admits a
finite real spanning family on the disk. -/
def FiniteDimensionalSolutions (P : Pentagon) : Prop :=
  (∃ f : Tuple, IsSolution P 1 f) →
    ∃ (n : ℕ) (b : Fin n → Tuple), (∀ i, IsSolution P 0 (b i)) ∧
      ∀ f : Tuple, IsSolution P 0 f →
        ∃ a : Fin n → ℝ, ∀ j z, z ∈ disk →
          f j z = ∑ i, (a i : ℂ) * b i j z

/-- At most one solution, with equality taken on the open disk. -/
def AtMostOneSolution (P : Pentagon) : Prop :=
  ∀ f g : Tuple, IsSolution P 1 f → IsSolution P 1 g →
    ∀ j z, z ∈ disk → f j z = g j z

/-- Both questions from the source as one statement; no proof is claimed. -/
theorem main :
∀ P : Pentagon, FiniteDimensionalSolutions P ∧ AtMostOneSolution P := by
  sorry

end OMA.S_mo_322751
