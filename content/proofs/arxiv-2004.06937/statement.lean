import Mathlib

/-!
# On essential-selfadjointness of differential operators on closed manifolds

Source: https://arxiv.org/abs/2004.06937v2
Credit: @marcusbuffett

Conjecture 1.1 asserts equivalence of classical and quantum completeness
for every formally self-adjoint second-order differential operator on a
closed manifold. This instance tests the equivalence on the flat three-torus
with period 2π in each variable and the operator
`P = Dₓ (2 - cos x - cos y) Dₓ + Dₓ D_z`, where `Dⱼ = -i ∂ⱼ`.
Both summands are formally symmetric by periodic integration by parts.
The full symbol has no subprincipal term.

Classical completeness is expressed by extension of Hamilton trajectories
lifted to the universal cover. Quantum completeness uses the deficiency
criterion in Theorem 2.1. Partial Fourier transform in `x` and `z` identifies
square-integrable functions with the square-integrable coefficient families
below. Fourier modes are indexed by `n` in `x` and `m` in `z`. Testing the
adjoint equation against an individual mode times a smooth function of `y`
gives the tridiagonal equation below, since multiplication by `cos x` shifts
`n` by ±1 with coefficient 1/2. The period endpoints in `y` have measure zero.
-/

open Set MeasureTheory Complex

namespace OMA.S_arxiv_2004_06937

/-- Lifted positions and momenta on the flat three-torus of period `2π`. -/
structure Path where
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ
  ξ : ℝ → ℝ
  η : ℝ → ℝ
  ζ : ℝ → ℝ

noncomputable def coefficient (x y : ℝ) : ℝ := 2 - Real.cos x - Real.cos y

/-- Hamilton's equations for the full symbol `coefficient x y * ξ² + ξ * ζ`. -/
def Integrates (p : Path) (s : Set ℝ) : Prop := ∀ t ∈ s,
  HasDerivAt p.x (2 * coefficient (p.x t) (p.y t) * p.ξ t + p.ζ t) t ∧
  HasDerivAt p.y 0 t ∧
  HasDerivAt p.z (p.ξ t) t ∧
  HasDerivAt p.ξ (-Real.sin (p.x t) * p.ξ t ^ 2) t ∧
  HasDerivAt p.η (-Real.sin (p.y t) * p.ξ t ^ 2) t ∧
  HasDerivAt p.ζ 0 t

def ClassicalComplete : Prop :=
  ∀ (a b : ℝ) (p : Path), a < b → Integrates p (Ioo a b) →
  ∃ q : Path, Integrates q univ ∧ EqOn p.x q.x (Ioo a b) ∧ EqOn p.y q.y (Ioo a b) ∧
    EqOn p.z q.z (Ioo a b) ∧ EqOn p.ξ q.ξ (Ioo a b) ∧ EqOn p.η q.η (Ioo a b) ∧
    EqOn p.ζ q.ζ (Ioo a b)

noncomputable def transverseMeasure : Measure ℝ :=
  volume.restrict (Ioo 0 (2 * Real.pi))

/-- The `n`th equation of the deficiency equation, after Fourier transform in `x` and `z`. -/
def FourierEquation (ε y : ℝ) (u : ℤ → ℂ) (m n : ℤ) : Prop :=
  (((2 - Real.cos y : ℝ) : ℂ) * (n : ℂ)^2 + (n : ℂ) * (m : ℂ) - (ε : ℂ) * I) * u n =
    (n : ℂ) * ((n : ℂ) - 1) / 2 * u (n - 1) +
    (n : ℂ) * ((n : ℂ) + 1) / 2 * u (n + 1)

/-- The Hilbert space in partial Fourier coordinates, ignoring the endpoints of the period. -/
def SquareIntegrable (u : ℝ → ℤ → ℤ → ℂ) : Prop :=
  (∀ m n, AEStronglyMeasurable (fun y => u y m n) transverseMeasure) ∧
  (∀ᵐ y ∂transverseMeasure, Summable (fun k : ℤ × ℤ => ‖u y k.1 k.2‖ ^ 2)) ∧
  Integrable (fun y => ∑' k : ℤ × ℤ, ‖u y k.1 k.2‖ ^ 2) transverseMeasure

/-- The two eigenspaces of the adjoint at `±i` are trivial. -/
def QuantumComplete : Prop :=
  ∀ (ε : ℝ) (u : ℝ → ℤ → ℤ → ℂ), (ε = 1 ∨ ε = -1) → SquareIntegrable u →
    (∀ᵐ y ∂transverseMeasure, ∀ m n, FourierEquation ε y (u y m) m n) →
    ∀ᵐ y ∂transverseMeasure, u y = 0

theorem main : QuantumComplete ↔ ClassicalComplete := by
  sorry

end OMA.S_arxiv_2004_06937
