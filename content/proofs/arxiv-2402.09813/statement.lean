import Mathlib

/-!
# Equivalent-system hyperbolicity and kinetic entropy

Guillon, Hélie and Helluy, "Stability analysis of the vectorial lattice-Boltzmann
method", Definition 9, Remark 10 and the conjecture in the Conclusion.
https://arxiv.org/abs/2402.09813

The two conditions are pointwise, so the dual kinetic entropy data are their
symmetric Hessians Hₖ at a state. Their sum is the positive-definite Hessian of
the macroscopic dual entropy in (3.13). Every admissible array of Hessians can
be realized by quadratic dual entropy functions and a linear equilibrium.

The equilibrium Jacobian in kinetic coordinates is the projection with
blocks Hₖ (Σ Hₖ)⁻¹, since the conservative variable is the sum of populations.
A moment-basis change conjugates all first-order matrices by the same
invertible Jacobian and transports a symmetrizer by congruence.

The coefficient of the first spatial derivative in (6.1) is computed by
differentiating (4.9) and its inverse with respect to the time step at zero.
The three streaming steps have weights 1/4, 1/2 and 1/4, and the centered
difference averages the contributions with R and R⁻¹. Relaxation preserves
the conservative state, so these factors use the same equilibrium Jacobian.
-/

namespace OMA.S_arxiv_2402_09813

open Matrix
open scoped Matrix

def PositiveSymmetric {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)

def HasMomentBasis {d m c : ℕ}
    (velocity : Fin (d + 1 + c) → Fin d → ℝ)
    (hessian : Fin (d + 1 + c) → Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∃ M : Matrix (Fin (d + 1 + c)) (Fin (d + 1 + c)) ℝ,
    IsUnit M.det ∧ (∀ k, M 0 k = 1) ∧
    (∀ i : Fin d, ∀ k, M ⟨i.val + 1, by omega⟩ k = velocity k i) ∧
    (∀ j : Fin (d + 1 + c), d < j.val → ∑ k, M j k • hessian k = 0)

abbrev KineticIndex (q m : ℕ) := Fin q × Fin m

noncomputable def equilibriumProjection {q m : ℕ}
    (hessian : Fin q → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (KineticIndex q m) (KineticIndex q m) ℝ :=
  fun a b => (hessian a.1 * (∑ k, hessian k)⁻¹) a.2 b.2

noncomputable def relaxation {ι : Type*} [DecidableEq ι]
    (projection : Matrix ι ι ℝ) (r : ℝ) : Matrix ι ι ℝ :=
  projection + r • (1 - projection)

noncomputable def splitCoefficient {ι : Type*} [Fintype ι] (D R : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  (1 / 4 : ℝ) • (D * R * R + R * R * D) + (1 / 2 : ℝ) • (R * D * R)

noncomputable def equivalentMatrix {d q m : ℕ}
    (velocity : Fin q → Fin d → ℝ) (hessian : Fin q → Matrix (Fin m) (Fin m) ℝ)
    (ω : ℝ) (i : Fin d) : Matrix (KineticIndex q m) (KineticIndex q m) ℝ :=
  let projection := equilibriumProjection hessian
  let D := diagonal fun a : KineticIndex q m => velocity a.1 i
  (1 / 2 : ℝ) • (splitCoefficient D (relaxation projection (1 - ω)) +
    splitCoefficient D (relaxation projection ((1 - ω)⁻¹)))

def Hyperbolic {ι : Type*} [Fintype ι] {d : ℕ} (A : Fin d → Matrix ι ι ℝ) : Prop :=
  ∃ P : Matrix ι ι ℝ, PositiveSymmetric P ∧ ∀ i, (P * A i).IsSymm

theorem main :
    ∀ (d m c : ℕ), 0 < d → 0 < m →
      ∀ (velocity : Fin (d + 1 + c) → Fin d → ℝ)
        (hessian : Fin (d + 1 + c) → Matrix (Fin m) (Fin m) ℝ),
        HasMomentBasis velocity hessian →
        (∀ k, (hessian k).IsSymm) → PositiveSymmetric (∑ k, hessian k) →
        ∀ ω : ℝ, 1 < ω → ω ≤ 2 →
          (Hyperbolic (equivalentMatrix velocity hessian ω) ↔
            ∀ k, PositiveSymmetric (hessian k)) := by
  sorry

end OMA.S_arxiv_2402_09813
