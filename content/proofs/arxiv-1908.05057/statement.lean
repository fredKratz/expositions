import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Analytic linear Lie rack structures on Leibniz algebras

Conjecture 1 and Definition 1.1 of Hamid Abchir, Fatima-Ezzahrae Abid, and Mohamed Boucetta.
Source: https://arxiv.org/abs/1908.05057
-/

namespace OMA.S_arxiv_1908_05057

open NormedSpace

universe u

/-- The expansion is in the left argument, with values in the space of linear left
translations. The multilinear coefficients can be symmetrized without changing their
values on the diagonal. -/
def IsAnalyticRack {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V → V →L[ℝ] V) : Prop :=
  L 0 = 1 ∧
  (∀ x, Function.Bijective (L x)) ∧
  (∀ x y z, L x (L y z) = L (L x y) (L x z)) ∧
  ContDiff ℝ ⊤ L ∧
  ∃ p : FormalMultilinearSeries ℝ V (V →L[ℝ] V),
    ∀ x, HasSum (fun n => p n (fun _ => x)) (L x)

/-- A nonabelian real Lie bracket with no proper nonzero Lie ideals. -/
def IsSimpleBracket {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] V) : Prop :=
  (∀ x, B x x = 0) ∧
  (∀ x y z, B x (B y z) = B (B x y) z + B y (B x z)) ∧
  (∃ x y, B x y ≠ 0) ∧
  ∀ I : Submodule ℝ V, (∀ x y, y ∈ I → B x y ∈ I) → I = ⊥ ∨ I = ⊤

/-- The tangent Leibniz product is obtained by differentiating the left translations
along the line through the origin in the direction of the first argument. -/
def HasTangentBracket {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V → V →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) : Prop :=
  ∀ x y : V, HasDerivAt (fun t : ℝ => L (t • x) y) (B x y) 0

/-- Invariance of a symmetric form under the infinitesimal adjoint action. -/
def InvariantSymmetric {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] V)
    {p : ℕ} (P : MultilinearMap ℝ (fun _ : Fin p => V) ℝ) : Prop :=
  (∀ (s : Equiv.Perm (Fin p)) (v : Fin p → V), P (v ∘ s) = P v) ∧
  (∀ (y : V) (v : Fin p → V), ∑ i, P (Function.update v i (B y (v i))) = 0)

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (B : V →L[ℝ] V →L[ℝ] V), IsSimpleBracket B →
      ∀ L : V → V →L[ℝ] V, IsAnalyticRack L → HasTangentBracket L B →
        ∃ (p : ℕ) (P : MultilinearMap ℝ (fun _ : Fin p => V) ℝ) (F : ℝ → ℝ),
          InvariantSymmetric B P ∧ AnalyticOnNhd ℝ F Set.univ ∧ F 0 = 1 ∧
          ∀ x : V, L x = exp (F (P (fun _ => x)) • B x) := by
  sorry

end OMA.S_arxiv_1908_05057
