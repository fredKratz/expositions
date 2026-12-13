import Mathlib

/-! The converse of Proposition 2.1 in arXiv:2008.03163, for real Banach
spaces. Finite lists encode the finite sets of unit vectors and families of
weak-star slices. Slice thresholds are written as 1 minus their widths. -/
namespace OMA.S_arxiv_2008_03163
open scoped BigOperators

def DOH (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (m : ℕ) (u : Fin m → X), (∀ i, ‖u i‖ = 1) → ∀ ε > (0:ℝ),
    ∃ y : X, ‖y‖ = 1 ∧ ∀ (n : ℕ) (j : Fin n → Fin m) (z : Fin n → X)
      (a b : Fin n → ℝ), (∑ i, z i) = y → (∀ i, 0 ≤ a i ∧ 0 ≤ b i) →
        (1-ε)*((∑ i, (a i+b i))+2) ≤
          ∑ i, (‖a i • u (j i)+z i‖ + ‖b i • u (j i)-z i‖)

def Slice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : X) (δ : ℝ) (f : X →L[ℝ] ℝ) : Prop := ‖f‖ ≤ 1 ∧ 1-δ < f u

def WeakStarSSD2P (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (n : ℕ) (u : Fin n → X) (δ : Fin n → ℝ), (∀ i, ‖u i‖ = 1 ∧ 0 < δ i) →
    ∀ ε > (0:ℝ), ∃ (f : Fin n → X →L[ℝ] ℝ) (g : X →L[ℝ] ℝ),
      ‖g‖ ≤ 1 ∧ 1-ε < ‖g‖ ∧
      ∀ i, Slice (u i) (δ i) (f i) ∧ Slice (u i) (δ i) (f i+g) ∧
        Slice (u i) (δ i) (f i-g)

theorem main : ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    DOH X → WeakStarSSD2P X := by sorry
end OMA.S_arxiv_2008_03163
