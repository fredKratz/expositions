import Mathlib

/-! Conjecture 1 in arXiv:2608.14001. For fixed distinct positive delays,
generic means Lebesgue almost every choice of the node angles, as in the
paper's two-node calculation. Formula (14) uses the given angle of each
unit-circle node to evaluate its real powers. -/
namespace OMA.S_arxiv_2608_14001
open MeasureTheory

noncomputable def delayMatrix {l m : ℕ} (τ : Fin l → ℝ) (θ : Fin m → ℝ) :
    Matrix (Fin l) (Fin m) ℂ :=
  fun i j => Complex.exp (((τ i * θ j : ℝ) : ℂ) * Complex.I)

theorem main : ∀ (l m : ℕ), 0 < l → 0 < m → ∀ τ : Fin l → ℝ,
    (∀ i, 0 < τ i) → Function.Injective τ →
    ∀ᵐ θ ∂volume.restrict (Set.univ.pi (fun _ : Fin m => Set.Ioc (-Real.pi) Real.pi)),
      Function.Injective θ → (delayMatrix τ θ).rank = min m l := by sorry

end OMA.S_arxiv_2608_14001
