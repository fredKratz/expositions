import Mathlib

/-! The open oscillation question for equation (1) of Hmidhi and Fekih-Salem.
A nonconstant periodic orbit in the nonnegative state space is necessary for
a limit cycle, including one produced by a Hopf bifurcation. The four pairs
are ordered by reactor and then by species. -/
namespace OMA.S_arxiv_2604_18903
open Filter Set
open scoped Topology

def Growth (m₁ m₂ : ℝ → ℝ) : Prop :=
  (∀ m ∈ ({m₁,m₂} : Set (ℝ → ℝ)), m 0 = 0 ∧ ContDiffOn ℝ 1 m (Ici 0) ∧
    ∀ s > 0, 0 < m s) ∧
  (∃ M > 0, Tendsto m₁ atTop (𝓝 M)) ∧ (∀ s > 0, 0 < deriv m₁ s) ∧
  Tendsto m₂ atTop (𝓝 0) ∧ ∃ p > 0, (∀ s ∈ Ioo 0 p, 0 < deriv m₂ s) ∧
    ∀ s > p, deriv m₂ s < 0

def Block (D α k : ℝ) (m A B s x : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt s (A t - D*s t - k*m (s t)*x t) t ∧
    HasDerivAt x (B t + (m (s t)-α*D)*x t) t

theorem main : ∃ (D r α k₁ k₂ k₃ S₁ S₂ T : ℝ) (m₁ m₂ : ℝ → ℝ)
    (s x : Fin 4 → ℝ → ℝ),
    0 < D ∧ r ∈ Ioo 0 1 ∧ α ∈ Ioo 0 1 ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧
    0 ≤ S₁ ∧ 0 ≤ S₂ ∧ 0 < T ∧ Growth m₁ m₂ ∧
    (∀ i, Function.Periodic (s i) T ∧ Function.Periodic (x i) T ∧
      ∀ t, 0 ≤ s i t ∧ 0 ≤ x i t) ∧
    (let D₁ := D/r; let D₂ := D/(1-r)
     Block D₁ α k₁ m₁ (fun _ => D₁*S₁) (fun _ => 0) (s 0) (x 0) ∧
     Block D₁ α k₃ m₂ (fun t => D₁*S₂+k₂*m₁ (s 0 t)*x 0 t) (fun _ => 0) (s 1) (x 1) ∧
     Block D₂ α k₁ m₁ (fun t => D₂*s 0 t) (fun t => α*D₂*x 0 t) (s 2) (x 2) ∧
     Block D₂ α k₃ m₂ (fun t => D₂*s 1 t+k₂*m₁ (s 2 t)*x 2 t)
       (fun t => α*D₂*x 1 t) (s 3) (x 3)) ∧
    ∃ i t, s i t ≠ s i 0 ∨ x i t ≠ x i 0 := by sorry
end OMA.S_arxiv_2604_18903
