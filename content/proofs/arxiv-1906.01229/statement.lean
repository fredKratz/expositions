import Mathlib

/-!
Pavel Exner, Conjecture 5.1, repulsive point interactions on a circle of
length 2π. The ordered positive gaps determine the configuration up to choice
of starting point and rotation. We use the positive-eigenfunction
characterization of the principal eigenvalue: at wave number k the energy is
k² and the wave on gap i has the form Aᵢ cos(θᵢ - kx). The angle inequalities
say it has no zeros, continuity matches endpoint values, and the last equation
is the derivative jump divided by k times the common positive endpoint value.

Source: https://arxiv.org/abs/1906.01229
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_1906_01229
open Real

def groundWave {n : ℕ} (α : ℝ) (gap : Fin n → ℝ) (k : ℝ) : Prop :=
  0 < k ∧ ∃ A θ : Fin n → ℝ, ∀ i, 0 < A i ∧
    -(π/2) < θ i - k * gap i ∧ θ i < π/2 ∧
    A i * cos (θ i - k * gap i) = A (finRotate n i) * cos (θ (finRotate n i)) ∧
    tan (θ (finRotate n i)) = tan (θ i - k * gap i) + α / k

theorem main : ∀ (n : ℕ), 0 < n → ∀ α : ℝ, 0 < α →
    ∃ k₀ : ℝ, groundWave α (fun _ : Fin n => 2 * π / n) k₀ ∧
      ∀ gap : Fin n → ℝ, (∀ i, 0 < gap i) → ∑ i, gap i = 2 * π →
        (∃ i, gap i ≠ 2 * π / n) → ∀ k : ℝ, groundWave α gap k → k^2 < k₀^2 := by sorry

end OMA.S_arxiv_1906_01229
