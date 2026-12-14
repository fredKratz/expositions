import Mathlib

/-!
# Nondifferentiability of the dimension of a Sturmian spectrum

Source: https://arxiv.org/abs/2511.07557
Credit: @romechenko

Conjecture 3.3 of Kleptsyn and Luna asks for a bounded-type frequency
whose spectrum's Hausdorff dimension fails to be differentiable at
some positive coupling. Bounded type is expressed by the equivalent
bad-approximation condition.

For irrational frequency the spectrum is independent of phase, so we
use phase zero. The Weyl criterion expresses the spectrum of this
bounded self-adjoint operator using arbitrarily accurate approximate
unit eigenvectors. The vectors may be taken real and finitely supported
by real symmetry and density in ℓ².
-/

namespace OMA.S_arxiv_2511_07557

def BoundedType (α : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
    c ≤ (q : ℝ) * |(q : ℝ) * α - (p : ℝ)|

noncomputable def potential (α coupling : ℝ) (n : ℤ) : ℝ :=
  if Int.fract ((n : ℝ) * α) ∈ Set.Ico (1 - α) 1 then coupling else 0

def sturmianSpectrum (α coupling : ℝ) : Set ℝ :=
  {energy | ∀ ε : ℝ, 0 < ε →
    ∃ u : ℤ →₀ ℝ, (∑' n : ℤ, (u n) ^ 2) = 1 ∧
      (∑' n : ℤ,
        (u (n + 1) + u (n - 1) + (potential α coupling n - energy) * u n) ^ 2) < ε ^ 2}

theorem main :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, BoundedType α ∧
      ∃ coupling : ℝ, 0 < coupling ∧
        ¬ DifferentiableAt ℝ (fun t : ℝ => (dimH (sturmianSpectrum α t)).toReal) coupling := by
  sorry

end OMA.S_arxiv_2511_07557
