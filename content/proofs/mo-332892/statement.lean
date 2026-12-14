import Mathlib

/-!
# Does there exist a Runge Fatou-Bieberbach domain in each Fatou-Bieberbach domain?

Source: https://mathoverflow.net/questions/332892
Credit: @meat-daemon-404

A Fatou-Bieberbach domain `Ω ⊆ ℂ^n` is a proper domain (nonempty, open, connected,
strict subset of `ℂ^n`) that is biholomorphic to `ℂ^n`. A domain `Ω` is Runge if for
every holomorphic function `f : Ω → ℂ` and every compact `K ⊆ Ω`, there exists a
sequence of polynomials in `ℂ[z₁, ..., zₙ]` converging uniformly to `f` on `K`.

Question: Given a Fatou-Bieberbach domain `Ω ⊆ ℂ^n`, does there exist a Runge
Fatou-Bieberbach domain `Ω' ⊆ Ω`?
-/

namespace OMA.S_mo_332892

/-- A subset `Ω ⊆ ℂ^n` is a Fatou-Bieberbach domain if it is a proper open connected
subset of `ℂ^n` that is biholomorphic to `ℂ^n`. -/
def IsFatouBieberbach {n : ℕ} (Ω : Set (Fin n → ℂ)) : Prop :=
  IsOpen Ω ∧ IsPreconnected Ω ∧ Ω.Nonempty ∧ Ω ≠ Set.univ ∧
  ∃ (φ : (Fin n → ℂ) → (Fin n → ℂ)) (ψ : (Fin n → ℂ) → (Fin n → ℂ)),
    Differentiable ℂ φ ∧
    DifferentiableOn ℂ ψ Ω ∧
    (∀ z, φ z ∈ Ω) ∧
    (∀ z, ψ (φ z) = z) ∧
    (∀ w ∈ Ω, φ (ψ w) = w)

/-- A domain `Ω ⊆ ℂ^n` is Runge if every holomorphic function on `Ω` can be approximated
uniformly on every compact subset `K ⊆ Ω` by polynomials in `ℂ[z₁, ..., zₙ]`. -/
def IsRunge {n : ℕ} (Ω : Set (Fin n → ℂ)) : Prop :=
  ∀ (f : (Fin n → ℂ) → ℂ), DifferentiableOn ℂ f Ω →
  ∀ (K : Set (Fin n → ℂ)), IsCompact K → K ⊆ Ω →
  ∃ (p : ℕ → MvPolynomial (Fin n) ℂ),
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ z ∈ K,
      ‖(MvPolynomial.eval z (p m)) - f z‖ < ε

theorem main :
    ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)),
      IsFatouBieberbach Ω →
      ∃ Ω' : Set (Fin n → ℂ), Ω' ⊆ Ω ∧ IsFatouBieberbach Ω' ∧ IsRunge Ω' := by
  sorry

end OMA.S_mo_332892
