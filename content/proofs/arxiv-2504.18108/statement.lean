import Mathlib

/-!
# A unique normalized pseudo-length in each rank-two outer-space orbit

Source: Conjecture 4.8 of Orzechowski, https://arxiv.org/abs/2504.18108v3.

We use the real-valued specialization of the paper's pseudo-length axioms. Axiom
(A0) is automatic over the reals. The two alternatives for the normalized
representative encode equation (32), and uniqueness is of the function in the
orbit under precomposition by group automorphisms.
-/

namespace OMA.S_arxiv_2504_18108

abbrev F₂ := FreeGroup (Fin 2)

/-- The real-valued axioms (A1) through (A3), with a nonnegative range. -/
def IsPseudoLength (l : F₂ → ℝ) : Prop :=
  (∀ g, 0 ≤ l g) ∧
  (∀ g h, l (g * h * g⁻¹) = l h) ∧
  (∀ g h, l (g * h) = l (g * h⁻¹) ∨ max (l (g * h)) (l (g * h⁻¹)) ≤ l g + l h) ∧
  (∀ g h, 0 < l g → 0 < l h →
    (l (g * h) = l (g * h⁻¹) ∧ l g + l h < l (g * h)) ∨
      max (l (g * h)) (l (g * h⁻¹)) = l g + l h)

def IsPurelyHyperbolic (l : F₂ → ℝ) : Prop :=
  IsPseudoLength l ∧ ∀ g, g ≠ 1 → 0 < l g

/-- The generator-length conditions for membership in `Y₁ ∪ Y₂`. -/
def IsNormalized (l : F₂ → ℝ) : Prop :=
  let a : F₂ := FreeGroup.of (0 : Fin 2)
  let b : F₂ := FreeGroup.of (1 : Fin 2)
  let α := l a
  let β := l b
  let γ := l (a * b)
  let δ := l (a * b⁻¹)
  0 < β ∧ β ≤ α ∧
    ((γ = α + β ∧ δ < γ ∧ α ≤ δ) ∨ (γ = δ ∧ α + β ≤ γ))

theorem main : ∀ l : F₂ → ℝ, IsPurelyHyperbolic l →
    ∃! l' : F₂ → ℝ, IsPurelyHyperbolic l' ∧ IsNormalized l' ∧
      ∃ σ : F₂ ≃* F₂, l' = l ∘ σ := by
  sorry

end OMA.S_arxiv_2504_18108
