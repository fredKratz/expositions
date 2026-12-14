import Mathlib

/-!
# Characteristic measures for subshifts

Source: https://arxiv.org/abs/2101.12669
Credit: Sudharsan Rajendiran

The abstract of arXiv 2101.12669 says that it remains open whether every subshift
over a finite alphabet has a characteristic measure, that is, a Borel probability measure invariant
under every element of its automorphism group (a question of Frisch and Tamuz). Known cases: mixing
subshifts of finite type, zero entropy subshifts, and the language stable subshifts of the paper.
The source poses this as an open question; this file states the positive answer, which is the
direction all the cited partial results support.

Conventions: the alphabet is Fin k; a subshift is a nonempty closed subset X of ℤ → Fin k
(product topology) with σ(X) = X, where σ is the left shift (σ x) n = x (n + 1). An automorphism
is a self-homeomorphism of X commuting with σ. Measures on X use the Borel sigma-algebra
(the subspace sigma-algebra of the product sigma-algebra, which is Borel here).
-/

namespace OMA.S_arxiv_2101_12669

/-- The left shift on ℤ → Fin k. -/
def shift {k : ℕ} (x : ℤ → Fin k) : ℤ → Fin k := fun n => x (n + 1)

/-- X is a subshift: nonempty, closed, and mapped onto itself by the shift. -/
def IsSubshift {k : ℕ} (X : Set (ℤ → Fin k)) : Prop :=
  X.Nonempty ∧ IsClosed X ∧ shift '' X = X

/-- An automorphism of the subshift X: a homeomorphism of X commuting with the shift. -/
def IsAut {k : ℕ} (X : Set (ℤ → Fin k)) (φ : X ≃ₜ X) : Prop :=
  ∀ x y : X, (y : ℤ → Fin k) = shift x → ((φ y : X) : ℤ → Fin k) = shift (φ x)

theorem main :
    ∀ (k : ℕ) (X : Set (ℤ → Fin k)), IsSubshift X →
      ∃ μ : MeasureTheory.Measure X, MeasureTheory.IsProbabilityMeasure μ ∧
        ∀ φ : X ≃ₜ X, IsAut X φ → μ.map φ = μ := by
  sorry

end OMA.S_arxiv_2101_12669
