import Mathlib

namespace OMA.S_arxiv_2606_22614

private def adjacent {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
  (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val))

private noncomputable def extremumCount {m n : ℕ} (color : Fin m × Fin n → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun u =>
    ∀ v w, adjacent u v → adjacent u w → color v = color w).card

/-- Proposition 2.3 gives the pinned-colouring model for heights on rectangles
with both dimensions at least two. A height is extremal exactly when its
neighbours all have the same colour, since their increments are in {-1, 1}. -/
private noncomputable def degreeCount (d m n : ℕ) : ℕ :=
  Nat.card {color : Fin m × Fin n → ZMod 3 //
    (∀ u, u.1.val = 0 → u.2.val = 0 → color u = 0) ∧
    (∀ u v, adjacent u v → color u ≠ color v) ∧ extremumCount color = d}

/-- The outer variable of the iterated polynomial records the row count.
Agreement on the entire high region characterizes the paper's polynomial. -/
private def IsHighPolynomial (d : ℕ) (p : Polynomial (Polynomial ℚ)) : Prop :=
  ∀ m n : ℕ, d - 1 ≤ m → d - 1 ≤ n →
    (p.eval (Polynomial.C (m : ℚ))).eval (n : ℚ) = (degreeCount d m n : ℚ)

/-- Gupta's sharp correction-degree conjecture (Conjecture 5.18 in v3).
The correction is the actual count minus the high-region polynomial
evaluated on the short side, on all widths at least d - 1. -/
theorem main :
    ∀ d : ℕ, 4 ≤ d →
      ∃ p : Polynomial (Polynomial ℚ), IsHighPolynomial d p ∧
        ∀ s : ℕ, 2 ≤ s → s ≤ d - 2 →
          ∃ correction : Polynomial ℚ, correction.natDegree ≤ d - s - 1 ∧
            ∀ n : ℕ, d - 1 ≤ n →
              correction.eval (n : ℚ) =
                (degreeCount d s n : ℚ) - (p.eval (Polynomial.C (s : ℚ))).eval (n : ℚ) := by
  sorry

end OMA.S_arxiv_2606_22614
