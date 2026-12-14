import Mathlib

namespace OMA.S_arxiv_2310_13927

open MeasureTheory
open scoped BigOperators

private def square : Set (ℝ × ℝ) :=
  Set.Icc (0, 0) (1, 1)

private def strip {n : ℕ} (a b : ℝ) (cut : Fin (n + 1) → ℝ) (i : Fin n) :
    Set (ℝ × ℝ) :=
  square ∩ {x | a * x.1 + b * x.2 ∈ Set.Icc (cut i.castSucc) (cut i.succ)}

private def parallelPartition {n : ℕ} (a b : ℝ) (cut : Fin (n + 1) → ℝ) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧ StrictMono cut ∧
    (∀ x ∈ square, a * x.1 + b * x.2 ∈ Set.Icc (cut 0) (cut (Fin.last n))) ∧
    ∀ i : Fin n, (volume (strip a b cut i)).toReal = 1 / (n : ℝ)

/-- The expected squared discrepancy for equal-area strata, computed
using the variance formula in Proposition 1, equations (3) and (4). -/
private noncomputable def expectedSquaredDiscrepancy {n : ℕ}
    (strata : Fin n → Set (ℝ × ℝ)) : ℝ :=
  (∑ i : Fin n, ∫ x in square,
    let rectangle := Set.Ico 0 x.1 ×ˢ Set.Ico 0 x.2
    let q := (n : ℝ) * (volume (strata i ∩ rectangle)).toReal
    q * (1 - q)) / (n : ℝ) ^ 2

/-- Pausinger, arXiv:2310.13927, Remark 2 and the first problem at the
end of Section 1 (https://arxiv.org/html/2310.13927).
Among equal-area partitions of the unit square by parallel lines, the
asymptotic improvement factor over independent uniform sampling is at
most two. The benchmark is `5 / (36 * n)`, so the lower bound on the
leading coefficient of the squared discrepancy is `5 / 72`. -/
theorem main :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ (n : ℕ) (a b : ℝ) (cut : Fin (n + 1) → ℝ),
        N ≤ n → parallelPartition a b cut →
          (5 : ℝ) / 72 - epsilon ≤
            (n : ℝ) * expectedSquaredDiscrepancy (strip a b cut) := by
  sorry

end OMA.S_arxiv_2310_13927
