import Mathlib

/-!
# Alzer inequality for Hilbert space operators

Source: https://arxiv.org/abs/1806.10806, Section 3, Open Problem.
Credit: @marcusbuffett

The geometric mean uses the ordered recursion of Definition 3.2. On inputs
without bounded inverses, its quadratic form is the decreasing limit obtained
by adding a positive scalar multiple of the identity to all inputs.
-/

open scoped NNReal Ring InnerProductSpace

namespace OMA.S_arxiv_1806_10806

noncomputable section

/-- The weight of the first argument when two heads and `n` further entries remain. -/
def headWeight (n : ℕ) : ℝ≥0 := 1 / (n + 2 : ℝ≥0)

/-- Equation (3.7), on positive invertible operators. -/
def step {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (p : ℝ≥0) (a b : A) : A :=
  CFC.conjSqrt b ((CFC.conjSqrt (Ring.inverse b) a) ^ p)

/-- Equation (3.12) for the nonempty list `a :: as`. -/
def geometric {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    A → List A → A
  | a, [] => a
  | a, b :: bs => step (headWeight bs.length) a (geometric b bs)

/-- Equation (3.4) for the nonempty list `a :: as`. -/
def arithmetic {A : Type*} [AddCommGroup A] [Module ℝ A] : A → List A → A
  | a, [] => a
  | a, b :: bs => (headWeight bs.length : ℝ) • a +
      (1 - (headWeight bs.length : ℝ)) • arithmetic b bs

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The real quadratic form of a bounded operator. -/
def form (a : H →L[ℂ] H) (x : H) : ℝ := (⟪a x, x⟫_ℂ).re

/-- The paper uses strictly positive quadratic forms, which need not have bounded inverses. -/
def positiveForm (a : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint a ∧ ∀ x : H, x ≠ 0 → 0 < form a x

/-- Quadratic form of the geometric mean under positive diagonal regularization. -/
def geometricForm (a : H →L[ℂ] H) (as : List (H →L[ℂ] H)) (x : H) : ℝ :=
  sInf (Set.range fun ε : {ε : ℝ // 0 < ε} =>
    form (geometric (a + (ε : ℝ) • 1) (as.map fun b => b + (ε : ℝ) • 1)) x)

theorem main :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ∀ (a b : H →L[ℂ] H) (as : List (H →L[ℂ] H)),
        (∀ c ∈ a :: b :: as, positiveForm c ∧ c ≤ (1 / 2 : ℝ) • (1 : H →L[ℂ] H)) →
        ∀ x : H,
          form (arithmetic (1 - a) ((b :: as).map fun c => 1 - c)) x -
              geometricForm (1 - a) ((b :: as).map fun c => 1 - c) x ≤
            form (arithmetic a (b :: as)) x - geometricForm a (b :: as) x := by
  sorry

end

end OMA.S_arxiv_1806_10806
