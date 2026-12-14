import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-!
# Left-symmetric superalgebras on special linear Lie superalgebras

Source: https://arxiv.org/abs/2208.06502
Credit: @joewolly

This states the equivalence in the abstract, combining Conjecture 1.5 with
the existence direction of Theorem 1.4. The ground field is ℂ and the paper
uses the convention m > n ≥ 1 for the simple special linear superalgebras.
-/

namespace OMA.S_arxiv_2208_06502

open scoped BigOperators

abbrev BlockIndex (m n : ℕ) := Fin m ⊕ Fin n

abbrev BlockMatrix (m n : ℕ) := Matrix (BlockIndex m n) (BlockIndex m n) ℂ

/-- Trace of the even diagonal block minus trace of the odd diagonal block. -/
def supertrace (m n : ℕ) : BlockMatrix m n →ₗ[ℂ] ℂ where
  toFun X := (∑ i : Fin m, X (.inl i) (.inl i)) - ∑ j : Fin n, X (.inr j) (.inr j)
  map_add' X Y := by
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
    abel
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub, RingHom.id_apply]

/-- The vector space underlying sl(m|n). -/
abbrev SpecialLinear (m n : ℕ) := (supertrace m n).ker

def indexParity {m n : ℕ} : BlockIndex m n → ZMod 2
  | .inl _ => 0
  | .inr _ => 1

/-- The even matrices are block diagonal and the odd matrices are block off-diagonal. -/
def Homogeneous {m n : ℕ} (degree : ZMod 2) (X : BlockMatrix m n) : Prop :=
  ∀ i j, indexParity i + indexParity j ≠ degree → X i j = 0

def superSign (a b : ZMod 2) : ℂ :=
  if a = 1 ∧ b = 1 then -1 else 1

/-- A bilinear graded product with the matrix supercommutator and left-symmetric associator. -/
def AdmitsLSSA (m n : ℕ) : Prop :=
  ∃ product : SpecialLinear m n →ₗ[ℂ] SpecialLinear m n →ₗ[ℂ] SpecialLinear m n,
    (∀ (a b : ZMod 2) (x y : SpecialLinear m n),
      Homogeneous a x.val → Homogeneous b y.val →
        Homogeneous (a + b) (product x y).val ∧
        (product x y).val - superSign a b • (product y x).val =
          x.val * y.val - superSign a b • (y.val * x.val)) ∧
    (∀ (a b c : ZMod 2) (x y z : SpecialLinear m n),
      Homogeneous a x.val → Homogeneous b y.val → Homogeneous c z.val →
        product (product x y) z - product x (product y z) =
          superSign a b • (product (product y x) z - product y (product x z)))

theorem main : ∀ m n : ℕ, 1 ≤ n → n < m → (AdmitsLSSA m n ↔ m = n + 1) := by
  sorry

end OMA.S_arxiv_2208_06502
