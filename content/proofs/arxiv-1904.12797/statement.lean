import Mathlib

/-!
# On varieties defined by large sets of quadrics and their application to error-correcting codes

Simeon Ball and Valentina Pepe, https://arxiv.org/abs/1904.12797, Conjecture 7.
Projective points are represented by nonzero coordinate vectors. The projection
from the chosen center is represented by a surjective linear map whose kernel
is the span of those representatives. An increasing selection enumerates each
k-element subset of the arc exactly once.
-/

namespace OMA.S_arxiv_1904_12797

open Set Matrix

abbrev Vec (K : Type) (k : ℕ) := Fin k → K
abbrev Monomial (k : ℕ) := { ij : Fin k × Fin k // ij.1 ≤ ij.2 }
abbrev Quadric (K : Type) (k : ℕ) := Monomial k → K

def evalQuad {K : Type} [Field K] {k : ℕ} (x : Vec K k) :
    Quadric K k →ₗ[K] K where
  toFun q := ∑ j : Monomial k, q j * (x j.val.1 * x j.val.2)
  map_add' a b := by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

def quadricsThrough {K : Type} [Field K] {k n : ℕ} (x : Fin n → Vec K k) :
    Submodule K (Quadric K k) :=
  ⨅ i, LinearMap.ker (evalQuad (x i))

def IsArc {K : Type} [Field K] {k n : ℕ} (x : Fin n → Vec K k) : Prop :=
  (∀ i, x i ≠ 0) ∧
    ∀ f : Fin k → Fin n, StrictMono f →
      (Matrix.of fun (i j : Fin k) => x (f i) j).det ≠ 0

/-- Projection of the common zero set from any center of k−4 projective
points lands in the common zero set of two independent quadrics. -/
theorem main :
    ∀ (K : Type) [Field K] [Finite K] (k : ℕ), 4 ≤ k →
      ∀ (x : Fin (2*k+3) → Vec K k), IsArc x →
      let U := quadricsThrough x
      (k-1).choose 2 - 1 ≤ Module.finrank K U →
      ∀ (c : Fin (k-4) → Vec K k),
        (∀ i, c i ≠ 0 ∧ ∀ q : U, evalQuad (c i) q.1 = 0) →
        ∀ p : Vec K k →ₗ[K] Vec K 4,
          Function.Surjective p → LinearMap.ker p = Submodule.span K (range c) →
          ∃ q : Fin 2 → Quadric K 4, LinearIndependent K q ∧
            ∀ z : Vec K k, (∀ f : U, evalQuad z f.1 = 0) → p z ≠ 0 →
              ∀ i, evalQuad (p z) (q i) = 0 := by
  sorry

end OMA.S_arxiv_1904_12797
