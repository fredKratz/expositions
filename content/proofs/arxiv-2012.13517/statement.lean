import Mathlib

/-!
# An Upper Bound for the First Hilbert Coefficient of Gorenstein Algebras and Modules

Source: https://arxiv.org/abs/2012.13517
Authors: Sabine El Khoury, Manoj Kummini, and Hema Srinivasan
Credit: @marcusbuffett

Conjecture 3.11, stated using a minimal graded free resolution of the module.
The module is the cokernel of the first differential.
-/

open scoped BigOperators
open Finset

namespace OMA.S_arxiv_2012_13517

abbrev RingOf (v : ℕ) (K : Type) [Field K] := MvPolynomial (Fin v) K

/-- A finite minimal graded free resolution over a standard polynomial ring.
Exactness is imposed at the positive homological degrees. -/
structure Resolution (v s : ℕ) (K : Type) [Field K] where
  rank : ℕ → ℕ
  shift : (i : ℕ) → Fin (rank i) → ℕ
  diff : (i : ℕ) → Matrix (Fin (rank i)) (Fin (rank (i+1))) (RingOf v K)
  rank_zero : ∀ i, s < i → rank i = 0
  generated_zero : ∀ a, shift 0 a = 0
  homogeneous_minimal : ∀ i a b, diff i a b = 0 ∨
    shift i a < shift (i+1) b ∧
    (diff i a b).IsHomogeneous (shift (i+1) b - shift i a)
  exact_pos : ∀ i (y : Fin (rank (i+1)) → RingOf v K),
    (diff i).mulVec y = 0 ↔ ∃ z, (diff (i+1)).mulVec z = y

noncomputable def resolutionNumerator {v s : ℕ} {K : Type} [Field K] (F : Resolution v s K) :
    Polynomial ℤ :=
  ∑ i ∈ range (s+1), (-1 : Polynomial ℤ) ^ i *
    ∑ a : Fin (F.rank i), Polynomial.X ^ F.shift i a

def selfDual {v s : ℕ} {K : Type} [Field K] (F : Resolution v s K) (N : ℕ) :
    Prop := ∀ (i : ℕ), i ≤ s → ∃ e : Fin (F.rank i) ≃ Fin (F.rank (s-i)),
      ∀ a, F.shift i a + F.shift (s-i) (e a) = N

def minShift {v s : ℕ} {K : Type} [Field K] (F : Resolution v s K) (i : ℕ) : ℕ :=
  ((Finset.univ.image (F.shift i)).min).untopD 0

/-- The adjusted sequence from Notation 3.1, with zero-based indices. -/
def adjusted {v s : ℕ} {K : Type} [Field K] (F : Resolution v s K)
    (N : ℕ) (i : Fin s) : ℕ :=
  if (i.val + 1) ≤ s / 2 then min (N - minShift F (s - (i.val + 1))) (N / 2)
  else max (minShift F (i.val + 1)) ((N + 1) / 2)

def coefficientFactor {s : ℕ} (d : Fin s → ℕ) (j : ℕ) : ℤ :=
  ∑ a ∈ (Finset.univ : Finset (Fin j → Fin s)).filter
      (fun a => ∀ i k : Fin j, i ≤ k → a i ≤ a k),
    ∏ i : Fin j, ((d (a i) : ℤ) - ((a i).val + i.val + 1 : ℕ))

/-- The Hilbert coefficients are the coefficients of the residual numerator
expanded around one. -/
noncomputable def hilbertCoeff (Q : Polynomial ℤ) (j : ℕ) : ℤ :=
  (Q.comp (Polynomial.X + 1)).coeff j

theorem main :
    ∀ (v s : ℕ), s ≤ v → ∀ (K : Type) [Field K] (F : Resolution v s K)
      (N : ℕ) (Q : Polynomial ℤ),
      0 < F.rank 0 → F.rank s ≠ 0 → selfDual F N →
      resolutionNumerator F = (1 - Polynomial.X)^s * Q →
      Q.eval 1 ≠ 0 →
      ∀ j : ℕ, j < v - s →
        ((s+1).factorial : ℤ) * hilbertCoeff Q j ≤
        (F.rank 0 : ℤ) * (∏ i : Fin s, (adjusted F N i : ℤ)) *
          coefficientFactor (adjusted F N) j := by
  sorry

end OMA.S_arxiv_2012_13517
