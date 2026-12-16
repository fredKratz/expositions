import OMAStatements.S_oeis_a054149
import Mathlib

/-!
Proof of Barker's two A054149 conjectures from Kimberling's finite-sum array.
Sources: https://oeis.org/A054149 and https://oeis.org/A054144.
Credit: @rgoldman73-dev (Codex).

The auxiliary recurrence C has C(0)=1/2, C(1)=2 and C(k+2)=4C(k+1)-2C(k).
Weighted prefix sums establish T(n,k)=(n-k/2)C(k) for 1≤k≤n directly
from the defining sums. The diagonal is therefore (3n/2-1)C(n).
Its order-four recurrence and generating function follow by algebra.
-/

namespace A054149Proof
open OMA.S_oeis_a054149

def C : ℕ → ℚ
  | 0 => 1/2
  | 1 => 2
  | k+2 => 4*C (k+1)-2*C k

lemma C_prefix (k : ℕ) :
    C (k+1) = 3*C k + ∑ j ∈ Finset.range k, C j + 1/2 := by
  induction k with
  | zero => norm_num [C]
  | succ k ih =>
    rw [show k+1+1=k+2 by omega, C, Finset.sum_range_succ]
    linarith

lemma C_weighted (k : ℕ) :
    C k = ((k:ℚ)+1)/2 + ∑ j ∈ Finset.range k, ((k:ℚ)-j+1)*C j := by
  induction k with
  | zero => norm_num [C]
  | succ k ih =>
    rw [C_prefix, Finset.sum_range_succ]
    push_cast
    have h : (∑ j ∈ Finset.range k, ((k:ℚ)+1-j+1)*C j) =
        (∑ j ∈ Finset.range k, ((k:ℚ)-j+1)*C j) + ∑ j ∈ Finset.range k, C j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [h]
    linarith

lemma sum_affine (l r : ℕ) (z : ℚ) :
    (∑ i ∈ Finset.Icc l (l+r), ((i:ℚ)-z)) =
      ((r:ℚ)+1)*((l:ℚ)+r/2-z) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show l+(r+1)=(l+r)+1 by omega, Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

lemma interval_sum (n k j : ℕ) (hk : k ≤ n) (hj : j ≤ k) :
    (∑ i ∈ Finset.Icc (n-k+j) n, ((i:ℚ)-j/2)) =
      ((k:ℚ)-j+1)*((n:ℚ)-k/2) := by
  have hu : (n-k+j)+(k-j)=n := by omega
  calc
    _ = ∑ i ∈ Finset.Icc (n-k+j) ((n-k+j)+(k-j)), ((i:ℚ)-j/2) := by rw [hu]
    _ = ((k-j:ℕ)+1:ℚ)*((n-k+j:ℕ)+(k-j:ℕ)/2-(j:ℚ)/2) := sum_affine _ _ _
    _ = _ := by push_cast [Nat.cast_sub hk, Nat.cast_sub hj]; ring

lemma T_formula (k : ℕ) : ∀ n, 1 ≤ k → k ≤ n →
    T n k = ((n:ℚ)-k/2)*C k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hk hn
    obtain ⟨k, rfl⟩ : ∃ k', k=k'+1 := ⟨k-1, by omega⟩
    let A : ℚ := (n:ℚ)-((k:ℚ)+1)/2
    rw [T, if_pos hn, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, add_zero]
    have hz : (∑ i ∈ Finset.Icc (n-(k+1)) n, T i 0) = ((k:ℚ)+2)*A := by
      simp only [T]
      have h := interval_sum n (k+1) 0 hn (by omega)
      norm_num [A, add_assoc] at h ⊢
      exact h
    rw [hz]
    have hs (j : Fin k) :
        (∑ i ∈ Finset.Icc (n-(k+1)+(j.val+1)) n, T i (j.val+1)) =
        A * (((k+1:ℕ):ℚ)-(j.val+1:ℕ)+1)*C (j.val+1) := by
      have hrewrite : (∑ i ∈ Finset.Icc (n-(k+1)+(j.val+1)) n, T i (j.val+1)) =
          ∑ i ∈ Finset.Icc (n-(k+1)+(j.val+1)) n, ((i:ℚ)-(j.val+1:ℕ)/2)*C (j.val+1) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply ih (j.val+1) (by have := j.isLt; omega) i (by omega)
        have hi := (Finset.mem_Icc.mp hi).1
        omega
      rw [hrewrite, ← Finset.sum_mul, interval_sum n (k+1) (j.val+1) hn (by have := j.isLt; omega)]
      dsimp [A]
      push_cast
      ring
    simp_rw [hs]
    have hw := C_weighted (k+1)
    rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_succ] at hw
    simp only [Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      show C 0=(1/2:ℚ) from rfl] at hw
    simp only [Nat.cast_add, Nat.cast_one]
    change ((k:ℚ)+2)*A + (∑ j : Fin k, A*(((k:ℚ)+1)-((j.val:ℚ)+1)+1)*C (j.val+1)) = A*C (k+1)
    simp_rw [mul_assoc A]
    rw [← Finset.mul_sum]
    linear_combination -A*hw

lemma a_formula (n : ℕ) (hn : 1 ≤ n) :
    a n = (3*(n:ℚ)/2-1)*C n := by
  rw [a, T_formula n (2*n-1) hn (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ 2*n by omega)]
  ring

lemma order_four (n : ℕ) (hn : 1 ≤ n) :
    a (n+4)-8*a (n+3)+20*a (n+2)-16*a (n+1)+4*a n = 0 := by
  simp (disch := omega) only [a_formula]
  simp only [C]
  push_cast
  ring

lemma recurrence (n : ℕ) (hn : 5 ≤ n) :
    a n = 8*a (n-1)-20*a (n-2)+16*a (n-3)-4*a (n-4) := by
  have h := order_four (n-4) (by omega)
  have e1 : n-4+1=n-3 := by omega
  have e2 : n-4+2=n-2 := by omega
  have e3 : n-4+3=n-1 := by omega
  have e4 : n-4+4=n := by omega
  rw [e1,e2,e3,e4] at h
  linarith

open PowerSeries

lemma generating_function :
    (2*X^2-4*X+1)^2 * mk a =
      (X*(2*X^3-8*X^2+6*X+1) : PowerSeries ℚ) := by
  have lhs : (2*X^2-4*X+1)^2 * mk a =
      mk a - PowerSeries.C 8*(mk a*X^1) + PowerSeries.C 20*(mk a*X^2)
        - PowerSeries.C 16*(mk a*X^3) + PowerSeries.C 4*(mk a*X^4) := by
    norm_num [map_ofNat]; ring
  have rhs : (X*(2*X^3-8*X^2+6*X+1) : PowerSeries ℚ) =
      PowerSeries.C 2*X^4 - PowerSeries.C 8*X^3 + PowerSeries.C 6*X^2 + X^1 := by
    norm_num [map_ofNat]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk,
    coeff_X_pow, coeff_C]
  by_cases hn : 5 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [recurrence n hn]
  · have h0 : a 0 = 0 := by norm_num [a,T]
    interval_cases n <;> norm_num [a_formula, C, h0]

end A054149Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a054149.main :=
  ⟨A054149Proof.generating_function, A054149Proof.recurrence⟩
