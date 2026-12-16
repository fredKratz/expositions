import OMAStatements.S_mo_491242
import Mathlib

namespace OMA.S_mo_491242

open Finset PowerSeries

private lemma geometric_step : geometric = 1 + X * geometric := by
  have h : geometric * (1 - X) = 1 := by
    simpa only [geometric, invOneSubPow_inv_eq_one_sub_pow, pow_one] using (invOneSubPow ℤ 1).val_inv
  linear_combination h


private lemma geometric_coeff (n k : ℕ) :
    coeff n (geometric^(k+1)) = ((n+k).choose k : ℤ) := by
  have hp : geometric^(k+1) = (invOneSubPow ℤ (k+1)).val := by
    simp [geometric, invOneSubPow_eq_inv_one_sub_pow]
  rw [hp, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, Nat.add_comm k n]

private noncomputable def term (i k : ℕ) : PowerSeries ℤ :=
  X^i * geometric * (∏ j ∈ range i, (geometric + C ((j+1 : ℕ) : ℤ))) *
    (geometric + C (i : ℤ))^k

private noncomputable def truncated (m k : ℕ) : PowerSeries ℤ :=
  ∑ i ∈ range (m+1), term i k

private lemma term_zero (k : ℕ) : term 0 k = geometric^(k+1) := by
  simp [term, pow_succ, mul_comm]


private lemma term_succ (i k : ℕ) :
    term (i+1) k = X * ∑ j ∈ range (k+2), C ((k+1).choose j : ℤ) * term i j := by
  have hb :
      (∑ j ∈ range (k+2), C ((k+1).choose j : ℤ) * (geometric + C (i : ℤ)) ^ j) =
        (geometric + C ((i+1 : ℕ) : ℤ))^(k+1) := by
    have hm : geometric + C ((i+1 : ℕ) : ℤ) = (geometric + C (i : ℤ)) + 1 := by
      simp [Nat.cast_add, map_add, add_assoc]
    rw [hm, add_pow]
    apply sum_congr rfl
    intro j _
    simp [mul_comm]
  let F : PowerSeries ℤ := X^i * geometric * (∏ j ∈ range i, (geometric + C ((j+1 : ℕ) : ℤ)))
  calc
    term (i+1) k = X * (F * (geometric + C ((i+1 : ℕ) : ℤ))^(k+1)) := by
      simp only [term, prod_range_succ, pow_succ, F]
      ring
    _ = _ := by
      rw [← hb, mul_sum]
      congr 1
      apply sum_congr rfl
      intro j _
      simp only [F, term]
      ring

private lemma partial_succ (m k : ℕ) :
    truncated (m+1) k = geometric^(k+1) + X *
      ∑ j ∈ range (k+2), C ((k+1).choose j : ℤ) * truncated m j := by
  rw [truncated, sum_range_succ', term_zero]
  simp_rw [term_succ, ← mul_sum]
  rw [sum_comm, add_comm]
  congr 2
  apply sum_congr rfl
  intro j _
  rw [truncated, Finset.mul_sum]

private lemma partial_coeff (n m k : ℕ) (h : n ≤ m) :
    coeff n (truncated m k) = (R n k : ℤ) := by
  induction m generalizing n k with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp [truncated, term_zero, geometric_coeff, R]
  | succ m ih =>
    cases n with
    | zero =>
      rw [partial_succ, map_add, coeff_zero_X_mul, add_zero, geometric_coeff]
      simp [R]
    | succ n =>
      rw [partial_succ, map_add, coeff_succ_X_mul, geometric_coeff, map_sum, R]
      push_cast
      congr 1
      exact sum_congr rfl fun j _ => by rw [coeff_C_mul, ih n j (by omega)]

private lemma factor_eq (j : ℕ) : factor j = X * (C (j : ℤ) + geometric) := by
  unfold factor
  push_cast
  rw [map_add, map_one]
  linear_combination -X * geometric_step


private lemma prod_step (i : ℕ) :
    (∏ j ∈ range (i+1), factor j) = X * term i 0 := by
  simp [factor_eq, term, prod_mul_distrib, prod_const, prod_range_succ', pow_succ,
    add_comm, mul_assoc, mul_comm, mul_left_comm]

end OMA.S_mo_491242

open Finset PowerSeries OMA.S_mo_491242 in
theorem OMA.solution : type_of% @OMA.S_mo_491242.main := by
  intro n
  unfold a
  rw [sum_range_succ']
  simp_rw [prod_step, ← mul_sum, range_zero, prod_empty, map_add, coeff_succ_X_mul,
    coeff_one, Nat.add_one_ne_zero, ite_false, add_zero]
  exact (partial_coeff n n 0 le_rfl).symm
