import OMAStatements.S_oeis_a185966
import Mathlib

open PowerSeries in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a185966.main := by
  intro T G hT0 h0 hXG hG0 n hn
  have h1 : (1 - 2 * T + 3 * T ^ 2 + 2 * X * (1 - T)) * d⁄dX ℚ T = (1 - T) ^ 2 := by
    have := congrArg (d⁄dX ℚ) h0
    simp only [map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, derivative_one] at this
    push_cast at this
    linear_combination this
  have h1e : (1 - (T + T) + (T ^ 2 + T ^ 2 + T ^ 2) + (X + X) * (1 - T)) * d⁄dX ℚ T =
      (1 - T) ^ 2 := by
    linear_combination h1
  have h2 : (1 - 2 * T + 3 * T ^ 2 + 2 * X * (1 - T)) * d⁄dX ℚ (d⁄dX ℚ T) =
      -4 * (1 - T) * d⁄dX ℚ T - (d⁄dX ℚ T) ^ 2 * (6 * T - 2 - 2 * X) := by
    have := congrArg (d⁄dX ℚ) h1e
    simp only [map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
      smul_eq_mul, nsmul_eq_mul, derivative_one] at this
    push_cast at this
    linear_combination this
  have hθ2 : X * d⁄dX ℚ (X * d⁄dX ℚ T) = X * d⁄dX ℚ T + X ^ 2 * d⁄dX ℚ (d⁄dX ℚ T) := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul]
    ring
  generalize hT1 : d⁄dX ℚ T = T1 at h1 h2 hθ2
  generalize hT2 : d⁄dX ℚ T1 = T2 at h2 hθ2
  have hA : (1 - 2 * T + 3 * T ^ 2 + 2 * X * (1 - T)) ≠ 0 := by
    intro h
    have hc : constantCoeff T = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]; exact hT0
    have h3 := congrArg (coeff 0) h
    simp [hc, coeff_zero_eq_constantCoeff] at h3
  have E1 : (1 - 2 * T + 3 * T ^ 2 + 2 * X * (1 - T)) ^ 3 * T2 =
      -4 * (1 - T) * (1 - 2 * T + 3 * T ^ 2 + 2 * X * (1 - T)) * (1 - T) ^ 2 -
        ((1 - T) ^ 2) ^ 2 * (6 * T - 2 - 2 * X) := by
    linear_combination (1 - 2 * T + 3 * T ^ 2 + 2 * X * (1 - T)) ^ 2 * h2 +
      (-4 * (1 - T) * (1 - 2 * T + 3 * T ^ 2 + 2 * X * (1 - T))) * h1 +
      (-(6 * T - 2 - 2 * X) * ((1 - 2 * T + 3 * T ^ 2 + 2 * X * (1 - T)) * T1 + (1 - T) ^ 2)) * h1
  have h0r : T ^ 3 - T ^ 2 + T - X * (1 - T) ^ 2 = 0 := by linear_combination h0
  have hL : (12 * X ^ 6 - 68 * X ^ 5 + 28 * X ^ 4 - X ^ 3 + 6 * X ^ 2) * T2 +
      (6 * X ^ 5 - 12 * X ^ 4 + 46 * X ^ 3 + 13 * X ^ 2) * T1 + (-6 * X ^ 4 - 10 * X ^ 2) * T -
      (-6 * X ^ 4 + 12 * X ^ 3 + X ^ 2) = 0 := by
    have h3 : (1 - 2 * T + 3 * T ^ 2 + 2 * X * (1 - T)) ^ 3 *
        ((12 * X ^ 6 - 68 * X ^ 5 + 28 * X ^ 4 - X ^ 3 + 6 * X ^ 2) * T2 +
        (6 * X ^ 5 - 12 * X ^ 4 + 46 * X ^ 3 + 13 * X ^ 2) * T1 + (-6 * X ^ 4 - 10 * X ^ 2) * T -
        (-6 * X ^ 4 + 12 * X ^ 3 + X ^ 2)) = 0 := by
      linear_combination (12 * X ^ 6 - 68 * X ^ 5 + 28 * X ^ 4 - X ^ 3 + 6 * X ^ 2) * E1 +
        ((6 * X ^ 5 - 12 * X ^ 4 + 46 * X ^ 3 + 13 * X ^ 2) *
          (1 - 2 * T + 3 * T ^ 2 + 2 * X * (1 - T)) ^ 2) * h1 +
        (T ^ 4 * (-162 * X ^ 4 - 270 * X ^ 2) +
          T ^ 3 * (216 * X ^ 5 + 216 * X ^ 4 + 360 * X ^ 3 + 360 * X ^ 2) +
          T ^ 2 * (-768 * X ^ 5 + 300 * X ^ 4 - 840 * X ^ 3 - 300 * X ^ 2) +
          T * (888 * X ^ 5 - 360 * X ^ 4 + 480 * X ^ 3 + 168 * X ^ 2) - 336 * X ^ 5 + 6 * X ^ 4 -
          96 * X ^ 3 - 46 * X ^ 2) * h0r
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hA)
  have θc : ∀ (F : ℚ⟦X⟧) (m : ℕ), coeff m (X * d⁄dX ℚ F) = (m : ℚ) * coeff m F := by
    intro F m
    cases m with
    | zero => simp
    | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have hLθ : (C (-6 : ℚ) * (X * T1) + C (6 : ℚ) * (X * d⁄dX ℚ (X * T1))) +
      X * (C (14 : ℚ) * (X * T1) + C (-1 : ℚ) * (X * d⁄dX ℚ (X * T1))) +
      X ^ 2 * (C (-10 : ℚ) * T + C (18 : ℚ) * (X * T1) + C (28 : ℚ) * (X * d⁄dX ℚ (X * T1))) +
      X ^ 3 * (C (56 : ℚ) * (X * T1) + C (-68 : ℚ) * (X * d⁄dX ℚ (X * T1))) +
      X ^ 4 * (C (-6 : ℚ) * T + C (-6 : ℚ) * (X * T1) + C (12 : ℚ) * (X * d⁄dX ℚ (X * T1))) =
      C (-6 : ℚ) * X ^ 4 + C (12 : ℚ) * X ^ 3 + X ^ 2 := by
    rw [hθ2]
    simp only [map_neg, map_ofNat, map_one]
    linear_combination hL
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
  have key := congrArg (coeff (j + 5)) hLθ
  subst hT1
  have hg : ∀ k, coeff k G = coeff (k + 1) T := by
    intro k
    rw [← hXG, coeff_succ_X_mul]
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul', θc, coeff_X_pow] at key
  rw [show j + 5 = (j + 4) + 1 from rfl, coeff_succ_X_mul] at key
  simp only [map_add, coeff_C_mul, θc] at key
  have e2 : j + 4 + 1 - 2 = j + 3 := by omega
  have e3 : j + 4 + 1 - 3 = j + 2 := by omega
  have e4 : j + 4 + 1 - 4 = j + 1 := by omega
  have c2 : 2 ≤ j + 4 + 1 := by omega
  have c3 : 3 ≤ j + 4 + 1 := by omega
  have c4 : 4 ≤ j + 4 + 1 := by omega
  have d4 : ¬ (j + 4 + 1 = 4) := by omega
  have d3 : ¬ (j + 4 + 1 = 3) := by omega
  have d2 : ¬ (j + 4 + 1 = 2) := by omega
  simp only [if_pos c2, if_pos c3, if_pos c4, if_neg d4, if_neg d3, if_neg d2, e2, e3, e4] at key
  have f1 : j + 4 - 1 = j + 3 := by omega
  have f2 : j + 4 - 2 = j + 2 := by omega
  have f3 : j + 4 - 3 = j + 1 := by omega
  have f4 : j + 4 - 4 = j := by omega
  rw [f1, f2, f3, f4]
  simp only [hg]
  simp only [Nat.add_assoc, Nat.reduceAdd] at key ⊢
  push_cast at key ⊢
  linear_combination key
