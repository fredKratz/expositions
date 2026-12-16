import OMAStatements.S_oeis_a268601
import Mathlib

open PowerSeries in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268601.main := by
  intro F K G hF hF0 hK hK0 hG n hn
  have hD : ∀ (k : ℕ) [k.AtLeastTwo], d⁄dX ℚ (OfNat.ofNat k : ℚ⟦X⟧) = 0 := fun k _ =>
    Derivation.map_natCast (d⁄dX ℚ) k
  obtain ⟨F1, hF1⟩ : ∃ Z, d⁄dX ℚ F = Z := ⟨_, rfl⟩
  obtain ⟨K1, hK1⟩ : ∃ Z, d⁄dX ℚ K = Z := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ Z, d⁄dX ℚ G = Z := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ Z, d⁄dX ℚ G1 = Z := ⟨_, rfl⟩
  have ne0c : ∀ F : ℚ⟦X⟧, constantCoeff F ≠ 0 → F ≠ 0 := by
    intro F hF h
    rw [h] at hF
    simp at hF
  have n2 : (2 : ℚ⟦X⟧) ≠ 0 := ne0c _ (by rw [map_ofNat]; norm_num)
  have dF : 2 * F * F1 = (-4) := by
    have := congrArg (d⁄dX ℚ) hF
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD, hF1, hK1, hG1, hG2] at this
    push_cast at this
    linear_combination this
  have rF : 2 * (1 - 4*X) * F1 - (-4) * F = 0 := by
    linear_combination F * dF - 2 * F1 * hF
  have zF : (1 - 4*X : ℚ⟦X⟧) ≠ 0 := ne0c _ (by simp)
  have dK : 2 * K * K1 = (4) := by
    have := congrArg (d⁄dX ℚ) hK
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD, hF1, hK1, hG1, hG2] at this
    push_cast at this
    linear_combination this
  have rK : 2 * (4*X + 1) * K1 - (4) * K = 0 := by
    linear_combination K * dK - 2 * K1 * hK
  have zK : (4*X + 1 : ℚ⟦X⟧) ≠ 0 := ne0c _ (by simp)
  have Q0 : (128*X ^ 2 - 128*X + 24) * (2 * (128*X ^ 2 - 128*X + 24) * (1 - 4*X) * (4*X + 1)) ^ 0 * G = (32*X - 8) + (12 - 16*X) * F + (16*X - 4) * K := by
    linear_combination (F * (4 + 2 * K)) * hG + (8*G*K ^ 2 - 32*G - 4*K - 8) * hF + (-4*F - 32*G*X + 8*G) * hK
  have Q1 : (128*X ^ 2 - 128*X + 24) * (2 * (128*X ^ 2 - 128*X + 24) * (1 - 4*X) * (4*X + 1)) ^ 1 * G1 = (131072*X ^ 4 - 65536*X ^ 3 + 4096*X - 512) + (-32768*X ^ 4 + 49152*X ^ 3 - 16384*X ^ 2 - 3072*X + 1152) * F + (32768*X ^ 4 + 16384*X ^ 3 - 24576*X ^ 2 + 7168*X - 640) * K := by
    have := congrArg (d⁄dX ℚ) Q0
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD, hF1, hK1, hG1, hG2] at this
    push_cast at this
    linear_combination (2 * (128*X ^ 2 - 128*X + 24) * (1 - 4*X) * (4*X + 1)) * this - (-8192*X ^ 3 + 4096*X ^ 2 + 512*X - 256) * Q0 + (-8192*X ^ 4 + 12288*X ^ 3 - 4096*X ^ 2 - 768*X + 288) * rF + (-8192*X ^ 4 + 12288*X ^ 3 - 6144*X ^ 2 + 1280*X - 96) * rK
  have Q2 : (128*X ^ 2 - 128*X + 24) * (2 * (128*X ^ 2 - 128*X + 24) * (1 - 4*X) * (4*X + 1)) ^ 2 * G2 = (1073741824*X ^ 7 - 805306368*X ^ 6 + 67108864*X ^ 5 + 83886080*X ^ 4 - 20971520*X ^ 3 - 1048576*X ^ 2 + 786432*X - 65536) + (-201326592*X ^ 7 + 452984832*X ^ 6 - 314572800*X ^ 5 + 28311552*X ^ 4 + 41680896*X ^ 3 - 8847360*X ^ 2 - 1327104*X + 331776) * F + (201326592*X ^ 7 + 251658240*X ^ 6 - 457179136*X ^ 5 + 225443840*X ^ 4 - 45875200*X ^ 3 + 2424832*X ^ 2 + 409600*X - 45056) * K := by
    have := congrArg (d⁄dX ℚ) Q1
    simp only [map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, derivative_X, smul_eq_mul, nsmul_eq_mul, derivative_one, hD, hF1, hK1, hG1, hG2] at this
    push_cast at this
    linear_combination (2 * (128*X ^ 2 - 128*X + 24) * (1 - 4*X) * (4*X + 1)) * this - (-24576*X ^ 3 + 16384*X ^ 2 - 512*X - 512) * Q1 + (-16777216*X ^ 7 + 37748736*X ^ 6 - 26214400*X ^ 5 + 2359296*X ^ 4 + 3473408*X ^ 3 - 737280*X ^ 2 - 110592*X + 27648) * rF + (-16777216*X ^ 7 + 12582912*X ^ 6 + 15728640*X ^ 5 - 22282240*X ^ 4 + 10813440*X ^ 3 - 2605056*X ^ 2 + 315392*X - 15360) * rK
  have hd0 : (128*X ^ 2 - 128*X + 24 : ℚ⟦X⟧) ≠ 0 := by
    have h : (8 * (1 - 4 * X) * (3 - 4 * X) : ℚ⟦X⟧) ≠ 0 := ne0c _ (by simp only [map_mul, map_sub, map_ofNat, map_one, constantCoeff_X]; norm_num)
    intro h'
    exact h (by linear_combination h')
  have hm : ((2 * (128*X ^ 2 - 128*X + 24) * (1 - 4*X) * (4*X + 1)) : ℚ⟦X⟧) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero n2 hd0) zF) zK
  have hL : (-576*X ^ 4 - 160*X ^ 3 - 68*X ^ 2) * G + (-2304*X ^ 5 + 640*X ^ 4 + 112*X ^ 3 + 16*X ^ 2) * G1 + (-768*X ^ 6 + 640*X ^ 5 - 40*X ^ 3 + 3*X ^ 2) * G2 - (48*X ^ 3 + 12*X ^ 2) = 0 := by
    have h3 : ((128*X ^ 2 - 128*X + 24) * (2 * (128*X ^ 2 - 128*X + 24) * (1 - 4*X) * (4*X + 1)) ^ 2) * ((-576*X ^ 4 - 160*X ^ 3 - 68*X ^ 2) * G + (-2304*X ^ 5 + 640*X ^ 4 + 112*X ^ 3 + 16*X ^ 2) * G1 + (-768*X ^ 6 + 640*X ^ 5 - 40*X ^ 3 + 3*X ^ 2) * G2 - (48*X ^ 3 + 12*X ^ 2)) = 0 := by
      linear_combination ((-576*X ^ 4 - 160*X ^ 3 - 68*X ^ 2) * (2 * (128*X ^ 2 - 128*X + 24) * (1 - 4*X) * (4*X + 1)) ^ 2) * Q0 + ((-2304*X ^ 5 + 640*X ^ 4 + 112*X ^ 3 + 16*X ^ 2) * (2 * (128*X ^ 2 - 128*X + 24) * (1 - 4*X) * (4*X + 1)) ^ 1) * Q1 + ((-768*X ^ 6 + 640*X ^ 5 - 40*X ^ 3 + 3*X ^ 2) * (2 * (128*X ^ 2 - 128*X + 24) * (1 - 4*X) * (4*X + 1)) ^ 0) * Q2
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero hd0 (pow_ne_zero 2 hm))
  have hθ2 : X * d⁄dX ℚ (X * G1) = 1 * X ^ 1 * G1 + 1 * X ^ 2 * G2 := by
    simp only [Derivation.leibniz, map_add, derivative_X, smul_eq_mul, derivative_one, hG2]
    ring
  have θc : ∀ (F : ℚ⟦X⟧) (m : ℕ), coeff m (X * d⁄dX ℚ F) = (m : ℚ) * coeff m F := by
    intro F m
    cases m with
    | zero => simp
    | succ m => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring
  have hLθ : (C (-3 : ℚ) * (X * G1) + C (3 : ℚ) * (X * d⁄dX ℚ (X * G1))) +
      X ^ 1 * (C (56 : ℚ) * (X * G1) + C (-40 : ℚ) * (X * d⁄dX ℚ (X * G1))) +
      X ^ 2 * (C (-68 : ℚ) * G + C (112 : ℚ) * (X * G1)) +
      X ^ 3 * (C (-160 : ℚ) * G + C (640 : ℚ) * (X * d⁄dX ℚ (X * G1))) +
      X ^ 4 * (C (-576 : ℚ) * G + C (-1536 : ℚ) * (X * G1) + C (-768 : ℚ) * (X * d⁄dX ℚ (X * G1))) = C (12 : ℚ) * X ^ 2 + C (48 : ℚ) * X ^ 3 := by
    rw [hθ2]
    simp only [map_neg, map_ofNat, map_one]
    linear_combination hL
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
  have key := congrArg (coeff (j + 4)) hLθ
  subst hG2 hG1
  simp only [map_add, map_zero, coeff_C_mul, coeff_X_pow_mul', θc, coeff_X_pow] at key
  have e1 : j + 4 - 1 = j + 3 := by omega
  have c1 : 1 ≤ j + 4 := by omega
  have e2 : j + 4 - 2 = j + 2 := by omega
  have c2 : 2 ≤ j + 4 := by omega
  have e3 : j + 4 - 3 = j + 1 := by omega
  have c3 : 3 ≤ j + 4 := by omega
  have e4 : j + 4 - 4 = j := by omega
  have c4 : 4 ≤ j + 4 := by omega
  have d2 : ¬ (j + 4 = 2) := by omega
  have d3 : ¬ (j + 4 = 3) := by omega
  simp only [if_pos c1, e1, if_pos c2, e2, if_pos c3, e3, if_pos c4, e4, if_neg d2, if_neg d3] at key
  rw [e1, e2, e3, e4]
  push_cast at key ⊢
  linear_combination (1 : ℚ) * key
