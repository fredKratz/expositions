import OMAStatements.S_arxiv_2504_21204
import Mathlib

/-! Disproof: for k = 2, r = 7, s = 0 the parameters t = 2 and t = 8 (same parity, 8 = 2 * 4 and
4 ^ 2 = 1 mod 15) give the same value of `apsInvariant`. All quantities live in the 15th cyclotomic
field; the identity is checked modulo the 15th cyclotomic polynomial. -/

open OMA.S_arxiv_2504_21204 Finset

namespace OMA.D_arxiv_2504_21204

lemma prim : IsPrimitiveRoot (root 15) 15 := by
  unfold root
  exact_mod_cast Complex.isPrimitiveRoot_exp 15 (by norm_num)

lemma h15 : root 15 ^ 15 = 1 := prim.pow_eq_one

lemma hPhi : root 15 ^ 8 - root 15 ^ 7 + root 15 ^ 5 - root 15 ^ 4 + root 15 ^ 3 - root 15 + 1 = 0 := by
  set z := root 15
  have h5 : z ^ 5 ≠ 1 := prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h3 : z ^ 3 ≠ 1 := prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have e1 : (z ^ 5 - 1) * (z ^ 10 + z ^ 5 + 1) = 0 := by linear_combination h15
  have e2 : z ^ 10 + z ^ 5 + 1 = 0 := (mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr h5)
  have e3 : (z ^ 2 + z + 1) * (z ^ 8 - z ^ 7 + z ^ 5 - z ^ 4 + z ^ 3 - z + 1) = 0 := by
    linear_combination e2
  have e4 : z ^ 2 + z + 1 ≠ 0 := by
    intro h
    apply h3
    linear_combination (z - 1) * h
  exact (mul_eq_zero.mp e3).resolve_left e4

lemma hpow (j : ℕ) : root 15 ^ j = root 15 ^ (j % 15) := by
  conv_lhs => rw [← Nat.mod_add_div j 15, pow_add, pow_mul, h15, one_pow, mul_one]

lemma hc (j : ℕ) : pair (root 15) j = root 15 ^ (j % 15) + root 15 ^ ((15 - j % 15) % 15) := by
  unfold pair
  rw [hpow j]
  congr 1
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_add, hpow, show (j % 15 + (15 - j % 15) % 15) % 15 = 0 by omega, pow_zero]

lemma root4 : root (3 + 1) = Complex.I := by
  unfold root
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

lemma mixed (t q : ℕ) (ht : Even t) :
    mixedTerm 2 7 t 0 q = (pair (root 15) (t * q) - 2) *
      (1 / (2 - pair (root 15) q) + 2 * (1 / pair (root 15) q) + 1 / (-2 - pair (root 15) q)) := by
  have hev : ∀ l : ℕ, (-1 : ℂ) ^ (t * l) = 1 := fun l => (ht.mul_right l).neg_one_pow
  have p0 : pair Complex.I 0 = 2 := by norm_num [pair]
  have p1 : pair Complex.I 1 = 0 := by simp [pair]
  have p2 : pair Complex.I 2 = -2 := by norm_num [pair, Complex.I_sq]
  have p3 : pair Complex.I 3 = 0 := by
    simp only [pair, pow_succ, pow_zero, one_mul, Complex.I_mul_I]
    rw [show (-1 : ℂ) * Complex.I = -Complex.I by ring, inv_neg, Complex.inv_I]
    ring
  unfold mixedTerm
  rw [show (2 : ℕ) ^ 2 = 3 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [hev, root4, p0, p1, p2, p3, mul_zero, pow_zero]
  norm_num
  ring

lemma hA1 : 1 / (2 - pair (root 15) 1) = (4:ℂ) + (-1:ℂ)*root 15^2 + (2:ℂ)*root 15^3 + (-2:ℂ)*root 15^4 + (1:ℂ)*root 15^5 + (1:ℂ)*root 15^6 + (-3:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((7:ℂ) + (3:ℂ)*root 15^1 + (1:ℂ)*root 15^2 + (-1:ℂ)*root 15^3 + (-3:ℂ)*root 15^4 + (-4:ℂ)*root 15^5 + (-4:ℂ)*root 15^6 + (-3:ℂ)*root 15^7 + (-2:ℂ)*root 15^8 + (-1:ℂ)*root 15^9 + (1:ℂ)*root 15^11 + (2:ℂ)*root 15^12 + (3:ℂ)*root 15^13) * hPhi

lemma hB1 : 1 / (pair (root 15) 1) = (1:ℂ)*root 15^2 + (-2:ℂ)*root 15^4 + (1:ℂ)*root 15^5 + (1:ℂ)*root 15^6 + (-1:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((-1:ℂ) + (-1:ℂ)*root 15^1 + (-1:ℂ)*root 15^2 + (1:ℂ)*root 15^3 + (1:ℂ)*root 15^4 + (1:ℂ)*root 15^7 + (-1:ℂ)*root 15^9 + (1:ℂ)*root 15^11 + (-1:ℂ)*root 15^13) * hPhi

lemma hD1 : 1 / (-2 - pair (root 15) 1) = (-4:ℂ) + (8:ℂ)*root 15^1 + (-9:ℂ)*root 15^2 + (6:ℂ)*root 15^3 + (-2:ℂ)*root 15^4 + (-3:ℂ)*root 15^5 + (5:ℂ)*root 15^6 + (-3:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((7:ℂ) + (-5:ℂ)*root 15^1 + (5:ℂ)*root 15^2 + (-5:ℂ)*root 15^3 + (5:ℂ)*root 15^4 + (-4:ℂ)*root 15^5 + (4:ℂ)*root 15^6 + (-3:ℂ)*root 15^7 + (2:ℂ)*root 15^8 + (-1:ℂ)*root 15^9 + (1:ℂ)*root 15^11 + (-2:ℂ)*root 15^12 + (3:ℂ)*root 15^13) * hPhi

lemma hA2 : 1 / (2 - pair (root 15) 2) = (2:ℂ) + (-2:ℂ)*root 15^1 + (2:ℂ)*root 15^2 + (-1:ℂ)*root 15^3 + (1:ℂ)*root 15^5 + (-1:ℂ)*root 15^6 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((3:ℂ) + (-1:ℂ)*root 15^1 + (1:ℂ)*root 15^2 + (-2:ℂ)*root 15^3 + (-2:ℂ)*root 15^5 + (-1:ℂ)*root 15^7 + (1:ℂ)*root 15^11) * hPhi

lemma hB2 : 1 / (pair (root 15) 2) = (-2:ℂ)*root 15^1 + (1:ℂ)*root 15^3 + (1:ℂ)*root 15^5 + (-1:ℂ)*root 15^6 + (-2:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((-1:ℂ) + (-1:ℂ)*root 15^1 + (-1:ℂ)*root 15^2 + (-2:ℂ)*root 15^3 + (-2:ℂ)*root 15^4 + (2:ℂ)*root 15^6 + (3:ℂ)*root 15^7 + (2:ℂ)*root 15^8 + (-2:ℂ)*root 15^10 + (-3:ℂ)*root 15^11 + (-2:ℂ)*root 15^12) * hPhi

lemma hD2 : 1 / (-2 - pair (root 15) 2) = (-2:ℂ) + (-2:ℂ)*root 15^1 + (6:ℂ)*root 15^2 + (-1:ℂ)*root 15^3 + (-8:ℂ)*root 15^4 + (5:ℂ)*root 15^5 + (3:ℂ)*root 15^6 + (-4:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((3:ℂ) + (7:ℂ)*root 15^1 + (-3:ℂ)*root 15^2 + (-2:ℂ)*root 15^3 + (4:ℂ)*root 15^4 + (2:ℂ)*root 15^5 + (-4:ℂ)*root 15^6 + (-1:ℂ)*root 15^7 + (4:ℂ)*root 15^8 + (-4:ℂ)*root 15^10 + (1:ℂ)*root 15^11 + (4:ℂ)*root 15^12) * hPhi

lemma hA4 : 1 / (2 - pair (root 15) 4) = (1:ℂ) + (-1:ℂ)*root 15^2 + (2:ℂ)*root 15^4 + (-1:ℂ)*root 15^5 + (-1:ℂ)*root 15^6 + (1:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((1:ℂ) + (1:ℂ)*root 15^1 + (-1:ℂ)*root 15^2 + (-2:ℂ)*root 15^3 + (1:ℂ)*root 15^4 + (-1:ℂ)*root 15^6 + (1:ℂ)*root 15^8 + (-1:ℂ)*root 15^10) * hPhi

lemma hB4 : 1 / (pair (root 15) 4) = (-3:ℂ) + (1:ℂ)*root 15^2 + (-2:ℂ)*root 15^3 + (2:ℂ)*root 15^4 + (-1:ℂ)*root 15^5 + (-1:ℂ)*root 15^6 + (3:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((-1:ℂ) + (-1:ℂ)*root 15^1 + (-1:ℂ)*root 15^2 + (-3:ℂ)*root 15^4 + (-2:ℂ)*root 15^5 + (-1:ℂ)*root 15^6 + (1:ℂ)*root 15^8 + (2:ℂ)*root 15^9 + (3:ℂ)*root 15^10) * hPhi

lemma hD4 : 1 / (-2 - pair (root 15) 4) = (-3:ℂ) + (-8:ℂ)*root 15^1 + (-1:ℂ)*root 15^2 + (4:ℂ)*root 15^3 + (2:ℂ)*root 15^4 + (3:ℂ)*root 15^5 + (-5:ℂ)*root 15^6 + (-7:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((5:ℂ) + (21:ℂ)*root 15^1 + (23:ℂ)*root 15^2 + (10:ℂ)*root 15^3 + (-7:ℂ)*root 15^4 + (-12:ℂ)*root 15^5 + (-9:ℂ)*root 15^6 + (9:ℂ)*root 15^8 + (12:ℂ)*root 15^9 + (7:ℂ)*root 15^10) * hPhi

lemma hA7 : 1 / (2 - pair (root 15) 7) = (1:ℂ) + (2:ℂ)*root 15^1 + (-1:ℂ)*root 15^3 + (-1:ℂ)*root 15^5 + (1:ℂ)*root 15^6 + (2:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((1:ℂ) + (5:ℂ)*root 15^1 + (5:ℂ)*root 15^2 + (2:ℂ)*root 15^3 + (-2:ℂ)*root 15^4 + (-5:ℂ)*root 15^5 + (-5:ℂ)*root 15^6 + (-2:ℂ)*root 15^7) * hPhi

lemma hB7 : 1 / (pair (root 15) 7) = (-1:ℂ) + (2:ℂ)*root 15^1 + (-2:ℂ)*root 15^2 + (1:ℂ)*root 15^3 + (-1:ℂ)*root 15^5 + (1:ℂ)*root 15^6 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((-1:ℂ) + (-1:ℂ)*root 15^1 + (-1:ℂ)*root 15^2 + (1:ℂ)*root 15^5 + (1:ℂ)*root 15^6) * hPhi

lemma hD7 : 1 / (-2 - pair (root 15) 7) = (-15:ℂ) + (2:ℂ)*root 15^1 + (4:ℂ)*root 15^2 + (-9:ℂ)*root 15^3 + (8:ℂ)*root 15^4 + (-5:ℂ)*root 15^5 + (-3:ℂ)*root 15^6 + (14:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((29:ℂ) + (25:ℂ)*root 15^1 + (17:ℂ)*root 15^2 + (6:ℂ)*root 15^3 + (-6:ℂ)*root 15^4 + (-17:ℂ)*root 15^5 + (-25:ℂ)*root 15^6 + (-14:ℂ)*root 15^7) * hPhi

lemma hA8 : 1 / (2 - pair (root 15) 8) = (1:ℂ) + (2:ℂ)*root 15^1 + (-1:ℂ)*root 15^3 + (-1:ℂ)*root 15^5 + (1:ℂ)*root 15^6 + (2:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((1:ℂ) + (5:ℂ)*root 15^1 + (5:ℂ)*root 15^2 + (2:ℂ)*root 15^3 + (-2:ℂ)*root 15^4 + (-5:ℂ)*root 15^5 + (-5:ℂ)*root 15^6 + (-2:ℂ)*root 15^7) * hPhi

lemma hB8 : 1 / (pair (root 15) 8) = (-1:ℂ) + (2:ℂ)*root 15^1 + (-2:ℂ)*root 15^2 + (1:ℂ)*root 15^3 + (-1:ℂ)*root 15^5 + (1:ℂ)*root 15^6 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((-1:ℂ) + (-1:ℂ)*root 15^1 + (-1:ℂ)*root 15^2 + (1:ℂ)*root 15^5 + (1:ℂ)*root 15^6) * hPhi

lemma hD8 : 1 / (-2 - pair (root 15) 8) = (-15:ℂ) + (2:ℂ)*root 15^1 + (4:ℂ)*root 15^2 + (-9:ℂ)*root 15^3 + (8:ℂ)*root 15^4 + (-5:ℂ)*root 15^5 + (-3:ℂ)*root 15^6 + (14:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((29:ℂ) + (25:ℂ)*root 15^1 + (17:ℂ)*root 15^2 + (6:ℂ)*root 15^3 + (-6:ℂ)*root 15^4 + (-17:ℂ)*root 15^5 + (-25:ℂ)*root 15^6 + (-14:ℂ)*root 15^7) * hPhi

lemma hA11 : 1 / (2 - pair (root 15) 11) = (1:ℂ) + (-1:ℂ)*root 15^2 + (2:ℂ)*root 15^4 + (-1:ℂ)*root 15^5 + (-1:ℂ)*root 15^6 + (1:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((1:ℂ) + (1:ℂ)*root 15^1 + (-1:ℂ)*root 15^2 + (-2:ℂ)*root 15^3 + (1:ℂ)*root 15^4 + (-1:ℂ)*root 15^6 + (1:ℂ)*root 15^8 + (-1:ℂ)*root 15^10) * hPhi

lemma hB11 : 1 / (pair (root 15) 11) = (-3:ℂ) + (1:ℂ)*root 15^2 + (-2:ℂ)*root 15^3 + (2:ℂ)*root 15^4 + (-1:ℂ)*root 15^5 + (-1:ℂ)*root 15^6 + (3:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((-1:ℂ) + (-1:ℂ)*root 15^1 + (-1:ℂ)*root 15^2 + (-3:ℂ)*root 15^4 + (-2:ℂ)*root 15^5 + (-1:ℂ)*root 15^6 + (1:ℂ)*root 15^8 + (2:ℂ)*root 15^9 + (3:ℂ)*root 15^10) * hPhi

lemma hD11 : 1 / (-2 - pair (root 15) 11) = (-3:ℂ) + (-8:ℂ)*root 15^1 + (-1:ℂ)*root 15^2 + (4:ℂ)*root 15^3 + (2:ℂ)*root 15^4 + (3:ℂ)*root 15^5 + (-5:ℂ)*root 15^6 + (-7:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((5:ℂ) + (21:ℂ)*root 15^1 + (23:ℂ)*root 15^2 + (10:ℂ)*root 15^3 + (-7:ℂ)*root 15^4 + (-12:ℂ)*root 15^5 + (-9:ℂ)*root 15^6 + (9:ℂ)*root 15^8 + (12:ℂ)*root 15^9 + (7:ℂ)*root 15^10) * hPhi

lemma hA13 : 1 / (2 - pair (root 15) 13) = (2:ℂ) + (-2:ℂ)*root 15^1 + (2:ℂ)*root 15^2 + (-1:ℂ)*root 15^3 + (1:ℂ)*root 15^5 + (-1:ℂ)*root 15^6 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((3:ℂ) + (-1:ℂ)*root 15^1 + (1:ℂ)*root 15^2 + (-2:ℂ)*root 15^3 + (-2:ℂ)*root 15^5 + (-1:ℂ)*root 15^7 + (1:ℂ)*root 15^11) * hPhi

lemma hB13 : 1 / (pair (root 15) 13) = (-2:ℂ)*root 15^1 + (1:ℂ)*root 15^3 + (1:ℂ)*root 15^5 + (-1:ℂ)*root 15^6 + (-2:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((-1:ℂ) + (-1:ℂ)*root 15^1 + (-1:ℂ)*root 15^2 + (-2:ℂ)*root 15^3 + (-2:ℂ)*root 15^4 + (2:ℂ)*root 15^6 + (3:ℂ)*root 15^7 + (2:ℂ)*root 15^8 + (-2:ℂ)*root 15^10 + (-3:ℂ)*root 15^11 + (-2:ℂ)*root 15^12) * hPhi

lemma hD13 : 1 / (-2 - pair (root 15) 13) = (-2:ℂ) + (-2:ℂ)*root 15^1 + (6:ℂ)*root 15^2 + (-1:ℂ)*root 15^3 + (-8:ℂ)*root 15^4 + (5:ℂ)*root 15^5 + (3:ℂ)*root 15^6 + (-4:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((3:ℂ) + (7:ℂ)*root 15^1 + (-3:ℂ)*root 15^2 + (-2:ℂ)*root 15^3 + (4:ℂ)*root 15^4 + (2:ℂ)*root 15^5 + (-4:ℂ)*root 15^6 + (-1:ℂ)*root 15^7 + (4:ℂ)*root 15^8 + (-4:ℂ)*root 15^10 + (1:ℂ)*root 15^11 + (4:ℂ)*root 15^12) * hPhi

lemma hA14 : 1 / (2 - pair (root 15) 14) = (4:ℂ) + (-1:ℂ)*root 15^2 + (2:ℂ)*root 15^3 + (-2:ℂ)*root 15^4 + (1:ℂ)*root 15^5 + (1:ℂ)*root 15^6 + (-3:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((7:ℂ) + (3:ℂ)*root 15^1 + (1:ℂ)*root 15^2 + (-1:ℂ)*root 15^3 + (-3:ℂ)*root 15^4 + (-4:ℂ)*root 15^5 + (-4:ℂ)*root 15^6 + (-3:ℂ)*root 15^7 + (-2:ℂ)*root 15^8 + (-1:ℂ)*root 15^9 + (1:ℂ)*root 15^11 + (2:ℂ)*root 15^12 + (3:ℂ)*root 15^13) * hPhi

lemma hB14 : 1 / (pair (root 15) 14) = (1:ℂ)*root 15^2 + (-2:ℂ)*root 15^4 + (1:ℂ)*root 15^5 + (1:ℂ)*root 15^6 + (-1:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((-1:ℂ) + (-1:ℂ)*root 15^1 + (-1:ℂ)*root 15^2 + (1:ℂ)*root 15^3 + (1:ℂ)*root 15^4 + (1:ℂ)*root 15^7 + (-1:ℂ)*root 15^9 + (1:ℂ)*root 15^11 + (-1:ℂ)*root 15^13) * hPhi

lemma hD14 : 1 / (-2 - pair (root 15) 14) = (-4:ℂ) + (8:ℂ)*root 15^1 + (-9:ℂ)*root 15^2 + (6:ℂ)*root 15^3 + (-2:ℂ)*root 15^4 + (-3:ℂ)*root 15^5 + (5:ℂ)*root 15^6 + (-3:ℂ)*root 15^7 := by
  rw [one_div]
  apply inv_eq_of_mul_eq_one_right
  rw [hc]
  simp only [Nat.reduceMod, Nat.reduceSub]
  linear_combination ((7:ℂ) + (-5:ℂ)*root 15^1 + (5:ℂ)*root 15^2 + (-5:ℂ)*root 15^3 + (5:ℂ)*root 15^4 + (-4:ℂ)*root 15^5 + (4:ℂ)*root 15^6 + (-3:ℂ)*root 15^7 + (2:ℂ)*root 15^8 + (-1:ℂ)*root 15^9 + (1:ℂ)*root 15^11 + (-2:ℂ)*root 15^12 + (3:ℂ)*root 15^13) * hPhi

lemma keyB : ∑ q ∈ Ico 1 (2 * 7 + 1), mixedTerm 2 7 2 0 q =
    ∑ q ∈ Ico 1 (2 * 7 + 1), mixedTerm 2 7 8 0 q := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun q _ => by rw [mixed 2 q (by decide), mixed 8 q (by decide)])]
  rw [Finset.sum_Ico_eq_sum_range, show 2 * 7 + 1 - 1 = 13 + 1 from rfl]
  iterate 14 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_zero]
  simp only [Nat.reduceAdd, Nat.reduceMul, zero_add]
  simp only [hA1, hB1, hD1, hA2, hB2, hD2, hA4, hB4, hD4, hA7, hB7, hD7, hA8, hB8, hD8, hA11, hB11, hD11, hA13, hB13, hD13, hA14, hB14, hD14]
  simp only [hc, Nat.reduceMod, Nat.reduceSub]
  linear_combination ((-32:ℂ)*root 15^1 + (16:ℂ)*root 15^2 + (32:ℂ)*root 15^3 + (64:ℂ)*root 15^4 + (32:ℂ)*root 15^5 + (-48:ℂ)*root 15^7 + (-80:ℂ)*root 15^8 + (-64:ℂ)*root 15^9 + (-32:ℂ)*root 15^10 + (32:ℂ)*root 15^11 + (32:ℂ)*root 15^12 + (48:ℂ)*root 15^13) * hPhi

lemma keyAll : apsInvariant 2 7 2 0 = apsInvariant 2 7 8 0 := by
  unfold apsInvariant
  rw [keyB]
  have h28 : ∀ l : ℕ, (-1 : ℂ) ^ (2 * l) = (-1 : ℂ) ^ (8 * l) := fun l => by
    rw [Even.neg_one_pow ⟨l, by ring⟩, Even.neg_one_pow ⟨4 * l, by ring⟩]
  simp only [h28]

end OMA.D_arxiv_2504_21204

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_21204.main) := by
  intro h
  have := h 2 7 0 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) OMA.D_arxiv_2504_21204.keyAll
  norm_num at this
