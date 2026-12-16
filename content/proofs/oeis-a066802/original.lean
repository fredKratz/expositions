import OMAStatements.S_oeis_a066802
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open PowerSeries

namespace A066802Catalan
variable (K : Type*) [Field K] [CharZero K]
abbrev PS := PowerSeries K

noncomputable def cat : PS K := (PowerSeries.map (Nat.castRingHom K)) catalanSeries

@[simp] theorem cat_coeff (n : ℕ) : coeff n (cat K) = (catalan n : K) := by
  simp [cat]

theorem cat_eq : cat K ^ 2 * X + 1 = cat K := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom K)) catalanSeries_sq_mul_X_add_one
  simpa [cat] using h

theorem cat_derivative_eq : cat K ^ 2 + 2 * X * cat K * derivative K (cat K) = derivative K (cat K) := by
  have h := congrArg (derivative K) (cat_eq K)
  simp only [map_add, derivative_one, add_zero] at h
  rw [Derivation.leibniz, derivative_pow, derivative_X] at h
  simp only [Nat.cast_ofNat, pow_one, mul_one] at h
  convert h using 1 <;> ring

theorem log_derivative_identity :
    cat K * (cat K + X * derivative K (cat K) - 1) = 2 * X * derivative K (cat K) := by
  have h := cat_eq K
  have hd := cat_derivative_eq K
  linear_combination X * cat K * hd - (cat K + 2 * X * derivative K (cat K)) * h

theorem central_coeff (n : ℕ) :
    coeff n (cat K + X * derivative K (cat K)) = (Nat.centralBinom n : K) := by
  cases n with
  | zero =>
    have hz := cat_coeff K 0
    rw [coeff_zero_eq_constantCoeff_apply] at hz
    simp only [catalan_zero, Nat.cast_one] at hz
    simp [hz]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_derivative, cat_coeff]
    have h := congrArg (fun m : ℕ => (m : K)) (succ_mul_catalan_eq_centralBinom (n+1))
    push_cast at h
    rw [← h]
    ring
theorem log_derivative_coeff (V : PS K) (h : cat K * V = 1) (n : ℕ) :
    coeff (n+1) (2 * X * V * derivative K (cat K)) = (Nat.centralBinom (n+1) : K) := by
  have he : 2 * X * V * derivative K (cat K) = cat K + X * derivative K (cat K) - 1 := by
    calc
      _ = V * (2 * X * derivative K (cat K)) := by ring
      _ = V * (cat K * (cat K + X * derivative K (cat K) - 1)) := by rw [log_derivative_identity K]
      _ = _ := by rw [← mul_assoc, mul_comm V (cat K), h, one_mul]
  rw [he, map_sub, central_coeff K, coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero]

end A066802Catalan

open PowerSeries

namespace A066802Cyclic

variable {K : Type*} [Field K]

theorem exists_expand_of_rescale_invariant {z : K} {p : ℕ} (hp : p ≠ 0)
    (hz : IsPrimitiveRoot z p) (F : PowerSeries K) (hF : rescale z F = F) :
    ∃ f : PowerSeries K, expand p hp f = F := by
  refine ⟨mk (fun n => coeff (p * n) F), ?_⟩
  ext n
  by_cases hn : p ∣ n
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_expand_mul, coeff_mk]
  · rw [coeff_expand_of_not_dvd p hp _ hn]
    have hc := congrArg (fun f : PowerSeries K => coeff n f) hF
    rw [coeff_rescale] at hc
    have hz' : z ^ n ≠ 1 := mt ((hz.pow_eq_one_iff_dvd n).mp) hn
    by_contra hne
    exact hz' (mul_right_cancel₀ (Ne.symm hne) (hc.trans (one_mul _).symm))

noncomputable def euler (F : PowerSeries K) : PowerSeries K :=
  X * derivative K F

theorem coeff_euler (F : PowerSeries K) (n : ℕ) :
    coeff n (euler F) = (n : K) * coeff n F := by
  cases n with
  | zero =>
    change coeff 0 (X * derivative K F) = _
    rw [show (coeff (R := K) 0 : PowerSeries K → K) = constantCoeff from
      coeff_zero_eq_constantCoeff]
    simp
  | succ n =>
    rw [euler, coeff_succ_X_mul, coeff_derivative, mul_comm]
    push_cast
    rfl

theorem euler_rescale (z : K) (F : PowerSeries K) :
    euler (rescale z F) = rescale z (euler F) := by
  ext n
  rw [coeff_euler, coeff_rescale, coeff_rescale, coeff_euler]
  ring

theorem euler_expand (p : ℕ) (hp : p ≠ 0) (F : PowerSeries K) :
    euler (expand p hp F) = C (p : K) * expand p hp (euler F) := by
  ext n
  rw [coeff_euler, coeff_C_mul]
  by_cases hn : p ∣ n
  · obtain ⟨k, rfl⟩ := hn
    rw [coeff_expand_mul, coeff_expand_mul, coeff_euler, Nat.cast_mul, mul_assoc]
  · rw [coeff_expand_of_not_dvd p hp _ hn, coeff_expand_of_not_dvd p hp _ hn, mul_zero, mul_zero]

noncomputable def formalLogDerivative (F V : PowerSeries K) : PowerSeries K := V * euler F

theorem logDeriv_expand (p : ℕ) (hp : p ≠ 0) (F V : PowerSeries K) :
    formalLogDerivative (expand p hp F) (expand p hp V) = C (p : K) * expand p hp (formalLogDerivative F V) := by
  unfold formalLogDerivative
  rw [euler_expand, map_mul]
  ring

theorem logDeriv_rescale (z : K) (F V : PowerSeries K) :
    formalLogDerivative (rescale z F) (rescale z V) = rescale z (formalLogDerivative F V) := by
  rw [formalLogDerivative, euler_rescale, ← map_mul]
  rfl

theorem logDeriv_mul (F V G W : PowerSeries K) (hf : F * V = 1) (hg : G * W = 1) :
    formalLogDerivative (F * G) (V * W) = formalLogDerivative F V + formalLogDerivative G W := by
  simp only [formalLogDerivative, euler, Derivation.leibniz, smul_eq_mul]
  calc
    _ = (G * W) * (V * (X * derivative K F)) +
          (F * V) * (W * (X * derivative K G)) := by ring
    _ = _ := by rw [hf, hg, one_mul, one_mul]

theorem coeff_logDeriv_triple {z : K} (hz : IsPrimitiveRoot z 3)
    (F V : PowerSeries K) (hf : F * V = 1) (m : ℕ) :
    coeff (3 * m) (formalLogDerivative (F * rescale z F * rescale (z^2) F)
      (V * rescale z V * rescale (z^2) V)) = 3 * coeff (3*m) (formalLogDerivative F V) := by
  have hres (a : K) : rescale a F * rescale a V = 1 := by rw [← map_mul, hf, map_one]
  have hprod : F * rescale z F * (V * rescale z V) = 1 := by
    rw [show F * rescale z F * (V * rescale z V) =
      (F * V) * (rescale z F * rescale z V) by ring, hf, hres z, mul_one]
  rw [logDeriv_mul _ _ _ _ hprod (hres (z^2)), logDeriv_mul _ _ _ _ hf (hres z),
    logDeriv_rescale, logDeriv_rescale, map_add, map_add, coeff_rescale, coeff_rescale]
  rw [(hz.pow_eq_one_iff_dvd _).mpr (dvd_mul_right 3 m), ← pow_mul,
    show 2 * (3 * m) = 3 * (2 * m) by omega,
    (hz.pow_eq_one_iff_dvd _).mpr (dvd_mul_right 3 (2*m))]
  ring

end A066802Cyclic

open PowerSeries A066802Cyclic A066802Catalan
namespace A066802Product
variable {K : Type*} [Field K] [CharZero K]

private theorem cat_const : constantCoeff (cat K) = 1 := by
  have h := cat_coeff K 0
  rw [coeff_zero_eq_constantCoeff_apply] at h
  simpa using h

private theorem triple_invariant (z : K) (hz : IsPrimitiveRoot z 3) (F : PowerSeries K) :
    rescale z (F * rescale z F * rescale (z^2) F) = F * rescale z F * rescale (z^2) F := by
  have hz3 : z ^ 3 = 1 := hz.pow_eq_one
  rw [map_mul, map_mul, rescale_rescale, rescale_rescale]
  have hz2 : z * z = z ^ 2 := by ring
  have hz21 : z ^ 2 * z = 1 := by rw [← pow_succ, hz3]
  rw [hz2, hz21, rescale_one]
  simp only [RingHom.id_apply]
  ring

theorem exists_catalan_product (z : K) (hz : IsPrimitiveRoot z 3) :
    ∃ H V : PowerSeries K,
      expand 3 (by decide) H = cat K * rescale z (cat K) * rescale (z^2) (cat K) ∧
      H * V = 1 ∧
      ∀ n : ℕ, 2 * coeff n (V * derivative K H) =
        (Nat.centralBinom (3*(n+1)) : K) := by
  let F := cat K
  let U := F⁻¹
  have hf : F * U = 1 := PowerSeries.mul_inv_cancel F (by simpa [F, cat_const])
  let P := F * rescale z F * rescale (z^2) F
  let W := U * rescale z U * rescale (z^2) U
  have hw : P * W = 1 := by
    dsimp [P, W]
    rw [show F * rescale z F * rescale (z^2) F * (U * rescale z U * rescale (z^2) U) =
      (F * U) * (rescale z F * rescale z U) * (rescale (z^2) F * rescale (z^2) U) by ring,
      ← map_mul, ← map_mul, hf, map_one, map_one, one_mul, one_mul]
  obtain ⟨H, hH⟩ := exists_expand_of_rescale_invariant (by decide : 3 ≠ 0) hz P
    (triple_invariant z hz F)
  have hH0 : constantCoeff H = 1 := by
    have hc := congrArg (constantCoeff (R := K)) hH
    simp only [constantCoeff_expand] at hc
    have hres (a : K) : constantCoeff (rescale a F) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply]
      exact cat_const
    simpa [P, F, cat_const, hres] using hc
  let V := H⁻¹
  have hHV : H * V = 1 := PowerSeries.mul_inv_cancel H (by simpa [hH0])
  have heV : expand 3 (by decide) V = W := by
    have hPW : P * (expand 3 (by decide) V) = 1 := by
      rw [← hH, ← map_mul, hHV, map_one]
    calc
      _ = (P * W) * expand 3 (by decide) V := by rw [hw, one_mul]
      _ = W * (P * expand 3 (by decide) V) := by ring
      _ = _ := by rw [hPW, mul_one]
  refine ⟨H, V, ?_, hHV, ?_⟩
  · exact hH
  · intro n
    have hc := coeff_logDeriv_triple hz F U hf (n+1)
    change coeff (3*(n+1)) (formalLogDerivative P W) = 3 * coeff (3*(n+1)) (formalLogDerivative F U) at hc
    rw [← hH, ← heV, logDeriv_expand, coeff_C_mul, coeff_expand_mul] at hc
    have h3 : (3 : K) ≠ 0 := by norm_num
    have he : coeff (n+1) (formalLogDerivative H V) = coeff (3*(n+1)) (formalLogDerivative F U) :=
      mul_left_cancel₀ h3 hc
    have hfcoeff := log_derivative_coeff K U hf (3*n+2)
    have heul (Q T : PowerSeries K) : formalLogDerivative Q T = X * (T * derivative K Q) := by
      simp only [formalLogDerivative, euler]
      ring
    rw [heul, coeff_succ_X_mul] at he
    rw [heul] at he
    have hn : 3 * (n+1) = (3*n+2)+1 := by omega
    rw [hn, coeff_succ_X_mul] at he
    rw [show 2 * X * U * derivative K F = X * (C (2 : K) * (U * derivative K F)) by rw [map_ofNat]; ring,
      coeff_succ_X_mul, coeff_C_mul] at hfcoeff
    rw [he, hn]
    exact hfcoeff
end A066802Product

open Finset PowerSeries
open scoped BigOperators

namespace A066802Change
variable {K : Type*} [Field K] [CharZero K]

private theorem derivative_inverse_pow (U V : PowerSeries K) (h : U * V = 1) (d : ℕ) :
    derivative K (V ^ (d + 1)) =
      -(C (d + 1 : K) * (V ^ (d + 1) * V * derivative K U)) := by
  have dv : derivative K V = -(V ^ 2 * derivative K U) := by
    have hh := (derivative K).leibniz_of_mul_eq_one (show V * U = 1 by rwa [mul_comm])
    simpa [smul_eq_mul] using hh
  rw [Derivation.leibniz_pow, dv]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  rw [map_add, map_natCast, map_one]
  simp only [pow_succ]
  push_cast
  ring

private theorem derivative_cancellation (U V : PowerSeries K) (h : U * V = 1) (d : ℕ) :
    coeff (d + 1) (V ^ (d + 1) * (1 + X * V * derivative K U)) = 0 := by
  have he := congrArg (fun f : PowerSeries K => coeff d f) (derivative_inverse_pow U V h d)
  simp only [coeff_derivative, map_neg, coeff_C_mul] at he
  have hd : (d + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hh : coeff (d + 1) (V ^ (d + 1)) +
      coeff d (V ^ (d + 1) * V * derivative K U) = 0 := by
    apply (mul_left_cancel₀ hd)
    linear_combination he
  rw [show V ^ (d + 1) * (1 + X * V * derivative K U) =
      V ^ (d + 1) + X * (V ^ (d + 1) * V * derivative K U) by ring]
  rw [map_add, coeff_succ_X_mul, hh]

private theorem monomial_coefficient (U V : PowerSeries K) (h : U * V = 1) (a : K) (k n : ℕ) :
    coeff n (C a * (X * U) ^ k * V ^ n * (1 + X * V * derivative K U)) =
      coeff n (C a * X ^ k) := by
  by_cases hkn : k ≤ n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    rw [pow_add, mul_pow]
    have huv : U ^ k * V ^ k = 1 := by rw [← mul_pow, h, one_pow]
    rw [show C a * (X ^ k * U ^ k) * (V ^ k * V ^ d) * (1 + X * V * derivative K U) =
      X ^ k * (C a * (V ^ d * (1 + X * V * derivative K U))) * (U ^ k * V ^ k) by ring,
      huv, mul_one, add_comm k d, coeff_X_pow_mul, coeff_C_mul, coeff_C_mul_X_pow]
    cases d with
    | zero =>
      simp [coeff_zero_eq_constantCoeff]
    | succ d =>
      rw [derivative_cancellation U V h, mul_zero, if_neg (by omega)]
  · rw [mul_pow,
      show C a * (X ^ k * U ^ k) * V ^ n * (1 + X * V * derivative K U) =
        X ^ k * (C a * U ^ k * V ^ n * (1 + X * V * derivative K U)) by ring,
      coeff_X_pow_mul', if_neg (by omega), coeff_C_mul_X_pow, if_neg (by omega)]

theorem coefficient_change (F U V : PowerSeries K) (h : U * V = 1) (n : ℕ) :
    coeff n (F.subst (X * U) * V ^ n * (1 + X * V * derivative K U)) = coeff n F := by
  have hs : HasSubst (X * U) := HasSubst.of_constantCoeff_zero
    (show constantCoeff (X * U) = 0 by rw [map_mul, constantCoeff_X, zero_mul])
  let Ftail : PowerSeries K := mk fun i => coeff (i + (n + 1)) F
  have dec : F = X ^ (n + 1) * Ftail + (F.trunc (n+1) : PowerSeries K) :=
    eq_X_pow_mul_shift_add_trunc (n + 1) F
  have hfin : (F.trunc (n+1) : PowerSeries K) =
      ∑ k ∈ range (n+1), C (coeff k F) * X ^ k := by
    rw [trunc_apply, Nat.Ico_zero_eq_range]
    change Polynomial.coeToPowerSeries.ringHom
      (∑ k ∈ range (n+1), Polynomial.monomial k (coeff k F)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro k _
    change ((Polynomial.monomial k (coeff k F) : Polynomial K) : PowerSeries K) = _
    rw [Polynomial.coe_monomial, monomial_eq_C_mul_X_pow]
  conv_lhs => rw [dec]
  rw [subst_add hs, subst_mul hs, subst_pow hs, subst_X hs]
  rw [show (X * U) ^ (n + 1) * Ftail.subst (X * U) =
    X ^ (n + 1) * (U ^ (n + 1) * Ftail.subst (X * U)) by rw [mul_pow, mul_assoc]]
  rw [add_mul, add_mul, map_add]
  rw [mul_assoc (X ^ (n+1)), mul_assoc (X ^ (n+1)), coeff_X_pow_mul', if_neg (by omega), zero_add]
  rw [hfin, ← coe_substAlgHom hs, map_sum, sum_mul, sum_mul, map_sum]
  have hterm (k : ℕ) :
      coeff n (substAlgHom hs (C (coeff k F) * X ^ k) * V ^ n *
          (1 + X * V * derivative K U)) = coeff n (C (coeff k F) * X ^ k) := by
    rw [map_mul (substAlgHom hs), map_pow (substAlgHom hs), substAlgHom_X]
    have hc : substAlgHom hs (C (coeff k F)) = C (coeff k F) := by
      rw [coe_substAlgHom]
      exact subst_C _
    rw [hc]
    exact monomial_coefficient U V h (coeff k F) k n
  rw [sum_congr rfl (fun k _ => hterm k)]
  rw [← map_sum, ← hfin, Polynomial.coeff_coe, coeff_trunc, if_pos (by omega)]

theorem diagonal_of_subst (G H V : PowerSeries K) (h : H * V = 1)
    (hg : G.subst (X * H ^ 2) = H) (n : ℕ) :
    coeff (n + 1) (G ^ (2 * (n + 1))) =
      2 * coeff n (V * derivative K H) := by
  have hs : HasSubst (X * H ^ 2) := HasSubst.of_constantCoeff_zero
    (show constantCoeff (X * H ^ 2) = 0 by rw [map_mul, constantCoeff_X, zero_mul])
  have huv : H ^ 2 * V ^ 2 = 1 := by rw [← mul_pow, h, one_pow]
  have hc := coefficient_change (G ^ (2 * (n + 1))) (H ^ 2) (V ^ 2) huv (n + 1)
  rw [subst_pow hs, hg, pow_mul, ← mul_pow, huv, one_pow, one_mul] at hc
  have hd : derivative K (H ^ 2) = H * derivative K H + H * derivative K H := by
    rw [pow_two, Derivation.leibniz]
    rfl
  have hvd : 1 + X * V ^ 2 * derivative K (H ^ 2) =
      1 + X * (C 2 * (V * derivative K H)) := by
    rw [hd, show X * V ^ 2 * (H * derivative K H + H * derivative K H) =
      X * ((1 + 1) * (H * V) * (V * derivative K H)) by ring, h, mul_one, map_ofNat]
    norm_num
  rw [hvd, map_add, coeff_one, if_neg (Nat.succ_ne_zero n), zero_add, coeff_succ_X_mul,
    coeff_C_mul] at hc
  exact hc.symm

end A066802Change

namespace A066802Cubic

variable {R : Type*} [CommRing R]

def quad (x g : R) : R :=
  x * g ^ 2 - (1 + x) * (1 - 6 * x + x ^ 2) * g + (1 + x) ^ 4

theorem product_quad (u v w x g : R)
    (h₁ : u*(1-u) + v*(1-v) + w*(1-w) = 0)
    (h₂ : u*(1-u)* (v*(1-v)) + u*(1-u)* (w*(1-w)) +
      v*(1-v)* (w*(1-w)) = 0)
    (hg : (1-u)*(1-v)*(1-w) * g = 1)
    (hx : u*v*w = x * ((1-u)*(1-v)*(1-w))) :
    2 * quad x g = 0 := by
  let A := u + v + w
  let B := u*v + u*w + v*w
  let p := (1-u)*(1-v)*(1-w)
  let q := u*v*w
  have b : 2*B - A^2 + A = 0 := by
    dsimp [A, B]
    linear_combination h₁
  have r : B*p + (3-2*A+B)*q = 0 := by
    dsimp [A, B, p, q]
    linear_combination h₂
  have s : p+q+3*A-2*A^2+3*B-1 = 0 := by
    dsimp [p, q, A, B]
    dsimp [A, B] at b
    linear_combination 2*b
  have t : p*g-1 = 0 := sub_eq_zero.mpr hg
  have d : q-x*p = 0 := sub_eq_zero.mpr hx
  have f : (1+x)*A^2-(1+5*x)*A+6*x = 0 := by
    linear_combination 2*g*r-(1+x)*b-(2*B+(6-4*A+2*B)*x)*t-(6-4*A+2*B)*g*d
  have h : g*(1-A)*(2-A)-2*(1+x) = 0 := by
    linear_combination -2*g*s+3*g*b+2*(1+x)*t+2*g*d
  unfold quad
  linear_combination g*(A*g*x-A*g-g*x+2*g+x^2+2*x+1)*f -
    (A*g*x^2-A*g-3*g*x^2+5*g*x+x^3+3*x^2+3*x+1)*h

end A066802Cubic

open PowerSeries

namespace A066802Cubic

variable {K : Type*} [Field K] [CharZero K]

theorem catalan_triple_quad {z : K} (hz : IsPrimitiveRoot z 3) (F : PowerSeries K)
    (hcat : F ^ 2 * X + 1 = F) :
    let H := F * rescale z F * rescale (z ^ 2) F
    quad (X ^ 3 * H ^ 2) H = 0 := by
  dsimp
  let H := F * rescale z F * rescale (z ^ 2) F
  change quad (X ^ 3 * H ^ 2) H = 0
  let U := X * F
  let V := rescale z U
  let W := rescale (z ^ 2) U
  have hu : U * (1 - U) = X := by dsimp [U]; linear_combination -X * hcat
  have hv : V * (1 - V) = C z * X := by
    simpa only [V, map_mul, map_sub, map_one, rescale_X] using congrArg (rescale z) hu
  have hw : W * (1 - W) = C (z ^ 2) * X := by
    simpa only [W, map_mul, map_sub, map_one, rescale_X] using congrArg (rescale (z^2)) hu
  have hne : z - 1 ≠ 0 := by
    intro h
    have hdiv : 3 ∣ 1 := (hz.pow_eq_one_iff_dvd 1).mp (by rw [pow_one, sub_eq_zero.mp h])
    omega
  have hsum : 1 + z + z^2 = 0 := by
    apply (mul_eq_zero.mp (show (z - 1) * (1 + z + z^2) = 0 by linear_combination hz.pow_eq_one)).resolve_left hne
  have hsum' : (1 : PowerSeries K) + C z + C (z ^ 2) = 0 := by
    simpa using congrArg (C (R := K)) hsum
  have hzprod : C z * C (z ^ 2) = 1 := by
    rw [← map_mul, ← pow_succ', hz.pow_eq_one, map_one]
  have hc : (1 - U) * F = 1 := by dsimp [U]; linear_combination -hcat
  have hcV : (1 - V) * rescale z F = 1 := by
    simpa only [V, map_mul, map_sub, map_one] using congrArg (rescale z) hc
  have hcW : (1 - W) * rescale (z^2) F = 1 := by
    simpa only [W, map_mul, map_sub, map_one] using congrArg (rescale (z^2)) hc
  have hcomplement : (1-U)*(1-V)*(1-W)*H = 1 := by
    rw [show (1-U)*(1-V)*(1-W)*H =
      ((1-U)*F)*((1-V)*rescale z F)*((1-W)*rescale (z^2) F) by unfold H; ring,
      hc, hcV, hcW, mul_one, mul_one]
  have hproduct : U*V*W = X^3*H := by
    simp only [U, V, W, rescale_X, map_mul]
    rw [show X * F * (C z * X * rescale z F) * (C (z^2) * X * rescale (z^2) F) =
      C z * C (z^2) * (X^3 * H) by unfold H; ring, hzprod, one_mul]
  have hq := product_quad U V W (X^3 * H^2) H ?_ ?_ hcomplement ?_
  · have htwo : (2 : PowerSeries K) ≠ 0 := by
      intro he
      have hl := congrArg (constantCoeff (R := K)) he
      simp only [map_ofNat, map_zero] at hl
      exact (by norm_num : (2 : K) ≠ 0) hl
    exact (mul_eq_zero.mp hq).resolve_left htwo
  · rw [hu, hv, hw]
    linear_combination X * hsum'
  · rw [hu, hv, hw]
    linear_combination X^2 * hsum' + X^2 * congrArg (fun f : PowerSeries K => f - 1) hzprod
  · rw [hproduct, show X^3 * H^2 * ((1-U)*(1-V)*(1-W)) =
      X^3 * H * ((1-U)*(1-V)*(1-W)*H) by ring, hcomplement, mul_one]

theorem quad_unique (s G H : PowerSeries K) (hs : constantCoeff s = 0)
    (hg : quad s G = 0) (hh : quad s H = 0) : G = H := by
  have diff : (G - H) * (s * (G + H) - (1+s)*(1-6*s+s^2)) = 0 := by
    unfold quad at hg hh
    linear_combination hg - hh
  have hn : s * (G + H) - (1+s)*(1-6*s+s^2) ≠ 0 := by
    intro he
    have h := congrArg (constantCoeff (R := K)) he
    simp [hs] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right hn)

theorem compat {z : K} (hz : IsPrimitiveRoot z 3) (F G H : PowerSeries K)
    (hcat : F ^ 2 * X + 1 = F) (hq : quad X G = 0)
    (hH : expand 3 (by decide) H = F * rescale z F * rescale (z^2) F) :
    G.subst (X*H^2) = H := by
  let E := expand 3 (by decide) (R := K)
  have hs : constantCoeff (X*H^2) = 0 := by simp
  let sub := substAlgHom (R := K) (HasSubst.of_constantCoeff_zero hs)
  have hm := congrArg sub hq
  have hsubX : sub X = X*H^2 := substAlgHom_X _
  have hsubG : sub G = G.subst (X*H^2) := congrFun (coe_substAlgHom _) G
  simp only [quad, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, map_zero, hsubX,
    hsubG] at hm
  have hg' : quad (X*H^2) (G.subst (X*H^2)) = 0 := hm
  have hQbig := catalan_triple_quad hz F hcat
  rw [← hH] at hQbig
  have heq : E (quad (X*H^2) H) = 0 := by
    simpa only [E, quad, map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, expand_X] using hQbig
  have hQsmall : quad (X*H^2) H = 0 := by
    ext n
    have h := congrArg (fun f : PowerSeries K => coeff (3*n) f) heq
    simpa only [E, coeff_expand_mul, map_zero] using h
  exact quad_unique (X*H^2) _ _ hs hg' hQsmall

end A066802Cubic

open PowerSeries
namespace A066802Cubic

theorem quad_of_square (G : PowerSeries ℚ)
    (h : (2 * X * G - (1 + X) * (1 - 6 * X + X ^ 2)) ^ 2 =
      (X ^ 2 - 1) ^ 2 * (1 - 14 * X + X ^ 2)) : quad X G = 0 := by
  have hx : (4 : PowerSeries ℚ) * X * quad X G = 0 := by
    calc
      _ = (2 * X * G - (1 + X) * (1 - 6 * X + X ^ 2)) ^ 2 -
          (X ^ 2 - 1) ^ 2 * (1 - 14 * X + X ^ 2) := by unfold quad; ring
      _ = 0 := sub_eq_zero.mpr h
  have h4 : (4 : PowerSeries ℚ) ≠ 0 := by
    intro he
    have hl := congrArg (constantCoeff (R := ℚ)) he
    simp only [map_ofNat, map_zero] at hl
    norm_num at hl
  have hn : (4 : PowerSeries ℚ) * X ≠ 0 := mul_ne_zero h4 X_ne_zero
  exact (mul_eq_zero.mp hx).resolve_left hn

theorem diagonal_transfer {K : Type*} [Field K] [CharZero K] {z : K}
    (hz : IsPrimitiveRoot z 3) (F H V : PowerSeries K) (G : PowerSeries ℚ)
    (hcat : F ^ 2 * X + 1 = F) (hq : quad X G = 0)
    (hH : expand 3 (by decide) H = F * rescale z F * rescale (z^2) F)
    (hV : H * V = 1)
    (hc : ∀ n : ℕ, 2 * coeff n (V * derivative K H) =
      (((6 * (n + 1)).choose (3 * (n + 1)) : ℕ) : K))
    (n : ℕ) : coeff n (G ^ (2 * n)) = ((6 * n).choose (3 * n) : ℚ) := by
  cases n with
  | zero => simp
  | succ n =>
    let f := algebraMap ℚ K
    let G' := G.map f
    have hg' : quad X G' = 0 := by
      have hh := congrArg (PowerSeries.map f) hq
      simpa only [quad, G', map_mul, map_pow, map_add, map_sub, map_zero, map_one, map_ofNat,
        PowerSeries.map_X] using hh
    have hcompat := compat hz F G' H hcat hg' hH
    have hcoeff := (A066802Change.diagonal_of_subst G' H V hV hcompat n).trans (hc n)
    apply f.injective
    rw [map_natCast]
    simpa only [G', ← map_pow, PowerSeries.coeff_map, Nat.succ_eq_add_one] using hcoeff

end A066802Cubic

theorem OMA.solution : type_of% @OMA.S_oeis_a066802.main := by
  intro G h n
  let K := ℂ
  let z : K := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))
  have hz : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  obtain ⟨H, V, hH, hV, hc⟩ := A066802Product.exists_catalan_product z hz
  have hc' : ∀ j : ℕ, 2 * coeff j (V * derivative K H) =
      (((6 * (j + 1)).choose (3 * (j + 1)) : ℕ) : K) := by
    intro j
    simpa only [Nat.centralBinom, ← Nat.mul_assoc] using hc j
  exact A066802Cubic.diagonal_transfer hz (A066802Catalan.cat K) H V G
    (A066802Catalan.cat_eq K) (A066802Cubic.quad_of_square G h) hH hV hc' n
