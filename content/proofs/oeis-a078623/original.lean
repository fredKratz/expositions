import OMAStatements.S_oeis_a078623
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib

namespace BracketBala

open PowerSeries Finset OMA.S_oeis_a078623

private def ab (n : ℕ) := (abPairs (n+1)).getLastD (0,0)

private lemma abLen (n : ℕ) : (abPairs n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [abPairs,ih]

private lemma abPrefix (n j : ℕ) (h : j<n) :
    (abPairs n).getD j (0,0) = ab j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h' : j<n
    · rw [abPairs]
      simpa only [List.getD, List.getElem?_append_left (show j<(abPairs n).length by rwa [abLen])] using ih h'
    · have hj : j=n := by omega
      subst j
      simp [ab,abPairs,List.getD,abLen]

private lemma abZero : ab 0 = (1,1) := by rfl
private lemma abOne : ab 1 = (0,1) := by rfl

private lemma sumList (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,sum_range_succ]

private lemma abRec (n : ℕ) :
    ab (n+2) =
      ((∑ k ∈ range (n+1), (ab k).1*((ab (n-k)).1+(ab (n-k)).2)),
       (ab (n+1)).2+ ∑ k ∈ range (n+1), (ab k).2*((ab (n-k)).1+(ab (n-k)).2)) := by
  change (abPairs (n+2+1)).getLastD (0,0) = _
  rw [abPairs]
  simp [sumList]
  have get (i : ℕ) (hi : i<n+2) : (abPairs (n+2))[i]?.getD (0,0)=ab i :=
    abPrefix (n+2) i hi
  rw [get (n+1) (by omega)]
  constructor
  · apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [get k (by omega),get (n-k) (by omega)]
  · congr 1
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [get k (by omega),get (n-k) (by omega)]

private noncomputable def AA : PowerSeries ℚ := PowerSeries.mk fun n => ((ab n).1:ℚ)
private noncomputable def BB : PowerSeries ℚ := PowerSeries.mk fun n => ((ab n).2:ℚ)

private lemma eqA : AA = 1+X*(X*(AA*(AA+BB))) := by
  ext n
  match n with
  | 0 => simp [AA,coeff_zero_eq_constantCoeff_apply,abZero]
  | 1 => simp [AA,coeff_succ_X_mul,abOne]
  | n+2 =>
    rw [map_add,coeff_one,if_neg (by omega),zero_add,coeff_succ_X_mul,coeff_succ_X_mul]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [AA,BB,coeff_mk,map_add]
    rw [abRec]
    push_cast
    rfl

private lemma eqB : BB = 1+X*BB+X*(X*(BB*(AA+BB))) := by
  ext n
  match n with
  | 0 => simp [BB,coeff_zero_eq_constantCoeff_apply,abZero]
  | 1 => simp [BB,coeff_succ_X_mul,abOne,abZero]
  | n+2 =>
    rw [map_add,map_add,coeff_one,if_neg (by omega),zero_add,coeff_succ_X_mul,
      coeff_succ_X_mul,coeff_succ_X_mul]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [AA,BB,coeff_mk,map_add]
    rw [abRec]
    push_cast
    rfl

private noncomputable abbrev UU : PowerSeries ℚ := X*AA

private lemma UUzero : constantCoeff UU=0 := by simp [UU]

private lemma UUeq : UU=X*(-UU*(1-UU)+(1-UU)⁻¹) := by
  have hac : AA*(1-X^2*(AA+BB))=1 := by linear_combination eqA
  have hbc : BB*(1-X-X^2*(AA+BB))=1 := by linear_combination eqB
  have hab : BB*(1-UU)=AA := by
    dsimp [UU]
    linear_combination AA*hbc-BB*hac
  have hi := PowerSeries.mul_inv_cancel (1-UU) (by simp [UUzero])
  have hpoly : (AA + UU*(1-UU))*(1-UU) = 1 := by
    dsimp [UU] at *
    linear_combination (1-X*AA)*hac + X^2*AA*hab
  calc
    UU = X*AA := rfl
    _ = X*(-UU*(1-UU)+(1-UU)⁻¹) := by
      linear_combination X*(1-UU)⁻¹*hpoly - X*(AA+UU*(1-UU))*hi

end BracketBala

namespace BracketBala
open PowerSeries Finset
abbrev PS := PowerSeries ℚ

lemma ext_eq_ring (m : ℤ) (r : ℕ) :
    OMA.S_oeis_a078623.extChoose m r = Ring.choose m r := by
  cases m with
  | ofNat n => simp [OMA.S_oeis_a078623.extChoose, Ring.choose_natCast]
  | negSucc n =>
    unfold OMA.S_oeis_a078623.extChoose
    rw [dif_neg (show ¬ (0 : ℤ) ≤ Int.negSucc n by omega)]
    simp only [Int.natAbs_negSucc]
    have h : Int.negSucc n = -((n+1 : ℕ) : ℤ) := by omega
    rw [h, Ring.choose_neg]
    have ha : ((n+1 : ℕ) : ℤ) + (r : ℤ) - 1 = ((n+r : ℕ) : ℤ) := by push_cast; ring
    rw [ha, Ring.choose_natCast]
    have hr : r + n.succ - 1 = n + r := by omega
    rw [hr]
    simp [Units.smul_def, Int.coe_negOnePow_natCast]

lemma binomial_pow (a : ℤ) (k : ℕ) :
    (binomialSeries ℚ a : PS) ^ k = binomialSeries ℚ ((k : ℤ) * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← binomialSeries_add]
    congr 1
    push_cast
    ring

lemma coeff_term (n x : ℕ) (hx : x < n) :
    coeff (n-1) ((X * (1+X)) ^ x * binomialSeries ℚ (-1 : ℤ) ^ (n-x) *
      (Nat.choose n x : PS)) =
      (Nat.choose n x : ℚ) * ((Ring.choose (2*(x : ℤ)-n) (n-1-x) : ℤ) : ℚ) := by
  have hpoly : ((X * (1+X)) ^ x * binomialSeries ℚ (-1 : ℤ) ^ (n-x) : PS) =
      X ^ x * binomialSeries ℚ (2*(x : ℤ)-n) := by
    rw [mul_pow, ← binomialSeries_nat (R := ℤ) (A := ℚ) x, binomial_pow,
      mul_assoc, ← binomialSeries_add]
    congr 2
    have hxn : ((n - x : ℕ) : ℤ) = (n : ℤ) - x := by
      have he : n - x + x = n := Nat.sub_add_cancel (by omega)
      omega
    rw [hxn]
    ring
  rw [hpoly]
  have hncast : (Nat.choose n x : PS) = C (Nat.choose n x : ℚ) := by simp
  rw [hncast, coeff_mul_C, coeff_X_pow_mul', if_pos (by omega)]
  simp [mul_comm]

lemma coef_H (n : ℕ) (hn : 1 ≤ n) :
    coeff (n-1) ((X * (1+X) + binomialSeries ℚ (-1 : ℤ)) ^ n : PS) =
      ((OMA.S_oeis_a078623.balaSum n : ℤ) : ℚ) := by
  rw [add_pow, map_sum, Finset.sum_range_succ]
  have hz : coeff (n-1) ((X * (1+X)) ^ n * binomialSeries ℚ (-1 : ℤ) ^ (n-n) *
      (Nat.choose n n : PS)) = 0 := by
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    rw [mul_pow, coeff_X_pow_mul', if_neg (by omega)]
  rw [hz, add_zero]
  have hsum : (∑ x ∈ Finset.range n,
      coeff (n-1) ((X * (1+X)) ^ x * binomialSeries ℚ (-1 : ℤ) ^ (n-x) *
        (Nat.choose n x : PS))) =
      ∑ x ∈ Finset.range n, (Nat.choose n x : ℚ) *
        ((Ring.choose (2*(x : ℤ)-n) (n-1-x) : ℤ) : ℚ) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact coeff_term n x (Finset.mem_range.mp hx)
  rw [hsum]
  unfold OMA.S_oeis_a078623.balaSum
  push_cast
  rw [← Finset.sum_range_reflect _ n]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < n := Finset.mem_range.mp hi
  have he1 : n - (n-1-i) = i+1 := by omega
  have he2 : n - 1 - (n - 1 - i) = i := by omega
  have hs := Nat.choose_symm (by omega : n-1-i ≤ n)
  rw [he1] at hs
  rw [← hs, he2, ← ext_eq_ring]
  have hex : OMA.S_oeis_a078623.extChoose (n : ℤ) (i+1) = (Nat.choose n (i+1) : ℤ) := by
    rw [ext_eq_ring, Ring.choose_natCast]
  rw [hex]
  have hc : ((n - 1 - i : ℕ) : ℤ) = (n : ℤ) - 1 - i := by omega
  rw [hc]
  have hu : 2 * ((n : ℤ) - 1 - i) - n = n - 2 * ((i : ℤ) + 1) := by ring
  rw [hu]
  norm_cast

lemma binomial_neg_one : (binomialSeries ℚ (-1 : ℤ) : PS) = (1+X)⁻¹ := by
  have h1 : (binomialSeries ℚ (-1 : ℤ) : PS) * (1+X) = 1 := by
    have h := binomialSeries_add (A := ℚ) (-1 : ℤ) 1
    have hn := binomialSeries_nat (R := ℤ) (A := ℚ) 1
    norm_num at hn
    rw [hn] at h
    simpa using h.symm
  have h2 : ((1+X : PS)) * (1+X)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp
  calc
    (binomialSeries ℚ (-1 : ℤ) : PS) =
        binomialSeries ℚ (-1 : ℤ) * ((1+X) * (1+X)⁻¹) := by rw [h2, mul_one]
    _ = (binomialSeries ℚ (-1 : ℤ) * (1+X)) * (1+X)⁻¹ := by ring
    _ = (1+X)⁻¹ := by rw [h1, one_mul]

lemma rescale_phi :
    rescale (-1 : ℚ) (-X * (1-X) + (1-X)⁻¹ : PS) =
      X * (1+X) + binomialSeries ℚ (-1 : ℤ) := by
  have h0 : constantCoeff (1-X : PS) ≠ 0 := by simp
  have hm := congr_arg (rescale (-1 : ℚ)) (PowerSeries.mul_inv_cancel (1-X : PS) h0)
  have hp : (1+X : PS) * rescale (-1 : ℚ) ((1-X)⁻¹ : PS) = 1 := by
    rw [map_mul, map_one, map_sub, map_one, rescale_neg_one_X] at hm
    simpa only [sub_neg_eq_add] using hm
  have hi : (1+X : PS) * (1+X)⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    simp
  have hres : rescale (-1 : ℚ) ((1-X)⁻¹ : PS) = (1+X)⁻¹ := by
    calc
      _ = rescale (-1 : ℚ) ((1-X)⁻¹ : PS) * ((1+X) * (1+X)⁻¹) := by rw [hi, mul_one]
      _ = ((1+X) * rescale (-1 : ℚ) ((1-X)⁻¹ : PS)) * (1+X)⁻¹ := by ring
      _ = _ := by rw [hp, one_mul]
  simp [map_add, map_mul, map_neg, map_sub, hres, binomial_neg_one]

lemma coef_Phi (n : ℕ) (hn : 1 ≤ n) :
    coeff (n-1) ((-X * (1-X) + (1-X)⁻¹ : PS)^n) =
      (-1 : ℚ)^(n-1) * (OMA.S_oeis_a078623.balaSum n : ℚ) := by
  have h := coef_H n hn
  rw [← rescale_phi, ← map_pow, coeff_rescale] at h
  have hs : (-1 : ℚ)^(n-1) * (-1)^(n-1) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (1 : ℚ) * _ := by ring
    _ = ((-1 : ℚ)^(n-1) * (-1)^(n-1)) * _ := by rw [hs]
    _ = (-1 : ℚ)^(n-1) * ((-1)^(n-1) * _) := by ring
    _ = _ := by rw [h]

end BracketBala

namespace BracketBala

open PowerSeries Finset

-- The formal Lagrange inversion argument adapts the general lemma in proofs/oeis-a259269.lean.
private lemma coeff_X_pow_mul_lt {R : Type*} [Semiring R] (p : R⟦X⟧) {n d : ℕ} (h : n < d) :
    coeff n (X ^ d * p) = 0 := by
  rw [coeff_X_pow_mul']
  simp [not_le.mpr h]

private lemma coeff_C_mul_X_pow {R : Type*} [Semiring R] (c : R) (m d : ℕ) :
    coeff d (C c * X ^ m) = if m = d then c else 0 := by
  rw [coeff_C_mul, coeff_X_pow]
  by_cases hmd : m = d
  · subst hmd; simp
  · simp [hmd, Ne.symm hmd]

private lemma X_pow_dvd_sub_trunc {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    X ^ n ∣ (f - ∑ m ∈ range n, C (coeff m f) * X ^ m) := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [map_sub, map_sum]
  have hsum : ∑ m ∈ range n, coeff d (C (coeff m f) * X ^ m) = coeff d f := by
    have : ∀ m ∈ range n, coeff d (C (coeff m f) * X ^ m) = if m = d then coeff m f else 0 :=
      fun m _ => coeff_C_mul_X_pow (coeff m f) m d
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    simp [hd]
  rw [hsum, sub_self]

private lemma coeff_zero_of_unit_deriv {U : ℚ⟦X⟧} (hU : IsUnit U) {r : ℕ} (hr : 1 ≤ r) :
    coeff r ((↑hU.unit⁻¹ : ℚ⟦X⟧) ^ (r + 1) * (U + X * d⁄dX ℚ U)) = 0 := by
  set Uinv : ℚ⟦X⟧ := ↑hU.unit⁻¹
  have hUU : Uinv * U = 1 := by
    change (↑hU.unit⁻¹ : ℚ⟦X⟧) * (↑hU.unit : ℚ⟦X⟧) = 1
    exact_mod_cast Units.inv_mul hU.unit
  set V : ℚ⟦X⟧ := Uinv ^ r
  have hV' : d⁄dX ℚ V = -((r : ℚ) • (Uinv ^ (r + 1) * d⁄dX ℚ U)) := by
    have h1 : d⁄dX ℚ V = (r : ℚ⟦X⟧) * Uinv ^ (r - 1) * d⁄dX ℚ Uinv := derivative_pow Uinv r
    have h2 : d⁄dX ℚ Uinv = -(Uinv ^ 2) * d⁄dX ℚ U := derivative_inv hU.unit
    rw [h1, h2]
    have hpow : Uinv ^ (r - 1) * Uinv ^ 2 = Uinv ^ (r + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hsmul : (r : ℚ) • (Uinv ^ (r + 1) * d⁄dX ℚ U) =
        (r : ℚ⟦X⟧) * (Uinv ^ (r + 1) * d⁄dX ℚ U) := by
      rw [Algebra.smul_def]
      change C (r : ℚ) * _ = _
      simp
    rw [hsmul, ← hpow]
    ring
  have hid : Uinv ^ (r + 1) * (U + X * d⁄dX ℚ U) = V - ((r : ℚ)⁻¹) • (X * d⁄dX ℚ V) := by
    have h1 : Uinv ^ (r + 1) * U = V := by
      rw [pow_succ, mul_assoc, hUU, mul_one]
    have h2 : ((r : ℚ)⁻¹) • (X * d⁄dX ℚ V) = -(Uinv ^ (r + 1) * (X * d⁄dX ℚ U)) := by
      rw [hV', mul_neg, mul_smul_comm, smul_neg, smul_smul]
      have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      rw [inv_mul_cancel₀ hr0, one_smul]
      congr 1; ring
    rw [mul_add, h1, h2, sub_neg_eq_add]
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [hid, map_sub, map_smul, coeff_succ_X_mul, coeff_derivative, smul_eq_mul]
  have hr0 : ((r' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  simp only [Nat.succ_eq_add_one]
  field_simp [hr0]
  push_cast
  ring

private lemma lagrange_inv_coeff {G F U : ℚ⟦X⟧} (hU : IsUnit U)
    (hF : F = X * U) (hGF : PowerSeries.subst F G = X) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℚ) * coeff n G = coeff (n - 1) ((↑hU.unit⁻¹ : ℚ⟦X⟧) ^ n) := by
  set Uinv : ℚ⟦X⟧ := ↑hU.unit⁻¹
  have hUU : Uinv * U = 1 := by
    change (↑hU.unit⁻¹ : ℚ⟦X⟧) * (↑hU.unit : ℚ⟦X⟧) = 1
    exact_mod_cast Units.inv_mul hU.unit
  have hF0 : constantCoeff F = 0 := by rw [hF, map_mul, constantCoeff_X, zero_mul]
  have hFs : HasSubst F := HasSubst.of_constantCoeff_zero' hF0
  have hderiv : PowerSeries.subst F (d⁄dX ℚ G) * d⁄dX ℚ F = 1 := by
    have h := congr_arg (d⁄dX ℚ) hGF
    rw [derivative_subst hFs, derivative_X] at h
    exact h
  have hF' : d⁄dX ℚ F = U + X * d⁄dX ℚ U := by
    rw [hF, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_comm]
  set G' : ℚ⟦X⟧ := d⁄dX ℚ G
  obtain ⟨R, hR⟩ := X_pow_dvd_sub_trunc G' n
  have hG' : G' = (∑ m ∈ range n, C (coeff m G') * X ^ m) + X ^ n * R := by
    rw [← hR]; ring
  have hG'F : PowerSeries.subst F G' =
      (∑ m ∈ range n, C (coeff m G') * F ^ m) + F ^ n * PowerSeries.subst F R := by
    conv_lhs => rw [hG']
    rw [← coe_substAlgHom hFs, map_add, map_sum, map_mul, map_pow, substAlgHom_X, coe_substAlgHom]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← coe_substAlgHom hFs, map_mul, map_pow, substAlgHom_X, coe_substAlgHom, subst_C]
    rfl
  have hFUinv : F ^ n * Uinv ^ n = X ^ n := by
    rw [hF, mul_pow, mul_assoc, ← mul_pow, mul_comm U Uinv, hUU, one_pow, mul_one]
  have hmain : Uinv ^ n =
      (∑ m ∈ range n, C (coeff m G') * (X ^ m * Uinv ^ (n - m) * d⁄dX ℚ F)) +
      X ^ n * (PowerSeries.subst F R * d⁄dX ℚ F) := by
    have hmul : Uinv ^ n = PowerSeries.subst F G' * d⁄dX ℚ F * Uinv ^ n := by
      rw [hderiv, one_mul]
    rw [hmul, hG'F, add_mul, add_mul]
    congr 1
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : m ≤ n := le_of_lt (Finset.mem_range.mp hm)
      have hFm : F ^ m * Uinv ^ n = X ^ m * Uinv ^ (n - m) := by
        rw [hF, mul_pow, mul_assoc]
        congr 1
        have hsplit : Uinv ^ n = Uinv ^ m * Uinv ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_of_le hmn]
        rw [hsplit, ← mul_assoc, ← mul_pow, mul_comm U Uinv, hUU, one_pow, one_mul]
      calc
        C (coeff m G') * F ^ m * d⁄dX ℚ F * Uinv ^ n
            = C (coeff m G') * ((F ^ m * Uinv ^ n) * d⁄dX ℚ F) := by ring
        _ = C (coeff m G') * (X ^ m * Uinv ^ (n - m) * d⁄dX ℚ F) := by rw [hFm]
    · calc
        F ^ n * PowerSeries.subst F R * d⁄dX ℚ F * Uinv ^ n
            = (F ^ n * Uinv ^ n) * (PowerSeries.subst F R * d⁄dX ℚ F) := by ring
        _ = X ^ n * (PowerSeries.subst F R * d⁄dX ℚ F) := by rw [hFUinv]
  have hcoeff := congr_arg (coeff (n - 1)) hmain
  rw [map_add, coeff_X_pow_mul_lt _ (by omega : n - 1 < n), add_zero, map_sum] at hcoeff
  have hterm : ∀ m ∈ range n,
      coeff (n - 1) (C (coeff m G') * (X ^ m * Uinv ^ (n - m) * d⁄dX ℚ F)) =
      if m = n - 1 then (n : ℚ) * coeff n G else 0 := by
    intro m hm
    have hmlt : m < n := Finset.mem_range.mp hm
    rw [coeff_C_mul]
    by_cases hmeq : m = n - 1
    · subst hmeq
      simp only [↓reduceIte]
      have h1 : n - (n - 1) = 1 := by omega
      rw [h1, pow_one, mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, hF',
        mul_add, hUU, ← mul_assoc, coeff_zero_eq_constantCoeff, map_add, map_one,
        map_mul, map_mul, constantCoeff_X, mul_zero, zero_mul, add_zero, mul_one]
      have hsucc : n - 1 + 1 = n := by omega
      have hcast : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast hsucc
      change coeff (n - 1) (d⁄dX ℚ G) = (n : ℚ) * coeff n G
      rw [coeff_derivative, hsucc, hcast, mul_comm]
    · simp only [hmeq, ↓reduceIte]
      have hle : m ≤ n - 1 := by omega
      set r := n - 1 - m
      have hr : 1 ≤ r := by omega
      have hnm : n - m = r + 1 := by omega
      rw [hnm, mul_assoc, coeff_X_pow_mul', if_pos hle, hF',
        coeff_zero_of_unit_deriv hU hr, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))] at hcoeff
  exact hcoeff.symm


lemma lagrange_from_inverse (U Phi : ℚ⟦X⟧) (hunit : IsUnit Phi)
    (hGF : PowerSeries.subst (X * Phi⁻¹) U = X) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℚ) * coeff n U = coeff (n-1) (Phi ^ n) := by
  have hp : constantCoeff Phi ≠ 0 := (isUnit_iff_constantCoeff.mp hunit).ne_zero
  have hInv : IsUnit (Phi⁻¹) := isUnit_iff_constantCoeff.mpr (by simp [hp])
  have hu : (↑hInv.unit : ℚ⟦X⟧) = Phi⁻¹ := hInv.unit_spec
  have hm : Phi⁻¹ * Phi = 1 := PowerSeries.inv_mul_cancel Phi hp
  have hback : (↑hInv.unit⁻¹ : ℚ⟦X⟧) = Phi := by
    calc
      (↑hInv.unit⁻¹ : ℚ⟦X⟧) = (↑hInv.unit⁻¹ : ℚ⟦X⟧) * (Phi⁻¹ * Phi) := by rw [hm, mul_one]
      _ = ((↑hInv.unit⁻¹ : ℚ⟦X⟧) * ↑hInv.unit) * Phi := by rw [hu]; ring
      _ = Phi := by simp
  have h := lagrange_inv_coeff hInv (rfl : X * Phi⁻¹ = X * Phi⁻¹) hGF hn
  simpa [hback] using h

end BracketBala

namespace BracketBala
open PowerSeries

noncomputable def Phi : PowerSeries ℚ := -X*(1-X)+(1-X)⁻¹
noncomputable def F : PowerSeries ℚ := X*Phi⁻¹

lemma phi0 : constantCoeff Phi=1 := by simp [Phi,constantCoeff_inv]

lemma inverseSwap (U : PowerSeries ℚ) (h0 : constantCoeff U=0)
    (he : U=X*(-U*(1-U)+(1-U)⁻¹)) : U.subst F=X := by
  have hs : HasSubst U := HasSubst.of_constantCoeff_zero h0
  let g := substAlgHom (R:=ℚ) hs
  have gx : g X=U := substAlgHom_X hs
  have hi : g ((1-X)⁻¹)=(1-U)⁻¹ := by
    have h1 := congrArg g (PowerSeries.mul_inv_cancel (1-X : PowerSeries ℚ) (by simp))
    rw [map_mul,map_sub,map_one,gx] at h1
    have h2 := PowerSeries.mul_inv_cancel (1-U) (by simp [h0])
    linear_combination (1-U)⁻¹*h1 - g ((1-X)⁻¹)*h2
  have hphi : g Phi = -U*(1-U)+(1-U)⁻¹ := by
    simp only [Phi,map_add,map_mul,map_neg,map_sub,map_one,gx,hi]
  have hp := congrArg g (PowerSeries.mul_inv_cancel Phi (by rw [phi0]; norm_num))
  rw [map_mul,map_one] at hp
  have hFU : F.subst U=X := by
    rw [←coe_substAlgHom hs]
    change g (X*Phi⁻¹)=X
    rw [map_mul,gx]
    linear_combination g (Phi⁻¹) * he - X*g (Phi⁻¹)*hphi + X*hp
  have hF0 : constantCoeff F=0 := by simp [F]
  have hF1 : IsUnit (coeff 1 F) := by
    rw [F,coeff_succ_X_mul 0,coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,phi0,inv_one]
    exact isUnit_one
  let V := F.substInvOfIsUnit hF1
  have hV : V.subst F=X := subst_substInvOfIsUnit_left F hF0 hF1
  have h := subst_comp_subst_apply (HasSubst.of_constantCoeff_zero hF0) hs V
  rw [hV,subst_X hs,hFU,X_subst] at h
  rw [h]
  exact hV

end BracketBala

theorem OMA.solution : type_of% @OMA.S_oeis_a078623.main := by
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := BracketBala.lagrange_from_inverse BracketBala.UU BracketBala.Phi
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [BracketBala.phi0]; exact isUnit_one))
    (BracketBala.inverseSwap _ BracketBala.UUzero BracketBala.UUeq) (m+1) hn
  rw [BracketBala.Phi,BracketBala.coef_Phi _ hn] at h
  rw [show BracketBala.UU = PowerSeries.X * BracketBala.AA by rfl,
    PowerSeries.coeff_succ_X_mul] at h
  simp only [BracketBala.AA,PowerSeries.coeff_mk,
    BracketBala.ab] at h
  exact_mod_cast h
