import OMAStatements.S_oeis_a352276

/-!
The cumulative ballot sum is extracted from a power series with a periodic factor
of period three. At a prime scale the binomial expansion separates the original
coefficient, while the other terms pair by polynomial coefficient antisymmetry.
The paired falling factorials supply the divisibility by the cube of the prime scale.

The approach adapts artnoage's method for the cutoff 2n in A352275
(https://github.com/lefttosolve2/open-math-agents/pull/44323).
The coefficient substitution lemma also appears in the proof of A066802.
-/

section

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

end

section

open PowerSeries Finset
open scoped BigOperators

namespace A352276Catalan

abbrev PS := PowerSeries ℚ

noncomputable def B : PS := 1 + X
noncomputable def V : PS := B ^ 2
noncomputable def U : PS := V⁻¹
noncomputable def cat : PS := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries
def geom : PS := mk 1
noncomputable def Q : PS := (1 + X + X ^ 2)⁻¹

private theorem b_coeff : constantCoeff B = 1 := by simp [B]

private theorem vu : V * U = 1 := by
  exact PowerSeries.mul_inv_cancel V (by simp [V, b_coeff])

private theorem uv : U * V = 1 := by rw [mul_comm, vu]

private theorem subst_ok : HasSubst (X * U) :=
  HasSubst.of_constantCoeff_zero
    (show constantCoeff (X * U) = 0 by rw [map_mul, constantCoeff_X, zero_mul])

private theorem b_ne_zero : B ≠ 0 := by
  intro h
  simpa [b_coeff] using congrArg (constantCoeff (R := ℚ)) h

private theorem cat_subst : cat.subst (X * U) = B := by
  have hc : cat ^ 2 * X + 1 = cat := by
    simpa [cat] using congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  let sb := substAlgHom (R := ℚ) subst_ok
  let A := sb cat
  have hs := congrArg sb hc
  have hsx : sb X = X * U := substAlgHom_X subst_ok
  simp only [map_add, map_mul, map_pow, map_one, hsx] at hs
  change A ^ 2 * (X * U) + 1 = A at hs
  have hb : B ^ 2 * (X * U) + 1 = B := by
    change V * (X * U) + 1 = _
    rw [show V * (X * U) = X * (V * U) by ring, vu, mul_one, B, add_comm]
  have hprod : (A - B) * ((X * U) * (A + B) - 1) = 0 := by
    linear_combination hs - hb
  have hne : (X * U) * (A + B) - 1 ≠ 0 := by
    intro h
    have hh := congrArg (constantCoeff (R := ℚ)) h
    simp at hh
  have hA : A = B := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)
  have hsub : A = cat.subst (X*U) := congrFun (coe_substAlgHom subst_ok) _
  exact hsub.symm.trans hA

private theorem b_jacobian :
    B * (1 + X * V * derivative ℚ U) = 1 - X := by
  have db : derivative ℚ B = 1 := by simp [B]
  have dv : derivative ℚ V = B + B := by
    rw [V, pow_two, Derivation.leibniz, db]
    simp [smul_eq_mul]
  have du : derivative ℚ U = -(U ^ 2 * derivative ℚ V) := by
    simpa [smul_eq_mul, neg_mul] using (derivative ℚ).leibniz_of_mul_eq_one uv
  rw [du, dv]
  have hSq : B^2 * U = 1 := vu
  calc
    B * (1 + X * V * -(U^2 * (B + B))) =
        B - (2 * X) * (B^2 * U) * (V * U) := by ring
    _ = 1 - X := by rw [hSq, vu, mul_one, mul_one, B]; ring

private theorem geom_subst : geom.subst (X * U) = V * Q := by
  let sb := substAlgHom (R := ℚ) subst_ok
  have hsx : sb X = X * U := substAlgHom_X subst_ok
  have hs := congrArg sb (mk_one_mul_one_sub_eq_one ℚ)
  simp only [map_mul, map_sub, map_one, hsx] at hs
  change sb geom * (1 - X * U) = 1 at hs
  have hQ : (1 + X + X ^ 2) * Q = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hv : V * (1 - X * U) = 1 + X + X ^ 2 := by
    calc
      V * (1 - X * U) = V - X * (V * U) := by ring
      _ = 1 + X + X ^ 2 := by rw [vu, mul_one, V, B]; ring
  have hh : V * Q * (1 - X * U) = 1 := by
    rw [show V * Q * (1 - X * U) = (V * (1 - X * U)) * Q by ring, hv, hQ]
  have hn : (1 : PS) - X * U ≠ 0 := by
    intro h
    have hh := congrArg (constantCoeff (R := ℚ)) h
    simp at hh
  have he := mul_right_cancel₀ hn (hs.trans hh.symm)
  exact (congrFun (coe_substAlgHom subst_ok) geom).symm.trans he

private theorem b_pow_coeff (n k : ℕ) :
    coeff k (B ^ n) = (n.choose k : ℚ) := by
  have h : (B ^ n : PS) =
      (((1 + Polynomial.X : Polynomial ℚ) ^ n : Polynomial ℚ) : PS) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, B]
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

theorem cat_pow_coefficient (n k : ℕ) (hn : 1 ≤ n) :
    coeff k (cat ^ n) = (n : ℚ)/(n + 2*k) * ((n + 2*k).choose k : ℚ) := by
  have hs := A066802Change.coefficient_change (cat ^ n) U V uv k
  rw [subst_pow subst_ok, cat_subst, V, ← pow_mul, ← pow_add] at hs
  have hp : B^(n+2*k) * (1+X*B^2*derivative ℚ U) =
      B^(n+2*k-1) * (1-X) := by
    conv_lhs => rw [show n+2*k = n+2*k-1+1 by omega, pow_succ, mul_assoc]
    rw [← V, b_jacobian]
  rw [hp] at hs
  rw [← hs, mul_sub, mul_one, map_sub, b_pow_coeff]
  cases k with
  | zero => simp [div_self (show (n : ℚ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hn)]
  | succ k =>
    rw [show B^(n+2*(k+1)-1)*X = X*B^(n+2*(k+1)-1) by ring, coeff_succ_X_mul, b_pow_coeff]
    let m := n + 2*(k+1)-1
    have hm : m+1 = n+2*(k+1) := by dsimp [m]; omega
    have hleft := congrArg (fun t : ℕ => (t : ℚ)) (Nat.choose_mul_succ_eq m (k+1))
    have hright := congrArg (fun t : ℕ => (t : ℚ)) (Nat.add_one_mul_choose_eq m k)
    push_cast at hleft hright
    have hsub : ((m-k : ℕ) : ℚ) = (m+1 : ℚ) - (k+1 : ℚ) := by
      rw [Nat.cast_sub (by dsimp [m]; omega)]
      ring
    rw [hsub] at hleft
    have hz : (m+1 : ℚ) ≠ 0 := by positivity
    change (m.choose (k+1) : ℚ) - (m.choose k : ℚ) =
      (n : ℚ)/((n : ℚ)+2*((k+1 : ℕ) : ℚ)) * ((n+2*(k+1)).choose (k+1) : ℚ)
    rw [← hm, show (n : ℚ)+2*((k+1 : ℕ) : ℚ) = (m+1 : ℚ) by exact_mod_cast hm.symm]
    field_simp
    have hh : (n : ℚ) = (m+1 : ℚ) - 2*(k+1 : ℚ) := by
      have hc : (n : ℚ) + 2*((k+1 : ℕ) : ℚ) = (m+1 : ℚ) := by exact_mod_cast hm.symm
      push_cast at hc
      linarith only [hc]
    rw [hh]
    linear_combination hleft - hright

/-- Coefficient form of the cumulative ballot sum, valid for every cutoff. -/
theorem sum_coefficient_form (n k : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ range (k+1), (n : ℚ)/(n+2*j) * ((n+2*j).choose j : ℚ)) =
      coeff k (((1-X^2)*Q) * B^(n+2*k)) := by
  have hs := A066802Change.coefficient_change (cat^n * geom) U V uv k
  rw [subst_mul subst_ok, subst_pow subst_ok, cat_subst, geom_subst, V, ← pow_mul] at hs
  have hB : B ^ n * (B^2 * Q) * B^(2*k) * (1+X*B^2*derivative ℚ U) =
      (1-X^2)*Q*B^(n+2*k) := by
    rw [pow_add]
    calc
      _ = (B * (1+X*B^2*derivative ℚ U)) * (B * Q * (B^n * B^(2*k))) := by ring
      _ = _ := by rw [← V, b_jacobian, B]; ring
  rw [hB] at hs
  rw [hs, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j _
  rw [cat_pow_coefficient n j hn, geom, coeff_mk, Pi.one_apply, mul_one]

end A352276Catalan

end

section

open PowerSeries Finset
open scoped BigOperators

namespace A352276Dilation

variable {R : Type*} [CommRing R]

noncomputable def sample (p : ℕ) (F : PowerSeries R) : PowerSeries R :=
  mk fun n => coeff (p*n) F

private theorem coeff_convolution (F G : PowerSeries R) (n : ℕ) :
    coeff n (F * G) = ∑ k ∈ range (n+1), coeff (n-k) F * coeff k G := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun ij => coeff ij.2 F * coeff ij.1 G) n

theorem sample_mul_expand (p : ℕ) (hp : p ≠ 0) (F G : PowerSeries R) :
    sample p (F * expand p hp G) = sample p F * G := by
  ext n
  rw [sample, coeff_mk, coeff_convolution, coeff_convolution]
  rw [show (∑ k ∈ range (p*n+1), coeff (p*n-k) F * coeff k (expand p hp G)) =
      ∑ k ∈ (range (p*n+1)).filter (fun k => p ∣ k),
        coeff (p*n-k) F * coeff k (expand p hp G) by
    rw [sum_filter]
    apply sum_congr rfl
    intro k _
    by_cases hk : p ∣ k
    · rw [if_pos hk]
    · rw [if_neg hk, coeff_expand_of_not_dvd _ _ _ hk, mul_zero]]
  let e : ℕ ↪ ℕ := ⟨fun k => p*k, fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) h⟩
  have hm : (range (p*n+1)).filter (fun k => p ∣ k) = (range (n+1)).map e := by
    ext k
    constructor
    · intro hk
      obtain ⟨hbound, j, rfl⟩ := mem_filter.mp hk
      have hle : p*j ≤ p*n := Nat.lt_succ_iff.mp (mem_range.mp hbound)
      exact mem_map.mpr ⟨j, mem_range.mpr (Nat.lt_succ_iff.mpr
        (Nat.le_of_mul_le_mul_left hle (Nat.pos_of_ne_zero hp))), rfl⟩
    · intro hk
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr
        (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (mem_range.mp hj)))), dvd_mul_right _ _⟩
  rw [hm, sum_map]
  apply sum_congr rfl
  intro k _
  change coeff (p*n-p*k) F * coeff (p*k) (expand p hp G) = coeff (n-k) (sample p F) * coeff k G
  rw [← Nat.mul_sub_left_distrib, coeff_expand_mul, sample, coeff_mk]

end A352276Dilation

end

section

open PowerSeries

namespace A352276Periodic

variable (R : Type*) [CommRing R]

noncomputable def geomCube : PowerSeries R := expand 3 (by decide) (mk 1)

noncomputable def E : PowerSeries R :=
  (1-X)*(1-X^2)*geomCube R

theorem E_mul_phi : E R * (1+X+X^2) = 1-X^2 := by
  have h := congrArg (expand 3 (by decide) (R := R)) (mk_one_mul_one_sub_eq_one R)
  simp only [map_mul, map_sub, map_one, expand_X] at h
  calc
    _ = (1-X^2)*(geomCube R *(1-X^3)) := by unfold E; ring
    _ = _ := by rw [show geomCube R*(1-X^3)=1 from h, mul_one]

theorem coeff_geomCube (n : ℕ) :
    coeff n (geomCube R) = if 3 ∣ n then 1 else 0 := by
  rw [geomCube, coeff_expand]
  simp

private theorem E_expansion :
    E R = geomCube R - X^1 * geomCube R - X^2 * geomCube R + X^3 * geomCube R := by
  unfold E
  ring

theorem coeff_E (n : ℕ) :
    coeff n (E R) = if n = 0 then 1 else if 3 ∣ n then 2 else -1 := by
  rw [E_expansion]
  simp only [map_add, map_sub, coeff_X_pow_mul', coeff_geomCube]
  rcases n with _ | _ | _ | n
  · norm_num
  · norm_num
  · norm_num
  · change (if 3∣n+3 then (1:R) else 0) -
      (if 1≤n+3 then if 3∣n+3-1 then 1 else 0 else 0) -
      (if 2≤n+3 then if 3∣n+3-2 then 1 else 0 else 0) +
      (if 3≤n+3 then if 3∣n+3-3 then 1 else 0 else 0) =
      if n+3=0 then 1 else if 3∣n+3 then 2 else -1
    rw [if_pos (show 1 ≤ n+3 by omega), if_pos (show 2 ≤ n+3 by omega),
      if_pos (show 3 ≤ n+3 by omega), if_neg (show n+3 ≠ 0 by omega)]
    rw [show n+3-1=n+2 by omega, show n+3-2=n+1 by omega, Nat.add_sub_cancel]
    have hh : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
    rcases hh with hh | hh | hh
    · have ha : 3 ∣ n+3 := by omega
      have hb : ¬3 ∣ n+2 := by omega
      have hc : ¬3 ∣ n+1 := by omega
      have hd : 3 ∣ n := by omega
      simp [ha, hb, hc, hd, one_add_one_eq_two]
    · have ha : ¬3 ∣ n+3 := by omega
      have hb : 3 ∣ n+2 := by omega
      have hc : ¬3 ∣ n+1 := by omega
      have hd : ¬3 ∣ n := by omega
      simp [ha, hb, hc, hd]
    · have ha : ¬3 ∣ n+3 := by omega
      have hb : ¬3 ∣ n+2 := by omega
      have hc : 3 ∣ n+1 := by omega
      have hd : ¬3 ∣ n := by omega
      simp [ha, hb, hc, hd]

theorem coeff_scale {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) :
    coeff (p*n) (E R) = coeff n (E R) := by
  have hnot : ¬3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h3 | h3 <;> omega
  have hdiv : 3 ∣ p*n ↔ 3 ∣ n := by
    constructor
    · intro h
      exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h).resolve_left hnot
    · intro h
      exact dvd_mul_of_dvd_right h _
  by_cases hn : n = 0
  · simp [hn]
  · simp [coeff_E, hp.ne_zero, hn, hdiv]

end A352276Periodic

end

section

namespace A352276Paired

def falling (x : ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => x * falling (x - 1) k

theorem falling_nat (n k : ℕ) : falling n k = n.descFactorial k := by
  induction k generalizing n with
  | zero => simp [falling]
  | succ k ih =>
    cases n with
    | zero => simp [falling]
    | succ n =>
      simp only [falling, Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_succ, add_sub_cancel_right]
      rw [ih]

private theorem falling_congr {d x y : ℤ} (h : Int.ModEq d x y) (k : ℕ) :
    Int.ModEq d (falling x k) (falling y k) := by
  induction k generalizing x y with
  | zero => exact Int.ModEq.refl _
  | succ k ih =>
    exact h.mul (ih (h.sub (Int.ModEq.refl 1)))

theorem skew_falling (N a b : ℤ) (i j : ℕ) :
    N ^ 3 ∣ falling (a*N) (i+1) * falling (b*N) (j+1) -
      falling (a*N) (j+1) * falling (b*N) (i+1) := by
  have ha : Int.ModEq N (a*N-1) (-1) := Int.modEq_iff_dvd.mpr ⟨-a, by ring⟩
  have hb : Int.ModEq N (b*N-1) (-1) := Int.modEq_iff_dvd.mpr ⟨-b, by ring⟩
  have h1 := (falling_congr ha i).mul (falling_congr hb j)
  have h2 := (falling_congr ha j).mul (falling_congr hb i)
  rw [mul_comm (falling (-1) j)] at h2
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (h2.trans h1.symm)
  refine ⟨a*b*q, ?_⟩
  simp only [falling]
  calc
    _ = a*b*N^2*(falling (a*N-1) i * falling (b*N-1) j -
        falling (a*N-1) j * falling (b*N-1) i) := by ring
    _ = _ := by rw [hq]; ring

/-- A binomial coefficient with an integer lower index, extended by zero. -/
def sChoose (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then n.choose k.toNat else 0

theorem choose_falling (L R i j : ℕ) (hm : i+j ≤ L+R) :
    (((L+R).choose (i+j) : ℤ) * sChoose (L+R-(i+j)) ((L:ℤ)-(i:ℤ))) *
      ((i+j).factorial : ℤ) =
      ((L+R).choose L : ℤ) * falling L i * falling R j := by
  by_cases hi : i ≤ L
  · have hi' : (0 : ℤ) ≤ (L : ℤ) - (i : ℤ) := by omega
    have ht : ((L : ℤ) - (i : ℤ)).toNat = L-i := by omega
    rw [sChoose, if_pos hi', ht, falling_nat, falling_nat]
    by_cases hj : j ≤ R
    · have hchoose : L-i ≤ L+R-(i+j) := by omega
      have hmchoose := Nat.choose_mul_factorial_mul_factorial hm
      have hiChoose := Nat.choose_mul_factorial_mul_factorial hchoose
      have hsub : L+R-(i+j)-(L-i) = R-j := by omega
      rw [hsub] at hiChoose
      have hLchoose := Nat.choose_mul_factorial_mul_factorial (show L ≤ L+R by omega)
      rw [show L+R-L = R by omega] at hLchoose
      have hL := Nat.factorial_mul_descFactorial hi
      have hR := Nat.factorial_mul_descFactorial hj
      have hc : (L-i).factorial * (R-j).factorial ≠ 0 :=
        mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
      have hnat : (L+R).choose (i+j) * (L+R-(i+j)).choose (L-i) * (i+j).factorial =
          (L+R).choose L * L.descFactorial i * R.descFactorial j := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hc)
        calc
          _ = ((L+R).choose (i+j) * (i+j).factorial) *
              ((L+R-(i+j)).choose (L-i) * (L-i).factorial * (R-j).factorial) := by ring
          _ = (L+R).factorial := by rw [hiChoose, hmchoose]
          _ = ((L+R).choose L * (L-i).factorial * L.descFactorial i) *
              ((R-j).factorial * R.descFactorial j) := by
            rw [mul_assoc ((L+R).choose L), hL, hR, hLchoose]
          _ = _ := by ring
      exact_mod_cast hnat
    · have hz : (L+R-(i+j)).choose (L-i) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hz, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : R < j)]
      simp
  · have hi' : ¬ (0 : ℤ) ≤ (L : ℤ) - (i : ℤ) := by omega
    rw [sChoose, if_neg hi', falling_nat, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : L < i)]
    simp

theorem absorb_factorial {p m r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm : 3 ≤ m) (hr : 1 ≤ r) (W : ℤ)
    (hw : (p : ℤ)^(3*(r-1)) ∣ W * (m.factorial : ℤ)) :
    (p : ℤ)^(3*r) ∣ (p : ℤ)^m * W := by
  letI : Fact p.Prime := ⟨hp⟩
  let v := padicValNat p m.factorial
  have hd : p^v ∣ m.factorial := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).2 le_rfl
  obtain ⟨u, hu⟩ := hd
  have hnot : ¬p ∣ u := by
    rintro ⟨w, hw'⟩
    have hd' : p^(v+1) ∣ m.factorial := by
      use w
      rw [hu, hw', pow_succ, mul_assoc]
    exact pow_succ_padicValNat_not_dvd (Nat.factorial_ne_zero _) hd'
  have hv : v + 3 ≤ m := by
    have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (show m ≠ 0 by omega)
    change (p-1)*v < m at h
    have h4 := Nat.mul_le_mul_right v (show 4 ≤ p-1 by omega)
    omega
  have hcop : IsCoprime ((p : ℤ)^(3*(r-1))) (u : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hnot)).pow_left
  have huZ : (m.factorial : ℤ) = (p : ℤ)^v * (u : ℤ) := by exact_mod_cast hu
  rw [huZ, show W*((p : ℤ)^v*(u : ℤ)) = ((p : ℤ)^v*W)*(u : ℤ) by ring] at hw
  have hvW := hcop.dvd_of_dvd_mul_right hw
  have hmexp : 3*r ≤ m-v + 3*(r-1) := by omega
  apply (pow_dvd_pow (p : ℤ) hmexp).trans
  rw [pow_add, show (p : ℤ)^m*W = (p : ℤ)^(m-v)*((p : ℤ)^v*W) by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : v ≤ m)]]
  exact mul_dvd_mul_left _ hvW

theorem paired_bound {p r N a b i j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hN : p^(r-1) ∣ N) (hi : 0 < i) (hj : 0 < j)
    (hm3 : 3 ≤ i+j) (hm : i+j ≤ a*N+b*N) :
    (p : ℤ)^(3*r) ∣
      (p : ℤ)^(i+j) * (((a*N+b*N).choose (i+j) : ℤ) *
        (sChoose (a*N+b*N-(i+j)) ((a*N : ℤ)-(i:ℤ)) -
          sChoose (a*N+b*N-(i+j)) ((a*N : ℤ)-(j:ℤ)))) := by
  let W := (((a*N+b*N).choose (i+j) : ℤ) *
    (sChoose (a*N+b*N-(i+j)) ((a*N : ℤ)-(i:ℤ)) -
      sChoose (a*N+b*N-(i+j)) ((a*N : ℤ)-(j:ℤ))))
  change (p : ℤ)^(3*r) ∣ (p : ℤ)^(i+j) * W
  apply absorb_factorial hp hp5 hm3 hr
  have hf : W * ((i+j).factorial : ℤ) =
      (((a*N+b*N).choose (a*N) : ℤ) *
        (falling (a*N : ℤ) i * falling (b*N : ℤ) j -
          falling (a*N : ℤ) j * falling (b*N : ℤ) i)) := by
    have e1 := choose_falling (a*N) (b*N) i j hm
    have e2 := choose_falling (a*N) (b*N) j i (by omega)
    rw [add_comm j i] at e2
    unfold W
    push_cast at e1 e2
    linear_combination e1 - e2
  rw [hf]
  have hpN : (p : ℤ)^(r-1) ∣ (N : ℤ) := by exact_mod_cast hN
  have hpN3 : (p : ℤ)^(3*(r-1)) ∣ (N : ℤ)^3 := by
    simpa [pow_mul, mul_comm] using pow_dvd_pow_of_dvd hpN 3
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact dvd_mul_of_dvd_right (hpN3.trans (skew_falling N a b i j)) _

end A352276Paired

end

section

open Finset
open scoped BigOperators

namespace A352276Paired

private theorem sum_reflect (m : ℕ) (f : ℕ → ℤ) :
    (∑ t ∈ Ico 1 m, f (m-t)) = ∑ t ∈ Ico 1 m, f t := by
  refine sum_nbij' (fun t => m-t) (fun t => m-t) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_Ico] at ht ⊢
    omega
  · intro t ht
    simp only [mem_Ico] at ht ⊢
    omega
  · intro t ht
    simp only [mem_Ico] at ht
    omega
  · intro t ht
    simp only [mem_Ico] at ht
    omega
  · intro _ _
    rfl

/-- The weighted coefficient sum of a skew polynomial gains three powers of the prime. -/
theorem skew_sum_bound {p r N a b m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : 1 ≤ r) (hN : p^(r-1) ∣ N) (hm : m ≤ a*N+b*N) (c : ℕ → ℤ)
    (hc : ∀ t ∈ Ico 1 m, c (m-t) = -c t) :
    (p : ℤ)^(3*r) ∣
      (p : ℤ)^m * ((a*N+b*N).choose m : ℤ) *
        (∑ t ∈ Ico 1 m, c t * sChoose (a*N+b*N-m) ((a*N:ℤ)-(t:ℤ))) := by
  let D := a*N+b*N
  let f (t : ℕ) := sChoose (D-m) ((a*N:ℤ)-(t:ℤ))
  let S := ∑ t ∈ Ico 1 m, c t * f t
  change (p : ℤ)^(3*r) ∣ (p : ℤ)^m * (D.choose m : ℤ) * S
  by_cases h3 : 3 ≤ m
  · have hreflect : ∑ t ∈ Ico 1 m, c t * f (m-t) = -S := by
      calc
        _ = -(∑ t ∈ Ico 1 m, c (m-t) * f (m-t)) := by
          rw [← sum_neg_distrib]
          apply sum_congr rfl
          intro t ht
          rw [hc t ht]
          ring
        _ = -S := by
          unfold S
          rw [sum_reflect m (fun t => c t * f t)]
    have hpair : 2*S = ∑ t ∈ Ico 1 m, c t * (f t - f (m-t)) := by
      simp_rw [mul_sub, sum_sub_distrib, hreflect]
      change 2*S = S - -S
      ring
    have hw : (p : ℤ)^(3*r) ∣ 2 * ((p : ℤ)^m * (D.choose m : ℤ) * S) := by
      rw [show 2*((p : ℤ)^m*(D.choose m : ℤ)*S) = ((p : ℤ)^m*(D.choose m : ℤ))*(2*S) by ring,
        hpair, mul_sum]
      apply Finset.dvd_sum
      intro t ht
      obtain ⟨ht1, htm⟩ := mem_Ico.mp ht
      have hes : t+(m-t) = m := by omega
      have h := paired_bound (a:=a) (b:=b) (i:=t) (j:=m-t) hp hp5 hr hN (by omega)
        (by omega) (by omega) (by omega)
      rw [hes] at h
      convert dvd_mul_of_dvd_right h (c t) using 1
      unfold f D
      ring
    have hpc : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.2 (fun hd => by
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega)
    have hcop : IsCoprime ((p : ℤ)^(3*r)) (2 : ℤ) :=
      ((Nat.isCoprime_iff_coprime (m:=p) (n:=2)).2 hpc).pow_left
    exact hcop.dvd_of_dvd_mul_left hw
  · suffices hzero : S = 0 by rw [hzero, mul_zero]; exact dvd_zero _
    apply sum_eq_zero
    intro t ht
    have hb := mem_Ico.mp ht
    have he : m-t=t := by omega
    have hh := hc t ht
    rw [he] at hh
    have h0 : c t = 0 := by omega
    rw [h0, zero_mul]

end A352276Paired

end

section

open Polynomial
namespace A352276Poly

lemma reflect_pow_bound (g : ℤ[X]) (d n : ℕ) (hg : g.natDegree ≤ d) :
    (g ^ n).reflect (n * d) = (g.reflect d) ^ n := by
  induction n with
  | zero => simp [Polynomial.reflect_one]
  | succ n ih =>
    have hd : (g ^ n).natDegree ≤ n * d :=
      (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left n hg)
    have he : (n + 1) * d = n * d + d := by ring
    rw [pow_succ, he, Polynomial.reflect_mul (g ^ n) g hd hg, ih, pow_succ]

lemma phi_reflect : (1 + X + X ^ 2 : ℤ[X]).reflect 2 = 1 + X + X ^ 2 := by
  have hx := Polynomial.reflect_monomial (R := ℤ) 2 1
  simp only [pow_one] at hx
  norm_num [Polynomial.revAt_le] at hx
  rw [Polynomial.reflect_add, Polynomial.reflect_add, Polynomial.reflect_one, hx,
      Polynomial.reflect_monomial]
  norm_num [Polynomial.revAt_le]
  ring

lemma skew_reflect : (1 - X ^ 2 : ℤ[X]).reflect 2 = -(1 - X ^ 2) := by
  rw [Polynomial.reflect_sub, Polynomial.reflect_one, Polynomial.reflect_monomial]
  norm_num [Polynomial.revAt_le]

lemma skew_of_factor (d : ℕ) (g h : ℤ[X])
    (hg : g.natDegree ≤ d) (hh : h.natDegree ≤ d)
    (gsym : g.reflect d = g)
    (fact : (1 + X + X ^ 2) * h = (1 - X ^ 2) * g) :
    h.reflect d = -h := by
  have hp : (1 + X + X ^ 2 : ℤ[X]).natDegree ≤ 2 := by compute_degree!
  have hs : (1 - X ^ 2 : ℤ[X]).natDegree ≤ 2 := by compute_degree!
  have hphi : (1 + X + X ^ 2 : ℤ[X]) ≠ 0 := by
    intro he
    have h := congrArg (fun q : ℤ[X] => q.coeff 0) he
    norm_num at h
  apply mul_left_cancel₀ hphi
  calc
    (1 + X + X ^ 2) * h.reflect d =
        ((1 + X + X ^ 2) * h).reflect (2 + d) := by
      rw [Polynomial.reflect_mul _ _ hp hh, phi_reflect]
    _ = ((1 - X ^ 2) * g).reflect (2 + d) := by rw [fact]
    _ = (-(1 - X ^ 2)) * g := by
      rw [Polynomial.reflect_mul _ _ hs hg, skew_reflect, gsym]
    _ = -((1 - X ^ 2) * g) := by ring
    _ = -((1 + X + X ^ 2) * h) := congrArg Neg.neg fact.symm
    _ = (1 + X + X ^ 2) * (-h) := by ring

/-- Reflection commutes with multiplication by a scalar, so symmetry descends
through any nonzero integer multiple. -/
lemma symmetric_of_scalar_multiple (d : ℕ) (c : ℤ) (g f : ℤ[X])
    (hc : c ≠ 0) (hf : f.reflect d = f) (h : C c * g = f) :
    g.reflect d = g := by
  have hC : (C c : ℤ[X]) ≠ 0 := by simpa using hc
  apply mul_left_cancel₀ hC
  calc
    C c * g.reflect d = (C c * g).reflect d :=
      (Polynomial.reflect_C_mul g c d).symm
    _ = f.reflect d := by rw [h]
    _ = f := hf
    _ = C c * g := h.symm

lemma one_add_reflect : (1 + X : ℤ[X]).reflect 1 = 1 + X := by
  rw [Polynomial.reflect_add, Polynomial.reflect_one, Polynomial.reflect_one_X]
  simp [add_comm]

/-- The binomial error polynomial has symmetric coefficients around p/2. -/
lemma binomial_error_reflect (p : ℕ) :
    (((1 + X) ^ p - (1 + X ^ p) : ℤ[X])).reflect p =
      (1 + X) ^ p - (1 + X ^ p) := by
  have hd : (1 + X : ℤ[X]).natDegree ≤ 1 := by compute_degree!
  have ha := reflect_pow_bound (1 + X : ℤ[X]) 1 p hd
  simp only [mul_one, one_add_reflect] at ha
  rw [Polynomial.reflect_sub, ha, Polynomial.reflect_add,
      Polynomial.reflect_one, Polynomial.reflect_monomial]
  simp [Polynomial.revAt_le, add_comm]

/-- Symmetry of the binomial error implies anti-symmetry after multiplying
by (1-X²)/Φ, independently of how the quotient was constructed. -/
lemma quotient_skew (p m : ℕ) (g P : ℤ[X])
    (hg : g.natDegree ≤ p) (hP : P.natDegree ≤ m * p)
    (gsym : g.reflect p = g)
    (factor : (1 + X + X ^ 2) * P = (1 - X ^ 2) * g ^ m) :
    P.reflect (m * p) = -P := by
  apply skew_of_factor (m * p) (g ^ m) P
  · exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left m hg)
  · exact hP
  · rw [reflect_pow_bound g p m hg, gsym]
  · exact factor

lemma quotient_coeff_skew (p m t : ℕ) (P : ℤ[X]) (ht : t ≤ m)
    (hP : P.reflect (m * p) = -P) :
    P.coeff (p * (m - t)) = -P.coeff (p * t) := by
  have ht' : p * t ≤ m * p := by nlinarith
  have h := congrArg (fun q : ℤ[X] => q.coeff (p * t)) hP
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le ht', Polynomial.coeff_neg] at h
  have hidx : m * p - p * t = p * (m - t) := by
    rw [mul_comm m p, ← Nat.mul_sub_left_distrib]
  simpa [hidx] using h

/-- The binomial error has an integral quotient by p and vanishes at zero. -/
lemma exists_binomial_quotient {p : ℕ} (hp : p.Prime) :
    ∃ g : ℤ[X], C (p : ℤ) * g = (1 + X) ^ p - (1 + X ^ p) ∧ g.coeff 0 = 0 := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (1 : ℤ[X]) X
  refine ⟨X * r, ?_, ?_⟩
  · simp only [one_pow, mul_one] at hr
    have hc : (p : ℤ[X]) = C (p : ℤ) := by simp
    rw [hc] at hr
    linear_combination -hr
  · simp [Polynomial.mul_coeff_zero]

lemma binomial_quotient_degree {p : ℕ} (hp : 1 ≤ p) (g : ℤ[X])
    (h : C (p : ℤ) * g = (1 + X) ^ p - (1 + X ^ p)) :
    g.natDegree < p := by
  have hc : (p : ℤ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have he : ((1 + X) ^ p - (1 + X ^ p) : ℤ[X]).natDegree ≤ p - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hk' : p ≤ k := by omega
    by_cases heq : k = p
    · subst k
      simp [Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one, (show p ≠ 0 by omega)]
    · have hkp : p < k := by omega
      simp [Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one, Nat.choose_eq_zero_of_lt hkp,
        show k ≠ 0 by omega, heq]
  rw [← h, Polynomial.natDegree_C_mul hc] at he
  omega

lemma phi_div_x3 : (1 + X + X ^ 2 : ℤ[X]) ∣ X ^ 3 - 1 := by
  refine ⟨X - 1, ?_⟩
  ring

lemma phi_div_xpow_mod (n : ℕ) :
    (1 + X + X ^ 2 : ℤ[X]) ∣ X ^ n - X ^ (n % 3) := by
  have h3 : (1 + X + X ^ 2 : ℤ[X]) ∣ (X ^ 3) ^ (n / 3) - 1 := by
    apply dvd_trans phi_div_x3
    simpa using (sub_dvd_pow_sub_pow (X ^ 3 : ℤ[X]) 1 (n / 3))
  have hn : n = n % 3 + 3 * (n / 3) := (Nat.mod_add_div n 3).symm
  have hh : (X : ℤ[X]) ^ n - X ^ (n % 3) =
      X ^ (n % 3) * ((X ^ 3) ^ (n / 3) - 1) := by
    nth_rewrite 1 [hn]
    rw [pow_add, pow_mul, mul_sub, mul_one]
  rw [hh]
  exact dvd_mul_of_dvd_right h3 _

lemma phi_monic : (1 + X + X ^ 2 : ℤ[X]).Monic := by
  monicity <;> norm_num

lemma phi_div_binomial_error {p : ℕ} (hp : p.Prime) (hlarge : 3 < p) :
    (1 + X + X ^ 2 : ℤ[X]) ∣ (1 + X) ^ p - (1 + X ^ p) := by
  have ha : (1 + X + X ^ 2 : ℤ[X]) ∣ (1 + X) - (-X ^ 2) := by
    convert dvd_refl (1 + X + X ^ 2 : ℤ[X]) using 1 <;> ring
  have hb := dvd_trans ha (sub_dvd_pow_sub_pow (1 + X : ℤ[X]) (-X ^ 2) p)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hc : (-X ^ 2 : ℤ[X]) ^ p = - X ^ (2 * p) := by
    rw [neg_pow, ho.neg_one_pow, neg_one_mul, ← pow_mul]
  rw [hc] at hb
  have hd := phi_div_xpow_mod p
  have he := phi_div_xpow_mod (2*p)
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hlt := Nat.mod_lt p (by decide : 0 < 3)
    have hn : p % 3 ≠ 0 := by
      intro hz
      have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
      have := (Nat.dvd_prime hp).mp hdiv
      omega
    omega
  rcases hmod with h1 | h2
  · have hmod2 : 2*p % 3 = 2 := by omega
    rw [h1] at hd
    rw [hmod2] at he
    have hf : (1 + X + X ^ 2 : ℤ[X]) ∣ - X ^ 2 - (1 + X) := by
      convert (dvd_neg.mpr (dvd_refl (1 + X + X ^ 2 : ℤ[X]))) using 1 <;> ring
    have hs := dvd_add (dvd_sub hb he) (dvd_sub hf hd)
    convert hs using 1 <;> ring
  · have hmod2 : 2*p % 3 = 1 := by omega
    rw [h2] at hd
    rw [hmod2] at he
    have hf : (1 + X + X ^ 2 : ℤ[X]) ∣ - X - (1 + X ^ 2) := by
      convert (dvd_neg.mpr (dvd_refl (1 + X + X ^ 2 : ℤ[X]))) using 1 <;> ring
    have hs := dvd_add (dvd_sub hb he) (dvd_sub hf hd)
    convert hs using 1 <;> ring

lemma phi_div_quotient {p : ℕ} (hp : p.Prime) (hl : 3 < p) (g : ℤ[X])
    (hg : C (p : ℤ) * g = (1 + X) ^ p - (1 + X ^ p)) :
    (1 + X + X ^ 2 : ℤ[X]) ∣ g := by
  have hc : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd := phi_div_binomial_error hp hl
  rw [← hg, ← Polynomial.modByMonic_eq_zero_iff_dvd phi_monic] at hd
  have hs : (C (p : ℤ) * g) = (p : ℤ) • g := by simp
  rw [hs] at hd
  change Polynomial.modByMonicHom (1 + X + X ^ 2 : ℤ[X]) ((p : ℤ) • g) = 0 at hd
  rw [map_smul] at hd
  have hz : g %ₘ (1 + X + X ^ 2 : ℤ[X]) = 0 := by
    change (p : ℤ) • (g %ₘ (1 + X + X ^ 2 : ℤ[X])) = 0 at hd
    exact (smul_eq_zero.mp hd).resolve_left hc
  exact (Polynomial.modByMonic_eq_zero_iff_dvd phi_monic).mp hz

lemma polynomial_family {p : ℕ} (hp : p.Prime) (hl : 3 < p) :
    ∃ g : ℤ[X], C (p : ℤ) * g + (1 + X ^ p) = (1 + X) ^ p ∧
      ∀ m : ℕ, 0 < m → ∃ P : ℤ[X],
        (1 + X + X ^ 2) * P = (1 - X ^ 2) * g ^ m ∧
        P.coeff 0 = 0 ∧ P.natDegree < p * m ∧
        ∀ t, t ≤ m → P.coeff (p * (m - t)) = -P.coeff (p * t) := by
  obtain ⟨g, hg, hg0⟩ := exists_binomial_quotient hp
  have hdeg := binomial_quotient_degree (by omega : 1 ≤ p) g hg
  have hsym : g.reflect p = g := symmetric_of_scalar_multiple p (p : ℤ) g _
    (by exact_mod_cast hp.ne_zero) (binomial_error_reflect p) hg
  obtain ⟨q, hq⟩ := phi_div_quotient hp hl g hg
  refine ⟨g, by linear_combination hg, ?_⟩
  intro m hm
  have hdiv : (1 + X + X ^ 2 : ℤ[X]) ∣ (1 - X ^ 2) * g ^ m := by
    have hm' : 1 ≤ m := hm
    have : (1 + X + X ^ 2 : ℤ[X]) ∣ g ^ m := dvd_pow (by exact ⟨q, hq⟩) (by omega)
    exact dvd_mul_of_dvd_right this _
  obtain ⟨P, hP⟩ := hdiv
  have hfact : (1 + X + X ^ 2) * P = (1 - X ^ 2) * g ^ m := hP.symm
  have hp0 : (1 + X + X ^ 2 : ℤ[X]) ≠ 0 := phi_monic.ne_zero
  have hpdeg : (1 + X + X ^ 2 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hskewdeg : (1 - X ^ 2 : ℤ[X]).natDegree ≤ 2 := by compute_degree!
  have hPdeg : P.natDegree < p * m := by
    by_cases hzero : P = 0
    · subst P; simpa using Nat.mul_pos (by omega : 0 < p) hm
    · have hd := Polynomial.natDegree_mul hp0 hzero
      rw [hfact, hpdeg] at hd
      have hgpred : g.natDegree ≤ p - 1 := by omega
      have hu := (Polynomial.natDegree_mul_le (p := (1 - X ^ 2 : ℤ[X])) (q := g ^ m)).trans
        (Nat.add_le_add hskewdeg ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left m hgpred)))
      have hmulp : m * (p - 1) < p * m := by
        have hh : m * (p - 1) + m = p * m := by
          have hp1 : p - 1 + 1 = p := by omega
          calc
            m * (p - 1) + m = m * (p - 1 + 1) := by ring
            _ = p * m := by rw [hp1, Nat.mul_comm]
        omega
      omega
  have hzero : P.coeff 0 = 0 := by
    have hz := congrArg (fun f : ℤ[X] => f.coeff 0) hfact
    have hgm : (g ^ m).coeff 0 = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      simp [pow_succ, Polynomial.mul_coeff_zero, hg0]
    simpa [Polynomial.mul_coeff_zero, hgm] using hz
  have href := quotient_skew p m g P (by omega) (by nlinarith) hsym hfact
  exact ⟨P, hfact, hzero, hPdeg, fun t ht => quotient_coeff_skew p m t P ht href⟩

end A352276Poly

end

section

open PowerSeries Finset
open scoped BigOperators

namespace A352276Assembly

open A352276Paired

abbrev PS := PowerSeries ℤ
noncomputable def Bin (n : ℕ) : PS := (1 + X)^n
noncomputable def S (n : ℕ) : ℤ := coeff (3*n) (A352276Periodic.E ℤ * Bin (7*n))

theorem coeff_Bin (n k : ℕ) : coeff k (Bin n) = n.choose k := by
  have h := Polynomial.coeff_one_add_X_pow ℤ n k
  simpa [Bin, ← Polynomial.coeff_coe] using h

private theorem expand_Bin (p : ℕ) (hp : p ≠ 0) (d : ℕ) :
    expand p hp (Bin d) = (1+X^p)^d := by
  simp [Bin, expand_X]

private theorem scaled_coeff (p : ℕ) (hp : p ≠ 0) (L d : ℕ) (F : PS) :
    coeff (p*L) (F * (1 + X^p)^d) =
      ∑ t ∈ range (L+1), coeff (p*t) F * sChoose d ((L:ℤ)-(t:ℤ)) := by
  rw [← expand_Bin p hp d]
  have hh := congrArg (coeff L) (A352276Dilation.sample_mul_expand p hp F (Bin d))
  rw [A352276Dilation.sample, coeff_mk] at hh
  rw [hh, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro t ht
  simp only [A352276Dilation.sample, coeff_mk, coeff_Bin, sChoose]
  have ht' : t ≤ L := by have := mem_range.mp ht; omega
  rw [if_pos (by omega), show ((L:ℤ)-(t:ℤ)).toNat = L-t by omega]

private theorem short_sum {p L d m : ℕ} (F : PS)
    (h0 : coeff 0 F = 0) (hdeg : ∀ t ≥ m, coeff (p*t) F = 0) :
    (∑ t ∈ range (L+1), coeff (p*t) F * sChoose d ((L:ℤ)-(t:ℤ))) =
      ∑ t ∈ Ico 1 m, coeff (p*t) F * sChoose d ((L:ℤ)-(t:ℤ)) := by
  let f (t : ℕ) := coeff (p*t) F * sChoose d ((L:ℤ)-(t:ℤ))
  change ∑ t ∈ range (L+1), f t = ∑ t ∈ Ico 1 m, f t
  have ha : range (L+1) ⊆ range (max (L+1) m) :=
    range_mono (le_max_left _ _)
  have hb : Ico 1 m ⊆ range (max (L+1) m) := by
    intro t ht
    exact mem_range.mpr ((mem_Ico.mp ht).2.trans_le (le_max_right _ _))
  calc
    _ = ∑ t ∈ range (max (L+1) m), f t := by
      apply sum_subset ha
      intro t _ ht
      have hlt : L < t := by simpa using ht
      simp [f, sChoose, not_le.mpr hlt]
    _ = _ := by
      symm
      apply sum_subset hb
      intro t _ ht
      have hcases : t = 0 ∨ m ≤ t := by
        simp only [mem_Ico] at ht
        omega
      rcases hcases with rfl | hmt
      · simp [f, h0]
      · simp [f, hdeg t hmt]

theorem step {p r N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (hN : p^(r-1) ∣ N) (g : PS)
    (hg : C (p:ℤ)*g + (1+X^p) = (1+X)^p)
    (hzero : ∀ m > 0, coeff 0 (A352276Periodic.E ℤ * g^m) = 0)
    (hdeg : ∀ m > 0, ∀ t ≥ m, coeff (p*t) (A352276Periodic.E ℤ * g^m) = 0)
    (hskew : ∀ m > 0, ∀ t ∈ Ico 1 m,
      coeff (p*(m-t)) (A352276Periodic.E ℤ * g^m) =
        -coeff (p*t) (A352276Periodic.E ℤ * g^m)) :
    (p:ℤ)^(3*r) ∣ S (N*p) - S N := by
  let E := A352276Periodic.E ℤ
  let D := 3*N+4*N
  let L := 3*N
  let summand (m : ℕ) :=
    (p:ℤ)^m * (D.choose m : ℤ) *
      coeff (p*L) ((E * g^m) * (1+X^p)^(D-m))
  have he : S (N*p) = ∑ m ∈ range (D+1), summand m := by
    unfold S
    rw [show 3*(N*p) = p*L by unfold L; ring, Bin,
      show 7*(N*p) = p*D by unfold D; ring, pow_mul, ← hg, add_pow, mul_sum, map_sum]
    apply sum_congr rfl
    intro m _
    rw [mul_pow, ← map_pow, ← map_natCast (C : ℤ →+* PS),
      show E * (C ((p:ℤ)^m) * g^m * (1+X^p)^(D-m) * C (D.choose m : ℤ)) =
        C ((p:ℤ)^m * (D.choose m : ℤ)) * ((E*g^m)*(1+X^p)^(D-m)) by rw [map_mul]; ring,
      coeff_C_mul]
  have hsample : A352276Dilation.sample p E = E := by
    ext t
    rw [A352276Dilation.sample, coeff_mk]
    exact A352276Periodic.coeff_scale ℤ hp hp5 t
  have hmain : summand 0 = S N := by
    unfold summand
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, Nat.sub_zero]
    rw [← expand_Bin p hp.ne_zero D]
    have hh := congrArg (coeff L) (A352276Dilation.sample_mul_expand p hp.ne_zero E (Bin D))
    rw [hsample, A352276Dilation.sample, coeff_mk] at hh
    rw [hh]
    simp [S, E, L, D, show 3*N+4*N = 7*N by omega]
  rw [he, sum_range_eq_add_Ico summand (Nat.succ_pos D), hmain, add_sub_cancel_left]
  apply Finset.dvd_sum
  intro m hm
  obtain ⟨hm1, hm2⟩ := mem_Ico.mp hm
  have hm0 : 0 < m := by omega
  unfold summand
  rw [scaled_coeff p hp.ne_zero L (D-m),
    short_sum (E*g^m) (hzero m hm0) (hdeg m hm0)]
  exact skew_sum_bound (a:=3) (b:=4) hp hp5 hr hN (by omega) _ (hskew m hm0)

end A352276Assembly

end

section

open PowerSeries

namespace A352276Assembly

private theorem map_E : PowerSeries.map (Int.castRingHom ℚ) (A352276Periodic.E ℤ) =
    A352276Periodic.E ℚ := by
  ext k
  rw [PowerSeries.coeff_map, A352276Periodic.coeff_E, A352276Periodic.coeff_E]
  split_ifs <;> norm_num

private theorem periodic_eq :
    A352276Periodic.E ℚ = (1-X^2)*A352276Catalan.Q := by
  let phi : PowerSeries ℚ := 1+X+X^2
  have h : phi * A352276Catalan.Q = 1 :=
    PowerSeries.mul_inv_cancel phi (by simp [phi])
  calc
    _ = A352276Periodic.E ℚ * (phi * A352276Catalan.Q) := by rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, A352276Periodic.E_mul_phi]

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : OMA.S_oeis_a352276.a n = (S n : ℚ) := by
  rw [OMA.S_oeis_a352276.a, if_neg (by omega),
    A352276Catalan.sum_coefficient_form n (3*n) hn, ← periodic_eq,
    show n+2*(3*n)=7*n by omega]
  change _ = Int.castRingHom ℚ (coeff (3*n) (A352276Periodic.E ℤ * Bin (7*n)))
  rw [← coeff_map, map_mul (PowerSeries.map (Int.castRingHom ℚ)), map_E]
  simp [A352276Catalan.B, Bin, PowerSeries.map_X]

theorem step_of_polynomials {p r N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r)
    (hN : p^(r-1) ∣ N) (g : Polynomial ℤ)
    (hg : Polynomial.C (p:ℤ)*g + (1+Polynomial.X^p) = (1+Polynomial.X)^p)
    (hP : ∀ m : ℕ, 0 < m → ∃ P : Polynomial ℤ,
      (1+Polynomial.X+Polynomial.X^2)*P=(1-Polynomial.X^2)*g^m ∧
      P.coeff 0=0 ∧ P.natDegree < p*m ∧
      ∀ t, t ≤ m → P.coeff (p*(m-t)) = -P.coeff (p*t)) :
    (p:ℤ)^(3*r) ∣ S (N*p) - S N := by
  have hpg : C (p:ℤ)*(g:PS) + (1+X^p) = (1+X)^p := by
    simpa only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_one] using congrArg (fun f : Polynomial ℤ => (f:PS)) hg
  have series_eq {m : ℕ} {P : Polynomial ℤ}
      (h : (1+Polynomial.X+Polynomial.X^2)*P=(1-Polynomial.X^2)*g^m) :
      A352276Periodic.E ℤ * (g:PS)^m = (P:PS) := by
    let phi : PS := 1+X+X^2
    have hphi : phi ≠ 0 := by
      intro hz
      have := congrArg (constantCoeff (R:=ℤ)) hz
      simp [phi] at this
    have hp' : phi*(P:PS) = (1-X^2)*(g:PS)^m := by
      simpa only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_X, Polynomial.coe_one] using congrArg (fun f : Polynomial ℤ => (f:PS)) h
    apply mul_left_cancel₀ hphi
    calc
      _ = (A352276Periodic.E ℤ * phi) * (g:PS)^m := by ring
      _ = _ := by rw [show A352276Periodic.E ℤ * phi = 1-X^2 from A352276Periodic.E_mul_phi ℤ, ← hp']
  apply step hp hp5 hr hN (g:PS) hpg
  · intro m hm
    obtain ⟨P, h, h0, _, _⟩ := hP m hm
    rw [series_eq h, Polynomial.coeff_coe, h0]
  · intro m hm t ht
    obtain ⟨P, h, _, hd, _⟩ := hP m hm
    rw [series_eq h, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hd (Nat.mul_le_mul_left p ht))
  · intro m hm t ht
    obtain ⟨P, h, _, _, hs⟩ := hP m hm
    simpa only [series_eq h, Polynomial.coeff_coe] using hs t (Finset.mem_Ico.mp ht).2.le

theorem congruence_of_step {p r n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (h : (p:ℤ)^(3*r) ∣ S ((n*p^(r-1))*p) - S (n*p^(r-1))) :
    ∃ z : ℤ, OMA.S_oeis_a352276.a (n*p^r) - OMA.S_oeis_a352276.a (n*p^(r-1)) =
      (p:ℚ)^(3*r)*z := by
  have he : n*p^r = (n*p^(r-1))*p := by
    conv_lhs => rw [show r=r-1+1 by omega, pow_succ]
    rw [mul_assoc]
  have h1 : 1 ≤ n*p^r := Nat.mul_pos hn (pow_pos hp.pos _)
  have h2 : 1 ≤ n*p^(r-1) := Nat.mul_pos hn (pow_pos hp.pos _)
  obtain ⟨z, hz⟩ := h
  refine ⟨z, ?_⟩
  rw [a_eq _ h1, a_eq _ h2, he]
  exact_mod_cast hz

end A352276Assembly

/-- Peter Bala's supercongruence for the cumulative ballot sum. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a352276.main := by
  intro p hp hp5 n r hn hr
  obtain ⟨g, hg, hP⟩ := A352276Poly.polynomial_family hp (by omega)
  have hN : p^(r-1) ∣ n*p^(r-1) := dvd_mul_left _ _
  exact A352276Assembly.congruence_of_step hp hn hr
    (A352276Assembly.step_of_polynomials hp hp5 hr hN g hg hP)

end
