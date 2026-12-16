import OMAStatements.S_oeis_a258219
import Mathlib

namespace A258219V2

open OMA.S_oeis_a258219 PowerSeries


theorem paths_zero_zero (k : ℕ) (b : Bool) : paths k 0 0 b = 1 := by
  rw [paths]

theorem paths_succ_zero (k n : ℕ) (b : Bool) : paths k (n + 1) 0 b = paths k n 1 true := by
  rw [paths]

theorem paths_zero_succ (k h : ℕ) (b : Bool) :
    paths k 0 (h + 1) b = (if b then peak k 0 (h + 1) else 1) * paths k 0 h false := by
  rw [paths]
  simp

theorem paths_succ_succ (k j h : ℕ) (b : Bool) :
    paths k (j + 1) (h + 1) b =
      (if b then peak k (j + 1) (h + 1) else 1) * paths k (j + 1) h false + paths k j (h + 2) true := by
  rw [paths]

/-- Weight of the prefixes with `d` down steps ending at height `h`, no pending peak. -/
noncomputable def F (k d h : ℕ) : ℚ := paths k d h false

theorem paths_true (k m j : ℕ) :
    paths k m (j + 1) true = F k m (j + 1) + (peak k m (j + 1) - 1) * F k m j := by
  unfold F
  cases m with
  | zero =>
    rw [paths_zero_succ, paths_zero_succ]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring
  | succ m =>
    rw [paths_succ_succ, paths_succ_succ]
    simp only [if_true, Bool.false_eq_true, if_false]
    ring

theorem F_zero (k h : ℕ) : F k 0 h = 1 := by
  unfold F
  induction h with
  | zero => exact paths_zero_zero k false
  | succ h ih =>
    rw [paths_zero_succ, ih]
    simp

theorem F_succ_zero (k d : ℕ) :
    F k (d + 1) 0 = F k d 1 + ((k : ℚ) + 2 * d) * F k d 0 := by
  have h1 : F k (d + 1) 0 = paths k d 1 true := paths_succ_zero k d false
  rw [h1, show (1 : ℕ) = 0 + 1 from rfl, paths_true]
  unfold peak
  push_cast
  ring

theorem F_succ_succ (k d h : ℕ) :
    F k (d + 1) (h + 1) =
      F k (d + 1) h + F k d (h + 2) + ((k : ℚ) + 2 * d / ((h : ℚ) + 2)) * F k d (h + 1) := by
  have h1 : F k (d + 1) (h + 1) = F k (d + 1) h + paths k d (h + 2) true := by
    unfold F
    rw [paths_succ_succ]
    simp
  rw [h1, show h + 2 = (h + 1) + 1 from rfl, paths_true]
  have hh : ((h : ℚ) + 2) ≠ 0 := by positivity
  unfold peak
  push_cast
  field_simp
  ring


/-- The Riccati operator `2 x^2 V' + 1 + (b x - 1) V + c x V^2`. -/
noncomputable def ric (b c : ℚ) (V : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  2 * (X ^ 2 * derivative ℚ V) + 1 + C b * (X * V) - V + C c * (X * (V * V))

theorem two_eq_C : (2 : ℚ⟦X⟧) = C 2 := (map_ofNat C 2).symm

theorem coeff_X2D (V : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) (X ^ 2 * derivative ℚ V) = (n : ℚ) * coeff n V := by
  cases n with
  | zero => simp [coeff_X_pow_mul']
  | succ m =>
    rw [show m + 1 + 1 = m + 2 by ring, coeff_X_pow_mul, coeff_derivative]
    push_cast <;> ring

theorem coeff_ric_zero (b c : ℚ) (V : ℚ⟦X⟧) : coeff 0 (ric b c V) = 1 - coeff 0 V := by
  unfold ric
  rw [two_eq_C]
  simp [coeff_X_pow_mul']

theorem coeff_ric_succ (b c : ℚ) (V : ℚ⟦X⟧) (n : ℕ) :
    coeff (n + 1) (ric b c V) = (2 * (n : ℚ) + b) * coeff n V - coeff (n + 1) V
      + c * ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, coeff q.1 V * coeff q.2 V := by
  unfold ric
  rw [two_eq_C]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X2D, coeff_succ_X_mul, coeff_one,
    Nat.add_one_ne_zero, if_false]
  rw [coeff_mul]
  ring

theorem coeff_identity (kq : ℚ) (F : ℚ⟦X⟧) (h d : ℕ) (hd : X ^ (d + 2) ∣ ric kq 1 F) :
    ((h : ℚ) + 2) * coeff (d + 1) (F ^ (h + 2)) =
      ((h : ℚ) + 2) * coeff (d + 1) (F ^ (h + 1)) + ((h : ℚ) + 2) * coeff d (F ^ (h + 3))
        + ((h : ℚ) + 2) * kq * coeff d (F ^ (h + 2)) + 2 * d * coeff d (F ^ (h + 2)) := by
  have hE : (2 : ℚ) • (X ^ 2 * derivative ℚ (F ^ (h + 2))) + ((h : ℚ) + 2) • F ^ (h + 1)
      + (((h : ℚ) + 2) * kq) • (X * F ^ (h + 2)) + ((h : ℚ) + 2) • (X * F ^ (h + 3))
      - ((h : ℚ) + 2) • F ^ (h + 2) = ((h : ℚ) + 2) • (F ^ (h + 1) * ric kq 1 F) := by
    rw [derivative_pow, show h + 2 - 1 = h + 1 by omega]
    unfold ric
    simp only [smul_eq_C_mul, map_add, map_mul, map_natCast, map_ofNat, map_one, Nat.cast_add,
      Nat.cast_ofNat]
    ring
  have hz : coeff (d + 1) (((h : ℚ) + 2) • (F ^ (h + 1) * ric kq 1 F)) = 0 := by
    rw [coeff_smul, X_pow_dvd_iff.mp (hd.mul_left _) (d + 1) (by omega), smul_zero]
  rw [← hE] at hz
  simp only [map_add, map_sub, coeff_smul, smul_eq_mul, coeff_X2D, coeff_succ_X_mul] at hz
  linear_combination -hz


theorem coeff_G (k n : ℕ) : coeff n (G k) = F k n 0 := by
  unfold G F
  rw [coeff_mk]

theorem joint (k : ℕ) :
    ∀ d, X ^ (d + 1) ∣ ric k 1 (G k) ∧ ∀ h, F k d h = coeff d (G k ^ (h + 1)) := by
  intro d
  induction d with
  | zero =>
    refine ⟨?_, fun h => ?_⟩
    · rw [zero_add, pow_one, X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, coeff_ric_zero,
        coeff_G, F_zero, sub_self]
    · rw [F_zero, coeff_zero_eq_constantCoeff_apply, map_pow, ← coeff_zero_eq_constantCoeff_apply,
        coeff_G, F_zero, one_pow]
  | succ d ih =>
    obtain ⟨hdvd, hp⟩ := ih
    have hdvd' : X ^ (d + 1 + 1) ∣ ric k 1 (G k) := by
      rw [X_pow_dvd_iff]
      intro m hm
      rcases Nat.lt_or_ge m (d + 1) with hm' | hm'
      · exact X_pow_dvd_iff.mp hdvd m hm'
      · obtain rfl : m = d + 1 := by omega
        rw [coeff_ric_succ, coeff_G k d, coeff_G k (d + 1), F_succ_zero, hp 1, pow_succ, pow_one,
          coeff_mul]
        ring
    refine ⟨hdvd', fun h => ?_⟩
    induction h with
    | zero => rw [zero_add, pow_one, coeff_G]
    | succ h ihh =>
      have key := coeff_identity (k : ℚ) (G k) h d hdvd'
      rw [F_succ_succ, ihh, hp (h + 2), hp (h + 1), show h + 1 + 1 = h + 2 by ring,
        show h + 2 + 1 = h + 3 by ring]
      have hh : ((h : ℚ) + 2) ≠ 0 := by positivity
      have e : ((h : ℚ) + 2) * (2 * (d : ℚ) / ((h : ℚ) + 2)) = 2 * d :=
        mul_div_cancel₀ (2 * (d : ℚ)) hh
      apply mul_left_cancel₀ hh
      linear_combination (-1 : ℚ) * key + coeff d (G k ^ (h + 2)) * e

theorem riccati (k : ℕ) : ric k 1 (G k) = 0 := by
  refine PowerSeries.ext fun n => ?_
  rw [map_zero]
  exact X_pow_dvd_iff.mp (joint k n).1 n (by omega)


def alphaQ (k i : ℕ) : ℚ := (numer k i : ℚ)

def Bc (k i : ℕ) : ℚ := if i % 2 = 0 then (k : ℚ) else 2 - k

def Cc (k i : ℕ) : ℚ := if i % 2 = 0 then (i : ℚ) + 1 else (k : ℚ) + i

theorem alpha_eq (k i : ℕ) : alphaQ k i = Bc k i + Cc k i := by
  unfold alphaQ numer Bc Cc
  split_ifs <;> push_cast <;> ring

theorem Bc_succ (k i : ℕ) : Bc k (i + 1) = 2 - Bc k i := by
  unfold Bc
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [if_neg (by omega : ¬ (i + 1) % 2 = 0), if_pos h]
  · rw [if_pos (by omega : (i + 1) % 2 = 0), if_neg (by omega : ¬ i % 2 = 0)]
    ring

theorem Cc_succ (k i : ℕ) : Cc k (i + 1) = alphaQ k i := by
  unfold Cc alphaQ numer
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [if_neg (by omega : ¬ (i + 1) % 2 = 0), if_pos h]
    push_cast <;> ring
  · rw [if_pos (by omega : (i + 1) % 2 = 0), if_neg (by omega : ¬ i % 2 = 0)]
    push_cast <;> ring

theorem alpha_pos (k i : ℕ) : 0 < alphaQ k i := by
  unfold alphaQ numer
  split_ifs <;> positivity

theorem step (b c : ℚ) (V W : ℚ⟦X⟧) (hV0 : constantCoeff V = 1) (hR : ric b c V = 0)
    (ha : b + c ≠ 0) (hW : W = C (b + c)⁻¹ * mk (fun n => coeff (n + 1) (1 - V⁻¹))) :
    constantCoeff W = 1 ∧ ric (2 - b) (b + c) W = 0 ∧ V = (1 - C (b + c) * X * W)⁻¹ := by
  have hVinv : V * V⁻¹ = 1 := PowerSeries.mul_inv_cancel V (by rw [hV0]; exact one_ne_zero)
  have hc0 : constantCoeff (1 - V⁻¹) = 0 := by
    rw [map_sub, map_one, constantCoeff_inv, hV0, inv_one, sub_self]
  have hXW : X * mk (fun n => coeff (n + 1) (1 - V⁻¹)) = 1 - V⁻¹ := by
    rw [← sub_const_eq_X_mul_shift, hc0, map_zero, sub_zero]
  have hU : 1 - C (b + c) * X * W = V⁻¹ := by
    have e : C (b + c) * X * W =
        C ((b + c) * (b + c)⁻¹) * (X * mk (fun n => coeff (n + 1) (1 - V⁻¹))) := by
      rw [hW, map_mul]
      ring
    rw [e, mul_inv_cancel₀ ha, map_one, one_mul, hXW]
    ring
  have h2 : V * (1 - C (b + c) * X * W) = 1 := by
    rw [hU]
    exact hVinv
  have hv1 : coeff 1 V = b + c := by
    have h1 := coeff_ric_succ b c V 0
    rw [hR, map_zero] at h1
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      coeff_zero_eq_constantCoeff_apply, hV0, zero_add, Nat.cast_zero, mul_zero, mul_one] at h1
    linarith
  have hW0 : constantCoeff W = 1 := by
    have h3 := congrArg (coeff (0 + 1)) h2
    have e : V * (1 - C (b + c) * X * W) = V - C (b + c) * (X * (V * W)) := by ring
    rw [e, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul,
      hV0, coeff_one, zero_add, hv1] at h3
    simp only [one_ne_zero, if_false, one_mul] at h3
    have h4 : (b + c) * constantCoeff W = (b + c) * 1 := by linarith
    exact mul_left_cancel₀ ha h4
  refine ⟨hW0, ?_, ?_⟩
  · have hlei : V * derivative ℚ (1 - C (b + c) * X * W) + (1 - C (b + c) * X * W) * derivative ℚ V = 0 := by
      have := congrArg (derivative ℚ) h2
      rw [Derivation.leibniz, derivative_one, smul_eq_mul, smul_eq_mul] at this
      exact this
    have hDU : derivative ℚ (1 - C (b + c) * X * W) = -(C (b + c) * (W + X * derivative ℚ W)) := by
      simp only [map_sub, derivative_one, Derivation.leibniz, derivative_X, derivative_C,
        smul_eq_mul]
      ring
    have hDV : derivative ℚ V = -V ^ 2 * derivative ℚ (1 - C (b + c) * X * W) := by
      linear_combination (-(derivative ℚ V)) * h2 + V * hlei
    have hDV' : derivative ℚ V = V ^ 2 * C (b + c) * (W + X * derivative ℚ W) := by
      rw [hDV, hDU]
      ring
    have hA : (C (b + c) : ℚ⟦X⟧) = C b + C c := map_add C b c
    have hC2 : (C (2 - b) : ℚ⟦X⟧) = 2 - C b := by rw [map_sub, map_ofNat]
    have hmain : C (b + c) * X * ric (2 - b) (b + c) W = 0 := by
      unfold ric at hR ⊢
      rw [hC2]
      linear_combination (1 - C (b + c) * X * W) ^ 2 * hR
        + (-2 * X ^ 2 * (1 - C (b + c) * X * W) ^ 2) * hDV'
        + (-(2 * X ^ 2 * C (b + c) * (W + X * derivative ℚ W) * ((1 - C (b + c) * X * W) * V + 1)
            + C b * X * (1 - C (b + c) * X * W) - (1 - C (b + c) * X * W)
            + C c * X * ((1 - C (b + c) * X * W) * V + 1))) * h2
        + X * hA
    have hCX : (C (b + c) : ℚ⟦X⟧) * X ≠ 0 := by
      refine mul_ne_zero (fun h => ha ?_) X_ne_zero
      have := congrArg constantCoeff h
      rwa [constantCoeff_C, map_zero] at this
    exact (mul_eq_zero.mp hmain).resolve_left hCX
  · have hcc : constantCoeff (1 - C (b + c) * X * W) ≠ 0 := by
      rw [hU, constantCoeff_inv, hV0, inv_one]
      exact one_ne_zero
    exact ((PowerSeries.inv_eq_iff_mul_eq_one hcc).mpr h2).symm

/-- The tails of the continued fraction, defined backwards from `G`. -/
noncomputable def Sx (k : ℕ) : ℕ → ℚ⟦X⟧
  | 0 => G k
  | i + 1 => C (alphaQ k i)⁻¹ * mk (fun n => coeff (n + 1) (1 - (Sx k i)⁻¹))

theorem Sx_inv (k : ℕ) :
    ∀ i, constantCoeff (Sx k i) = 1 ∧ ric (Bc k i) (Cc k i) (Sx k i) = 0 := by
  intro i
  induction i with
  | zero =>
    refine ⟨?_, ?_⟩
    · show constantCoeff (G k) = 1
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_G, F_zero]
    · have hB : Bc k 0 = k := by simp [Bc]
      have hC : Cc k 0 = 1 := by simp [Cc]
      rw [hB, hC]
      exact riccati k
  | succ i ih =>
    obtain ⟨h0, hR⟩ := ih
    have ha : Bc k i + Cc k i ≠ 0 := by
      rw [← alpha_eq]
      exact (alpha_pos k i).ne'
    have hS := step (Bc k i) (Cc k i) (Sx k i) (Sx k (i + 1)) h0 hR ha
      (by rw [← alpha_eq]; rfl)
    refine ⟨hS.1, ?_⟩
    rw [Bc_succ, Cc_succ, alpha_eq]
    exact hS.2.1

theorem Sx_rec (k i : ℕ) : Sx k i = (1 - C (alphaQ k i) * X * Sx k (i + 1))⁻¹ := by
  obtain ⟨h0, hR⟩ := Sx_inv k i
  have ha : Bc k i + Cc k i ≠ 0 := by
    rw [← alpha_eq]
    exact (alpha_pos k i).ne'
  have hS := step (Bc k i) (Cc k i) (Sx k i) (Sx k (i + 1)) h0 hR ha
    (by rw [← alpha_eq]; rfl)
  rw [alpha_eq]
  exact hS.2.2


theorem tails_mul (k i : ℕ) : Sx k i * (1 - C (alphaQ k i) * X * Sx k (i + 1)) = 1 := by
  have hcc : constantCoeff (1 - C (alphaQ k i) * X * Sx k (i + 1)) ≠ 0 := by
    simp [constantCoeff_X]
  rw [Sx_rec k i]
  exact PowerSeries.inv_mul_cancel _ hcc

end A258219V2

open A258219V2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a258219.main := by
  intro k
  refine ⟨?_, ⟨Sx k, rfl, fun i => tails_mul k i⟩⟩
  have h := riccati k
  unfold ric at h
  rw [map_one] at h
  linear_combination h
