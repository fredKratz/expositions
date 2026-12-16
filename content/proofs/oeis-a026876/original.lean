import OMAStatements.S_oeis_a026876
import Mathlib

/-!
# Weiner's algebraic equation for the generating function of A026876

Write d = n - 2k for the signed distance of the entry T(n,k) of Kimberling's triangle A026758
from the middle of row n. The column series at distance d are found in closed form from the
Catalan-type series c = 1 + X^2 c^2, the pair A = 1 + X^2 A + X^2 A B, B = 1 + X^2 A B and
E = 1 / (1 - X^2 A - X^2 c): they satisfy the same recursion as the triangle (`tri`).

The entries T(2n+1, n+1) sit at distance -1, whose column series is X E c. Hence the series
f(X^2) (`PowerSeries.expand 2`) equals g = E c. Eliminating A and then c from the three
quadratic relations gives X^2 times the quartic evaluated at (X^2, g), so the quartic vanishes
at (X^2, f(X^2)) and therefore at (X, f).
-/

namespace KimberlingA026876

open PowerSeries
open OMA.S_oeis_a026876

/-- The Catalan series over the rationals. -/
noncomputable def cat : PowerSeries ℚ := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

theorem cat_eq : cat = 1 + X * cat ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h
  unfold cat
  linear_combination -h

/-- A solution of `g = 1 + w g ^ 2` for every series `w` without constant term. -/
theorem exists_quad (w : PowerSeries ℚ) (hw : constantCoeff w = 0) :
    ∃ g : PowerSeries ℚ, g = 1 + w * g ^ 2 := by
  have ha : HasSubst w := HasSubst.of_constantCoeff_zero' hw
  have h := congrArg (PowerSeries.subst w) cat_eq
  have h1 : (1 : PowerSeries ℚ).subst w = 1 := by
    rw [← coe_substAlgHom ha, map_one]
  rw [subst_add ha, subst_mul ha, subst_pow ha, subst_X ha, h1] at h
  exact ⟨_, h⟩

/-- The algebraic series used to describe the columns of the triangle. -/
theorem exists_series : ∃ c A B E D : PowerSeries ℚ,
    c = 1 + X ^ 2 * c ^ 2 ∧ A = 1 + X ^ 2 * A + X ^ 2 * A * B ∧ B = 1 + X ^ 2 * A * B ∧
    B = (1 - X ^ 2) * A ∧ E * (1 - X ^ 2 * A - X ^ 2 * c) = 1 ∧
    D * (1 - X ^ 2 * A * B) = 1 := by
  obtain ⟨c, hc⟩ := exists_quad (X ^ 2) (by simp)
  set I : PowerSeries ℚ := (1 - X ^ 2)⁻¹ with hI
  have hI1 : (1 - X ^ 2) * I = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  obtain ⟨a, ha⟩ := exists_quad (X ^ 2 * I) (by simp)
  have hc0 : constantCoeff c = 1 := by
    have := congrArg constantCoeff hc
    simpa using this
  have ha0 : constantCoeff a = 1 := by
    have := congrArg constantCoeff ha
    simpa using this
  have hI0 : constantCoeff I = 1 := by
    have := congrArg constantCoeff hI1
    simpa using this
  refine ⟨c, a * I, a, (1 - X ^ 2 * (a * I) - X ^ 2 * c)⁻¹, (1 - X ^ 2 * (a * I) * a)⁻¹,
    hc, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination ha + a * hI1
  · linear_combination ha
  · linear_combination (-a) * hI1
  · exact PowerSeries.inv_mul_cancel _ (by simp)
  · exact PowerSeries.inv_mul_cancel _ (by simp)


/-- Path weights on the nonnegative side: alternate the factors `X * A` and `X * B`. -/
noncomputable def rho (A B : PowerSeries ℚ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | j + 1 => rho A B j * X * (if j % 2 = 0 then A else B)

theorem rho_rec (A B : PowerSeries ℚ) (hA : A = 1 + X ^ 2 * A + X ^ 2 * A * B)
    (hB : B = 1 + X ^ 2 * A * B) (i : ℕ) :
    rho A B (i + 1) = X * (rho A B i + rho A B (i + 2)) +
      (if (i + 1) % 2 = 1 then X ^ 2 * rho A B (i + 1) else 0) := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have h1 : (i + 1) % 2 = 1 := by omega
    simp only [rho, h, h1, if_true]
    simp only [show ¬ ((1 : ℕ) = 0) by decide, if_false]
    linear_combination (rho A B i * X) * hA
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp only [rho, h, h1, if_true]
    simp only [show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((0 : ℕ) = 1) by decide, if_false]
    linear_combination (rho A B i * X) * hB

theorem rho_odd (A B : PowerSeries ℚ) (m : ℕ) :
    rho A B (2 * m + 1) = (X ^ 2 * A * B) ^ m * (X * A) := by
  induction m with
  | zero => simp [rho]
  | succ m ih =>
    have e : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by ring
    have h1 : (2 * m + 1 + 1) % 2 = 0 := by omega
    have h2 : ¬ ((2 * m + 1) % 2 = 0) := by omega
    rw [e, rho, rho, if_pos h1, if_neg h2, ih]
    ring

/-- The generating series of the column at signed distance `d` from the middle. -/
noncomputable def Phi (c A B E : PowerSeries ℚ) (d : ℤ) : PowerSeries ℚ :=
  if 0 ≤ d then E * rho A B d.toNat else E * (X * c) ^ (-d).toNat

theorem Phi_nat (c A B E : PowerSeries ℚ) (j : ℕ) : Phi c A B E (j : ℤ) = E * rho A B j := by
  simp [Phi]

theorem Phi_neg (c A B E : PowerSeries ℚ) (e : ℕ) :
    Phi c A B E (-(e : ℤ)) = E * (X * c) ^ e := by
  cases e with
  | zero => simp [Phi, rho]
  | succ e =>
    have h : ¬ ((0 : ℤ) ≤ -((e + 1 : ℕ) : ℤ)) := by omega
    simp only [Phi, if_neg h, neg_neg, Int.toNat_natCast]

theorem Phi_rec (c A B E : PowerSeries ℚ)
    (hc : c = 1 + X ^ 2 * c ^ 2) (hA : A = 1 + X ^ 2 * A + X ^ 2 * A * B)
    (hB : B = 1 + X ^ 2 * A * B) (hE : E * (1 - X ^ 2 * A - X ^ 2 * c) = 1) (d : ℤ) :
    Phi c A B E d = (if d = 0 then 1 else 0) + X * (Phi c A B E (d - 1) + Phi c A B E (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * Phi c A B E d else 0) := by
  obtain ⟨m, rfl | rfl⟩ := d.eq_nat_or_neg
  · cases m with
    | zero =>
      have e1 : ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
      have e2 : ((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
      rw [e1, e2, Phi_nat, Phi_nat, Phi_neg]
      simp [rho]
      linear_combination hE
    | succ i =>
      have e1 : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by push_cast; ring
      have e2 : ((i + 1 : ℕ) : ℤ) + 1 = ((i + 2 : ℕ) : ℤ) := by push_cast; ring
      have e0 : ¬ (((i + 1 : ℕ) : ℤ) = 0) := by omega
      have hr := rho_rec A B hA hB i
      rw [e1, e2, Phi_nat, Phi_nat, Phi_nat, if_neg e0]
      by_cases h : (i + 1) % 2 = 1
      · have h' : ((i + 1 : ℕ) : ℤ) % 2 = 1 ∧ 1 ≤ ((i + 1 : ℕ) : ℤ) := by omega
        rw [if_pos h] at hr
        rw [if_pos h']
        linear_combination E * hr
      · have h' : ¬ (((i + 1 : ℕ) : ℤ) % 2 = 1 ∧ 1 ≤ ((i + 1 : ℕ) : ℤ)) := by omega
        rw [if_neg h] at hr
        rw [if_neg h']
        linear_combination E * hr
  · cases m with
    | zero =>
      have e1 : -((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
      have e2 : -((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
      have e3 : -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) := by norm_num
      rw [e1, e2, e3, Phi_nat, Phi_nat, Phi_neg]
      simp [rho]
      linear_combination hE
    | succ e =>
      have e1 : -((e + 1 : ℕ) : ℤ) - 1 = -((e + 2 : ℕ) : ℤ) := by push_cast; ring
      have e2 : -((e + 1 : ℕ) : ℤ) + 1 = -((e : ℕ) : ℤ) := by push_cast; ring
      have e0 : ¬ (-((e + 1 : ℕ) : ℤ) = 0) := by omega
      have h' : ¬ ((-((e + 1 : ℕ) : ℤ)) % 2 = 1 ∧ 1 ≤ -((e + 1 : ℕ) : ℤ)) := by omega
      rw [e1, e2, Phi_neg, Phi_neg, Phi_neg, if_neg e0, if_neg h']
      linear_combination (E * (X * c) ^ e * X) * hc

section Columns

variable (F : ℤ → PowerSeries ℚ)

theorem co0
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) + X * (F (d - 1) + F (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0)) (d : ℤ) :
    coeff 0 (F d) = if d = 0 then 1 else 0 := by
  have h := congrArg (coeff 0) (hF d)
  rw [h]
  split_ifs <;> simp

theorem co1
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) + X * (F (d - 1) + F (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0)) (d : ℤ) :
    coeff 1 (F d) = (if d = 1 then 1 else 0) + (if d = -1 then 1 else 0) := by
  have h := congrArg (coeff 1) (hF d)
  have hX : ∀ p : PowerSeries ℚ, coeff 1 (X * p) = coeff 0 p := fun p => coeff_succ_X_mul 0 p
  have hX2 : ∀ p : PowerSeries ℚ, coeff 1 (X ^ 2 * p) = 0 := fun p => by
    rw [coeff_X_pow_mul']; simp
  have hi : coeff 1 ((if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0) : PowerSeries ℚ) = 0 := by
    split_ifs
    · exact hX2 _
    · simp
  have hj : coeff 1 ((if d = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  have e1 : d - 1 = 0 ↔ d = 1 := by omega
  have e2 : d + 1 = 0 ↔ d = -1 := by omega
  rw [h, map_add, map_add, hX, map_add, co0 F hF, co0 F hF, hi, hj]
  simp only [e1, e2]
  ring

theorem co2
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) + X * (F (d - 1) + F (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0)) (n : ℕ) (d : ℤ) :
    coeff (n + 2) (F d) = coeff (n + 1) (F (d - 1)) + coeff (n + 1) (F (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then coeff n (F d) else 0) := by
  have h := congrArg (coeff (n + 2)) (hF d)
  have hX : ∀ p : PowerSeries ℚ, coeff (n + 2) (X * p) = coeff (n + 1) p :=
    fun p => coeff_succ_X_mul (n + 1) p
  have hX2 : ∀ p : PowerSeries ℚ, coeff (n + 2) (X ^ 2 * p) = coeff n p := fun p => by
    rw [coeff_X_pow_mul']; simp
  have hi : coeff (n + 2) ((if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0) : PowerSeries ℚ) =
      if d % 2 = 1 ∧ 1 ≤ d then coeff n (F d) else 0 := by
    split_ifs
    · exact hX2 _
    · simp
  have hj : coeff (n + 2) ((if d = 0 then 1 else 0) : PowerSeries ℚ) = 0 := by
    split_ifs <;> simp [coeff_one]
  rw [h, map_add, map_add, hX, map_add, hi, hj]
  ring

theorem tri
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) + X * (F (d - 1) + F (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0)) (n : ℕ) :
    ∀ k : ℤ, ((triangle n k : ℕ) : ℚ) = coeff n (F ((n : ℤ) - 2 * k)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro k
    rw [co0 F hF]
    by_cases hk : k = 0
    · subst hk; simp [triangle]
    · have h : ¬ (((0 : ℕ) : ℤ) - 2 * k = 0) := by omega
      rw [if_neg h]
      simp [triangle, hk]
  | one =>
    intro k
    rw [co1 F hF]
    by_cases hk : k = 0
    · subst hk; simp [triangle]
    · by_cases hk1 : k = 1
      · subst hk1; simp [triangle]
      · have h1 : ¬ (((1 : ℕ) : ℤ) - 2 * k = 1) := by omega
        have h2 : ¬ (((1 : ℕ) : ℤ) - 2 * k = -1) := by omega
        rw [if_neg h1, if_neg h2]
        simp [triangle, hk, hk1]
  | more n ih0 ih1 =>
    intro k
    have e1 : ((n + 2 : ℕ) : ℤ) - 2 * k - 1 = ((n + 1 : ℕ) : ℤ) - 2 * k := by push_cast; ring
    have e2 : ((n + 2 : ℕ) : ℤ) - 2 * k + 1 = ((n + 1 : ℕ) : ℤ) - 2 * (k - 1) := by
      push_cast; ring
    have e3 : ((n + 2 : ℕ) : ℤ) - 2 * k = (n : ℤ) - 2 * (k - 1) := by push_cast; ring
    rw [co2 F hF, e1, e2, ← ih1 k, ← ih1 (k - 1)]
    simp only [triangle]
    by_cases h : n % 2 = 1 ∧ 2 * k ≤ ((n + 1 : ℕ) : ℤ)
    · have h' : (((n + 2 : ℕ) : ℤ) - 2 * k) % 2 = 1 ∧ 1 ≤ ((n + 2 : ℕ) : ℤ) - 2 * k := by omega
      rw [if_pos h, if_pos h', e3, ← ih0 (k - 1)]
      push_cast; ring
    · have h' : ¬ ((((n + 2 : ℕ) : ℤ) - 2 * k) % 2 = 1 ∧ 1 ≤ ((n + 2 : ℕ) : ℤ) - 2 * k) := by
        omega
      rw [if_neg h, if_neg h']
      push_cast; ring

theorem par
    (hF : ∀ d, F d = (if d = 0 then 1 else 0) + X * (F (d - 1) + F (d + 1)) +
      (if d % 2 = 1 ∧ 1 ≤ d then X ^ 2 * F d else 0)) (n : ℕ) :
    ∀ d : ℤ, ((n : ℤ) - d) % 2 = 1 → coeff n (F d) = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro d hd
    rw [co0 F hF, if_neg (by omega)]
  | one =>
    intro d hd
    rw [co1 F hF, if_neg (by omega), if_neg (by omega), add_zero]
  | more n ih0 ih1 =>
    intro d hd
    rw [co2 F hF, ih1 (d - 1) (by omega), ih1 (d + 1) (by omega)]
    split_ifs
    · rw [ih0 d (by omega)]; ring
    · ring

end Columns


end KimberlingA026876

open PowerSeries OMA.S_oeis_a026876 KimberlingA026876 in
theorem OMA.solution : type_of% @OMA.S_oeis_a026876.main := by
  obtain ⟨c, A, B, E, D, hc, hA, hB, hBA, hE, hD⟩ := exists_series
  have hF := Phi_rec c A B E hc hA hB hE
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  -- the series f(X^2) is E * c
  have hg : expand 2 h2 f = E * c := by
    ext n
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have e1 : ((2 * m + 1 : ℕ) : ℤ) - 2 * ((m : ℤ) + 1) = -((1 : ℕ) : ℤ) := by
        push_cast; ring
      have e2 : coeff (2 * m + 1) (X * (E * c)) = coeff (2 * m) (E * c) :=
        coeff_succ_X_mul (2 * m) (E * c)
      rw [coeff_expand_mul, ← e2]
      simp only [f, coeff_mk, a]
      rw [tri _ hF, e1, Phi_neg]
      congr 1
      ring
    · have e2 : coeff (2 * m + 1 + 1) (X * (E * c)) = coeff (2 * m + 1) (E * c) :=
        coeff_succ_X_mul (2 * m + 1) (E * c)
      have e3 : X * (E * c) = Phi c A B E (-((1 : ℕ) : ℤ)) := by
        rw [Phi_neg]; ring
      rw [coeff_expand_of_not_dvd 2 h2 f (by omega), ← e2, e3]
      exact (par _ hF _ _ (by omega)).symm
  -- elimination
  set q : PowerSeries ℚ := X ^ 2 with hq
  set g : PowerSeries ℚ := E * c with hgd
  have hR2 : (1 - q) * A = 1 + q * (1 - q) * A ^ 2 := by
    linear_combination hB - (1 - q * A) * hBA
  have hN : g * q * A = g * (1 - q * c) - c := by
    linear_combination (-c) * hE
  have hR : (1 - q) * (g * (1 - q * c) - c) * g - q * g ^ 2 -
      (1 - q) * (g * (1 - q * c) - c) ^ 2 = 0 := by
    rw [← hN]
    linear_combination (q * g ^ 2) * hR2
  have hlin : (-g ^ 2 * q ^ 3 - 2 * g * q ^ 2 + 2 * g * q - q + 1) +
      ((q - 1) * (g * q + 1)) * c = 0 := by
    linear_combination q * hR + ((q - 1) * (g * q + 1) ^ 2) * hc
  have hqP : q * (q ^ 6 * g ^ 4 + q ^ 3 * (4 * q - 1) * (q - 1) * g ^ 3 +
      q * (q - 1) * (6 * q ^ 2 - 6 * q + 1) * g ^ 2 +
      (4 * q - 1) * (q - 1) ^ 2 * g + (q - 1) ^ 2) = 0 := by
    linear_combination (q * (-g ^ 2 * q ^ 3 - 2 * g * q ^ 2 + 2 * g * q - q + 1) +
      (q - 1) * (g * q + 1) - q * ((q - 1) * (g * q + 1)) * c) * hlin -
      ((q - 1) * (g * q + 1)) ^ 2 * hc
  have hq0 : q ≠ 0 := by
    rw [hq]; exact pow_ne_zero 2 X_ne_zero
  have hP := (mul_eq_zero.mp hqP).resolve_left hq0
  have hexp : expand 2 h2 (X ^ 6 * f ^ 4 + X ^ 3 * (4 * X - 1) * (X - 1) * f ^ 3 +
      X * (X - 1) * (6 * X ^ 2 - 6 * X + 1) * f ^ 2 +
      (4 * X - 1) * (X - 1) ^ 2 * f + (X - 1) ^ 2) = 0 := by
    simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat, expand_X, hg]
    linear_combination hP
  ext n
  have h := congrArg (coeff (2 * n)) hexp
  rw [coeff_expand_mul] at h
  simpa using h
