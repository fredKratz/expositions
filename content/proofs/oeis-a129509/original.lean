import OMAStatements.S_oeis_a129509
import Mathlib

namespace OMA.S_oeis_a129509

open PowerSeries BigOperators

/-! ### Part 1: Legendre-Delannoy Polynomials and 3-Term Recurrence in `ℚ[T]` -/

private noncomputable def qe (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C ((Nat.choose n k : ℚ) ^ 2) * Polynomial.X ^ k

private lemma qr (n k : ℕ) :
    (qe n).coeff k = (Nat.choose n k : ℚ) ^ 2 := by
  simp only [qe, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_pow (by norm_num)]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    simp [show k ≠ b by omega]

private lemma qq (n : ℕ) (hn : 1 ≤ n) :
    Polynomial.C ((n + 1 : ℕ) : ℚ) * qe (n + 1) =
      Polynomial.C ((2 * n + 1 : ℕ) : ℚ) * (1 + Polynomial.X) * qe n -
      Polynomial.C (n : ℚ) * (1 - Polynomial.X) ^ 2 * qe (n - 1) := by
  ext k
  have h1X : (1 + Polynomial.X : Polynomial ℚ) * qe n =
      qe n + Polynomial.X * qe n := by ring
  have hsq : (1 - Polynomial.X : Polynomial ℚ) ^ 2 * qe (n - 1) =
      qe (n - 1) - Polynomial.C 2 * (Polynomial.X * qe (n - 1)) +
        Polynomial.X ^ 2 * qe (n - 1) := by
    simp only [map_ofNat]; ring
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
      mul_assoc, Polynomial.coeff_C_mul, h1X, hsq,
      Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases k with
  | zero =>
      simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_pow_mul', show ¬ 2 ≤ 0 by omega,
        ↓reduceIte, qr, Nat.choose_zero_right, Nat.cast_one, one_pow]
      push_cast; ring
  | succ k =>
      cases k with
      | zero =>
          simp only [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul', show ¬ 2 ≤ 1 by omega,
            ↓reduceIte, qr, zero_add, Nat.choose_one_right, Nat.choose_zero_right, Nat.cast_one, one_pow]
          have hnm : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
            rw [Nat.cast_sub hn, Nat.cast_one]
          rw [hnm]; push_cast; ring
      | succ j =>
          simp only [Polynomial.coeff_X_mul, Polynomial.coeff_X_pow_mul', show 2 ≤ j + 2 by omega,
            ↓reduceIte, show j + 2 - 2 = j by omega, qr]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
          by_cases hgt : m + 2 < j + 2
          · rw [Nat.choose_eq_zero_of_lt (by omega : m + 2 < j + 2),
                Nat.choose_eq_zero_of_lt (by omega : m + 1 < j + 2),
                Nat.choose_eq_zero_of_lt (by omega : m + 1 < j + 1),
                Nat.choose_eq_zero_of_lt (by omega : m < j + 2),
                Nat.choose_eq_zero_of_lt (by omega : m < j + 1),
                Nat.choose_eq_zero_of_lt (by omega : m < j)]
            push_cast; ring
          · by_cases heq1 : j + 2 = m + 2
            · have hjm : m = j := by omega
              rw [hjm]
              rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : j + 1 < j + 2),
                  Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : j < j + 2),
                  Nat.choose_eq_zero_of_lt (by omega : j < j + 1), Nat.choose_self]
              push_cast; ring
            · by_cases heq2 : j + 2 = m + 1
              · have hjm : m = j + 1 := by omega
                subst hjm
                have h1 : Nat.choose (j + 3) (j + 2) = j + 3 := Nat.choose_succ_self_right (j + 2)
                have h2 : Nat.choose (j + 2) (j + 1) = j + 2 := Nat.choose_succ_self_right (j + 1)
                have h3 : Nat.choose (j + 1) j = j + 1 := Nat.choose_succ_self_right j
                rw [show j + 1 + 1 + 1 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega,
                    h1, Nat.choose_self, h2, Nat.choose_eq_zero_of_lt (by omega : j + 1 < j + 2),
                    Nat.choose_self, h3]
                push_cast; ring
              · -- General case: `j + 2 ≤ m`!
                have hjm : j + 2 ≤ m := by omega
                set D : ℚ := ((Nat.factorial (j + 2) : ℕ) : ℚ) * ((Nat.factorial (m - j) : ℕ) : ℚ)
                have hD0 : D ≠ 0 := mul_ne_zero
                  (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
                  (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
                have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0
                apply mul_left_cancel₀ hD2
                -- Express `D * C(...)` in terms of `m!` for all 6 binomial coefficients!
                have hc1 : D * (Nat.choose (m + 2) (j + 2) : ℚ) =
                    ((m + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((Nat.factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j + 2 ≤ m + 2 by omega)
                  have hsub : m + 2 - (j + 2) = m - j := by omega
                  rw [hsub] at h
                  have hq : (Nat.choose (m + 2) (j + 2) : ℚ) * D = ((Nat.factorial (m + 2) : ℕ) : ℚ) := by
                    simpa [D, mul_assoc] using (show ((Nat.choose (m + 2) (j + 2) * Nat.factorial (j + 2) * Nat.factorial (m - j) : ℕ) : ℚ) =
                      ((Nat.factorial (m + 2) : ℕ) : ℚ) by exact_mod_cast h)
                  rw [mul_comm, hq, Nat.factorial_succ, Nat.factorial_succ]
                  push_cast; ring
                have hc2 : D * (Nat.choose (m + 1) (j + 2) : ℚ) =
                    ((m + 1 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((Nat.factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j + 2 ≤ m + 1 by omega)
                  have hsub : m + 1 - (j + 2) = m - j - 1 := by omega
                  have hf : Nat.factorial (m - j) = (m - j) * Nat.factorial (m - j - 1) := by
                    rw [show m - j = (m - j - 1) + 1 by omega, Nat.factorial_succ, show m - j - 1 + 1 = m - j by omega]
                  rw [hsub] at h
                  have hq : (Nat.choose (m + 1) (j + 2) : ℚ) * ((Nat.factorial (j + 2) : ℕ) : ℚ) *
                      ((Nat.factorial (m - j - 1) : ℕ) : ℚ) = ((Nat.factorial (m + 1) : ℕ) : ℚ) := by
                    exact_mod_cast h
                  calc D * (Nat.choose (m + 1) (j + 2) : ℚ)
                    _ = ((m - j : ℕ) : ℚ) * ((Nat.choose (m + 1) (j + 2) : ℚ) *
                          ((Nat.factorial (j + 2) : ℕ) : ℚ) * ((Nat.factorial (m - j - 1) : ℕ) : ℚ)) := by
                          simp only [D, hf, Nat.cast_mul]; ring
                    _ = ((m - j : ℕ) : ℚ) * ((Nat.factorial (m + 1) : ℕ) : ℚ) := by rw [hq]
                    _ = ((m + 1 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((Nat.factorial m : ℕ) : ℚ) := by
                          rw [Nat.factorial_succ]; push_cast; ring
                have hc3 : D * (Nat.choose (m + 1) (j + 1) : ℚ) =
                    ((j + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((Nat.factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ m + 1 by omega)
                  have hsub : m + 1 - (j + 1) = m - j := by omega
                  rw [hsub] at h
                  have hq : (Nat.choose (m + 1) (j + 1) : ℚ) * ((Nat.factorial (j + 1) : ℕ) : ℚ) *
                      ((Nat.factorial (m - j) : ℕ) : ℚ) = ((Nat.factorial (m + 1) : ℕ) : ℚ) := by
                    exact_mod_cast h
                  calc D * (Nat.choose (m + 1) (j + 1) : ℚ)
                    _ = ((j + 2 : ℕ) : ℚ) * ((Nat.choose (m + 1) (j + 1) : ℚ) *
                          ((Nat.factorial (j + 1) : ℕ) : ℚ) * ((Nat.factorial (m - j) : ℕ) : ℚ)) := by
                          simp only [D, Nat.factorial_succ (j + 1), Nat.cast_mul]; ring
                    _ = ((j + 2 : ℕ) : ℚ) * ((Nat.factorial (m + 1) : ℕ) : ℚ) := by rw [hq]
                    _ = ((j + 2 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((Nat.factorial m : ℕ) : ℚ) := by
                          rw [Nat.factorial_succ]; push_cast; ring
                have hc4 : D * (Nat.choose m (j + 2) : ℚ) =
                    ((m - j : ℕ) : ℚ) * ((m - j - 1 : ℕ) : ℚ) * ((Nat.factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial hjm
                  have hsub : m - (j + 2) = m - j - 2 := by omega
                  have hf : Nat.factorial (m - j) = (m - j) * ((m - j - 1) * Nat.factorial (m - j - 2)) := by
                    have h1 : m - j = (m - j - 1) + 1 := by omega
                    have h2 : m - j - 1 = (m - j - 2) + 1 := by omega
                    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
                    conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
                  rw [hsub] at h
                  have hq : (Nat.choose m (j + 2) : ℚ) * ((Nat.factorial (j + 2) : ℕ) : ℚ) *
                      ((Nat.factorial (m - j - 2) : ℕ) : ℚ) = ((Nat.factorial m : ℕ) : ℚ) := by
                    exact_mod_cast h
                  calc D * (Nat.choose m (j + 2) : ℚ)
                    _ = ((m - j : ℕ) : ℚ) * ((m - j - 1 : ℕ) : ℚ) * ((Nat.choose m (j + 2) : ℚ) *
                          ((Nat.factorial (j + 2) : ℕ) : ℚ) * ((Nat.factorial (m - j - 2) : ℕ) : ℚ)) := by
                          simp only [D, hf, Nat.cast_mul]; ring
                    _ = ((m - j : ℕ) : ℚ) * ((m - j - 1 : ℕ) : ℚ) * ((Nat.factorial m : ℕ) : ℚ) := by rw [hq]
                have hc5 : D * (Nat.choose m (j + 1) : ℚ) =
                    ((j + 2 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((Nat.factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ m by omega)
                  have hsub : m - (j + 1) = m - j - 1 := by omega
                  have hf : Nat.factorial (m - j) = (m - j) * Nat.factorial (m - j - 1) := by
                    rw [show m - j = (m - j - 1) + 1 by omega, Nat.factorial_succ, show m - j - 1 + 1 = m - j by omega]
                  rw [hsub] at h
                  have hq : (Nat.choose m (j + 1) : ℚ) * ((Nat.factorial (j + 1) : ℕ) : ℚ) *
                      ((Nat.factorial (m - j - 1) : ℕ) : ℚ) = ((Nat.factorial m : ℕ) : ℚ) := by
                    exact_mod_cast h
                  calc D * (Nat.choose m (j + 1) : ℚ)
                    _ = ((j + 2 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((Nat.choose m (j + 1) : ℚ) *
                          ((Nat.factorial (j + 1) : ℕ) : ℚ) * ((Nat.factorial (m - j - 1) : ℕ) : ℚ)) := by
                          simp only [D, Nat.factorial_succ (j + 1), hf, Nat.cast_mul]; ring
                    _ = ((j + 2 : ℕ) : ℚ) * ((m - j : ℕ) : ℚ) * ((Nat.factorial m : ℕ) : ℚ) := by rw [hq]
                have hc6 : D * (Nat.choose m j : ℚ) =
                    ((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((Nat.factorial m : ℕ) : ℚ) := by
                  have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ m by omega)
                  have hq : (Nat.choose m j : ℚ) * ((Nat.factorial j : ℕ) : ℚ) *
                      ((Nat.factorial (m - j) : ℕ) : ℚ) = ((Nat.factorial m : ℕ) : ℚ) := by
                    exact_mod_cast h
                  calc D * (Nat.choose m j : ℚ)
                    _ = ((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((Nat.choose m j : ℚ) *
                          ((Nat.factorial j : ℕ) : ℚ) * ((Nat.factorial (m - j) : ℕ) : ℚ)) := by
                          simp only [D, Nat.factorial_succ (j + 1), Nat.factorial_succ j, Nat.cast_mul]; ring
                    _ = ((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ) * ((Nat.factorial m : ℕ) : ℚ) := by rw [hq]
                have hmj : ((m - j : ℕ) : ℚ) = (m : ℚ) - (j : ℚ) := by rw [Nat.cast_sub (by omega)]
                have hmj1 : ((m - j - 1 : ℕ) : ℚ) = (m : ℚ) - (j : ℚ) - 1 := by
                  rw [Nat.cast_sub (by omega), hmj, Nat.cast_one]
                rw [show m + 1 + 1 = m + 2 by omega]
                have hL : D ^ 2 * (((m + 2 : ℕ) : ℚ) * (Nat.choose (m + 2) (j + 2) : ℚ) ^ 2) =
                    ((m + 2 : ℕ) : ℚ) * (D * (Nat.choose (m + 2) (j + 2) : ℚ)) ^ 2 := by ring
                have hR : D ^ 2 * (((2 * (m + 1) + 1 : ℕ) : ℚ) *
                      ((Nat.choose (m + 1) (j + 2) : ℚ) ^ 2 + (Nat.choose (m + 1) (j + 1) : ℚ) ^ 2) -
                      ((m + 1 : ℕ) : ℚ) * ((Nat.choose m (j + 2) : ℚ) ^ 2 -
                        2 * (Nat.choose m (j + 1) : ℚ) ^ 2 + (Nat.choose m j : ℚ) ^ 2)) =
                    ((2 * (m + 1) + 1 : ℕ) : ℚ) *
                      ((D * (Nat.choose (m + 1) (j + 2) : ℚ)) ^ 2 + (D * (Nat.choose (m + 1) (j + 1) : ℚ)) ^ 2) -
                    ((m + 1 : ℕ) : ℚ) * ((D * (Nat.choose m (j + 2) : ℚ)) ^ 2 -
                      2 * (D * (Nat.choose m (j + 1) : ℚ)) ^ 2 + (D * (Nat.choose m j : ℚ)) ^ 2) := by ring
                rw [hL, hR, hc1, hc2, hc3, hc4, hc5, hc6, hmj1, hmj]
                push_cast; ring

/-! ### Part 2: Algebraic Identity in `PowerSeries (Polynomial ℚ)` -/

private lemma qm {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (f : PowerSeries R) (hf0 : coeff 0 f = 0) (hd : derivative R f = 0) :
    f = 0 := by
  apply ext; intro n
  cases n with
  | zero => simpa using hf0
  | succ n =>
      have h := congrArg (coeff n) hd
      rw [coeff_derivative, map_zero] at h
      have hne : ((n : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact (mul_eq_zero.mp h).resolve_right hne

private noncomputable def qb : PowerSeries (Polynomial ℚ) :=
  mk qe

private noncomputable def ql : PowerSeries (Polynomial ℚ) :=
  1 - PowerSeries.C (Polynomial.C 2 * (1 + Polynomial.X)) * PowerSeries.X +
    PowerSeries.C ((1 - Polynomial.X) ^ 2) * PowerSeries.X ^ 2

private lemma qf (f g : PowerSeries (Polynomial ℚ)) :
    derivative (Polynomial ℚ) (f * g) =
      f * derivative (Polynomial ℚ) g + g * derivative (Polynomial ℚ) f := by
  simp [Derivation.leibniz]

private lemma qn (f : PowerSeries (Polynomial ℚ)) (k : ℕ) :
    derivative (Polynomial ℚ) (f ^ k) =
      (k : PowerSeries (Polynomial ℚ)) * f ^ (k - 1) * derivative (Polynomial ℚ) f := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, qf, ih]
      cases k with
      | zero => simp
      | succ k =>
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
          ring

private lemma qo : ql * qb ^ 2 = 1 := by
  -- First prove `ql * Pseries' = (C (1 + T) - C ((1 - T)^2) * Y) * qb`!
  have hode : ql * derivative (Polynomial ℚ) qb =
      (PowerSeries.C (1 + Polynomial.X) - PowerSeries.C ((1 - Polynomial.X) ^ 2) * PowerSeries.X) * qb := by
    apply ext; intro n
    rw [ql, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, sub_mul, mul_assoc,
        map_add, map_sub, map_sub, coeff_C_mul, coeff_C_mul,
        coeff_C_mul, coeff_C_mul, coeff_derivative]
    cases n with
    | zero =>
        rw [coeff_zero_X_mul, coeff_zero_X_mul, coeff_X_pow_mul']
        simp only [show ¬ 2 ≤ 0 by omega, ↓reduceIte, mul_zero, sub_zero, add_zero,
          qb, coeff_mk, qe, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, zero_add, Nat.choose_self, Nat.choose_zero_right,
          Nat.cast_one, one_pow, pow_zero, pow_one, mul_one, map_one]
        ring
    | succ n =>
        rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_X_pow_mul']
        cases n with
        | zero =>
            simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, mul_zero, add_zero,
              coeff_derivative, qb, coeff_mk]
            have hrec := qq 1 (by omega)
            simp only [Nat.sub_self] at hrec
            have hleg0 : qe 0 = 1 := by simp [qe]
            have hleg1 : qe 1 = 1 + Polynomial.X := by
              simp [qe, Finset.sum_range_succ]
            rw [hleg1, hleg0] at hrec
            have h2 : Polynomial.C ((1 + 1 : ℕ) : ℚ) = 2 := by rw [map_natCast]; norm_num
            have h3 : Polynomial.C ((2 * 1 + 1 : ℕ) : ℚ) = 3 := by rw [map_natCast]; norm_num
            have h1 : Polynomial.C ((1 : ℕ) : ℚ) = 1 := by simp
            have hc2 : Polynomial.C (2 : ℚ) = 2 := by rw [map_ofNat]
            rw [h2, h3, h1] at hrec
            rw [hleg1, hleg0, hc2]
            push_cast
            linear_combination hrec
        | succ m =>
            simp only [show 2 ≤ m + 2 by omega, ↓reduceIte, show m + 2 - 2 = m by omega,
              coeff_derivative, qb, coeff_mk]
            have hrec := qq (m + 2) (by omega)
            simp only [show m + 2 - 1 = m + 1 by omega] at hrec
            have hc1 : Polynomial.C (((m + 2) + 1 : ℕ) : ℚ) = ((m + 3 : ℕ) : Polynomial ℚ) := by
              rw [map_natCast]
            have hc2 : Polynomial.C ((2 * (m + 2) + 1 : ℕ) : ℚ) = ((2 * m + 5 : ℕ) : Polynomial ℚ) := by
              rw [map_natCast]; congr 1
            have hc3 : Polynomial.C ((m + 2 : ℕ) : ℚ) = ((m + 2 : ℕ) : Polynomial ℚ) := by
              rw [map_natCast]
            rw [hc1, hc2, hc3] at hrec
            have hc2' : Polynomial.C (2 : ℚ) = 2 := by rw [map_ofNat]
            rw [hc2']
            push_cast at hrec ⊢
            linear_combination hrec
  have hd1 : derivative (Polynomial ℚ) (1 : PowerSeries (Polynomial ℚ)) = 0 := by
    simp
  have hdD : derivative (Polynomial ℚ) ql =
      -PowerSeries.C (Polynomial.C 2) *
        (PowerSeries.C (1 + Polynomial.X) - PowerSeries.C ((1 - Polynomial.X) ^ 2) * PowerSeries.X) := by
    simp only [ql, map_add, map_sub, hd1, qf,
      derivative_C, derivative_X, qn,
      mul_one, mul_zero, add_zero, zero_sub, Nat.reduceSub, pow_one]
    have h2 : ((2 : ℕ) : PowerSeries (Polynomial ℚ)) = PowerSeries.C (Polynomial.C 2) := by
      rw [← map_natCast PowerSeries.C, ← map_natCast Polynomial.C]
      norm_num
    rw [h2, map_mul PowerSeries.C, map_add PowerSeries.C, map_one]
    ring
  have hd0 : derivative (Polynomial ℚ) (ql * qb ^ 2 - 1) = 0 := by
    have hdp : derivative (Polynomial ℚ) (qb ^ 2) =
        PowerSeries.C (Polynomial.C 2) * qb * derivative (Polynomial ℚ) qb := by
      rw [sq, qf]
      have h2 : (2 : PowerSeries (Polynomial ℚ)) = PowerSeries.C (Polynomial.C 2) := by
        rw [show (2 : PowerSeries (Polynomial ℚ)) = ((2 : ℕ) : PowerSeries (Polynomial ℚ)) by norm_num,
            ← map_natCast PowerSeries.C, ← map_natCast Polynomial.C]; norm_num
      rw [← h2]; ring
    rw [map_sub, hd1, sub_zero, qf, hdp, hdD]
    linear_combination PowerSeries.C (Polynomial.C 2) * qb * hode
  have h0 : coeff 0 (ql * qb ^ 2 - 1) = 0 := by
    rw [map_sub, coeff_zero_eq_constantCoeff, map_mul, map_pow, map_one]
    have hD0 : constantCoeff ql = 1 := by
      simp [ql, map_add, map_sub, map_mul, map_pow, constantCoeff_X]
    have hP0 : constantCoeff qb = 1 := by
      rw [← coeff_zero_eq_constantCoeff]
      simp [qb, qe]
    rw [hD0, hP0]; ring
  exact sub_eq_zero.mp (qm _ h0 hd0)


/-! ### Part 3: Substitution Homomorphism `T ↦ X`, `Y ↦ -X` -/

private noncomputable abbrev qa (p : Polynomial ℚ) : PowerSeries ℚ :=
  Polynomial.aeval PowerSeries.X p

private noncomputable def qd (F : PowerSeries (Polynomial ℚ)) : PowerSeries ℚ :=
  mk fun m =>
    ∑ n ∈ Finset.range (m + 1), (-1 : ℚ) ^ n * coeff (m - n) (qa (coeff n F))

private lemma qc (F : PowerSeries (Polynomial ℚ)) (m : ℕ) :
    coeff m (qd F) =
      ∑ n ∈ Finset.range (m + 1), (-1 : ℚ) ^ n * coeff (m - n) (qa (coeff n F)) := by
  simp [qd]

private lemma qz (F G : PowerSeries (Polynomial ℚ)) :
    qd (F + G) = qd F + qd G := by
  apply ext; intro m
  simp only [map_add, qc, qa, mul_add, Finset.sum_add_distrib]

private lemma qy (F G : PowerSeries (Polynomial ℚ)) :
    qd (F - G) = qd F - qd G := by
  apply ext; intro m
  simp only [map_sub, qc, qa, mul_sub, Finset.sum_sub_distrib]

private lemma qt : qd 1 = 1 := by
  apply ext; intro m
  rw [qc, coeff_one, Finset.sum_range_succ']
  have hrest : ∑ n ∈ Finset.range m,
      (-1 : ℚ) ^ (n + 1) * coeff (m - (n + 1)) (qa (coeff (n + 1) 1)) = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [coeff_one, if_neg (by omega)]; simp [qa]
  rw [hrest, zero_add, coeff_one, if_pos rfl, pow_zero, one_mul, Nat.sub_zero]
  simp [qa, coeff_one]

private lemma qx (p : Polynomial ℚ) : qd (PowerSeries.C p) = qa p := by
  apply ext; intro m
  rw [qc, Finset.sum_range_succ']
  have hrest : ∑ n ∈ Finset.range m,
      (-1 : ℚ) ^ (n + 1) * coeff (m - (n + 1)) (qa (coeff (n + 1) (PowerSeries.C p))) = 0 := by
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [coeff_C, if_neg (by omega)]; simp [qa]
  rw [hrest, zero_add, coeff_zero_C, pow_zero, one_mul, Nat.sub_zero]

private lemma evalSub_X : qd PowerSeries.X = -PowerSeries.X := by
  apply ext; intro m
  rw [qc, map_neg, coeff_X]
  by_cases hm : 1 ≤ m
  · rw [Finset.sum_eq_single 1]
    · simp only [coeff_one_X, qa, map_one, pow_one, coeff_one]
      by_cases hm1 : m = 1
      · subst hm1; simp
      · rw [if_neg (by omega), if_neg (by omega), mul_zero, neg_zero]
    · intro n _ hne
      rw [coeff_X, if_neg hne]; simp [qa]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg (by omega), neg_zero]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn0 : n = 0 := by have := Finset.mem_range.mp hn; omega
    subst hn0; simp [qa]

private lemma qk (F G : PowerSeries (Polynomial ℚ)) :
    qd (F * G) = qd F * qd G := by
  apply ext; intro m
  rw [qc, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (qd F) * coeff b (qd G))]
  have hL : ∑ n ∈ Finset.range (m + 1),
      (-1 : ℚ) ^ n * coeff (m - n) (qa (coeff n (F * G))) =
      ∑ p ∈ (Finset.range (m + 1)).sigma (fun n => Finset.range (n + 1)),
        ∑ i ∈ Finset.range (m - p.1 + 1),
          (-1 : ℚ) ^ p.1 * (coeff i (qa (coeff p.2 F)) *
            coeff (m - p.1 - i) (qa (coeff (p.1 - p.2) G))) := by
    rw [← Finset.sum_sigma' (Finset.range (m + 1)) (fun n => Finset.range (n + 1))
      (fun n n1 => ∑ i ∈ Finset.range (m - n + 1),
        (-1 : ℚ) ^ n * (coeff i (qa (coeff n1 F)) *
          coeff (m - n - i) (qa (coeff (n - n1) G))))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a F * coeff b G)]
    dsimp only [qa]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n1 _ => ?_
    rw [map_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (qa (coeff n1 F)) *
            coeff j (qa (coeff (n - n1) G))), Finset.mul_sum]
  let S : Finset (ℕ × ℕ × ℕ) :=
    ((Finset.range (m + 1)) ×ˢ ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1)))).filter
      (fun t => t.1 + t.2.1 + t.2.2 ≤ m)
  let term (t : ℕ × ℕ × ℕ) : ℚ :=
    (-1 : ℚ) ^ (t.1 + t.2.1) * (coeff t.2.2 (qa (coeff t.1 F)) *
      coeff (m - t.1 - t.2.1 - t.2.2) (qa (coeff t.2.1 G)))
  have hLHS_eq : ∑ n ∈ Finset.range (m + 1),
      (-1 : ℚ) ^ n * coeff (m - n) (qa (coeff n (F * G))) = ∑ t ∈ S, term t := by
    have hL2 : ∑ p ∈ (Finset.range (m + 1)).sigma (fun n => Finset.range (n + 1)),
        ∑ i ∈ Finset.range (m - p.1 + 1),
          (-1 : ℚ) ^ p.1 * (coeff i (qa (coeff p.2 F)) *
            coeff (m - p.1 - i) (qa (coeff (p.1 - p.2) G))) =
        ∑ x ∈ ((Finset.range (m + 1)).sigma (fun n => Finset.range (n + 1))).sigma
            (fun p => Finset.range (m - p.1 + 1)),
          (-1 : ℚ) ^ x.1.1 * (coeff x.2 (qa (coeff x.1.2 F)) *
            coeff (m - x.1.1 - x.2) (qa (coeff (x.1.1 - x.1.2) G))) :=
      Finset.sum_sigma' _ _ _
    rw [hL, hL2]
    refine Finset.sum_nbij (fun x => (x.1.2, x.1.1 - x.1.2, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hx hy
      have h1 : x.1.2 = y.1.2 := congrArg Prod.fst hxy
      have h2 : x.1.1 - x.1.2 = y.1.1 - y.1.2 := congrArg (fun p => p.2.1) hxy
      have h3 : x.2 = y.2 := congrArg (fun p => p.2.2) hxy
      have h11 : x.1.1 = y.1.1 := by omega
      exact Sigma.ext (Sigma.ext h11 (heq_of_eq h1)) (heq_of_eq h3)
    · intro t ht
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨⟨⟨t.1 + t.2.1, t.1⟩, t.2.2⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · refine Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [term]
      have hadd : x.1.2 + (x.1.1 - x.1.2) = x.1.1 := by omega
      rw [hadd]
      congr 3; congr 1; omega
  have hRHS_eq : ∑ a ∈ Finset.range (m + 1),
      coeff a (qd F) * coeff (m - a) (qd G) = ∑ t ∈ S, term t := by
    have hR : ∑ a ∈ Finset.range (m + 1),
        coeff a (qd F) * coeff (m - a) (qd G) =
        ∑ x ∈ ((Finset.range (m + 1)).sigma (fun a => Finset.range (a + 1))).sigma
            (fun y => Finset.range (m - y.1 + 1)),
          ((-1 : ℚ) ^ x.1.2 * coeff (x.1.1 - x.1.2) (qa (coeff x.1.2 F))) *
            ((-1 : ℚ) ^ x.2 * coeff (m - x.1.1 - x.2) (qa (coeff x.2 G))) := by
      have hR1 : ∑ a ∈ Finset.range (m + 1),
          coeff a (qd F) * coeff (m - a) (qd G) =
          ∑ a ∈ Finset.range (m + 1), ∑ n1 ∈ Finset.range (a + 1), ∑ n2 ∈ Finset.range (m - a + 1),
            ((-1 : ℚ) ^ n1 * coeff (a - n1) (qa (coeff n1 F))) *
              ((-1 : ℚ) ^ n2 * coeff (m - a - n2) (qa (coeff n2 G))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [qc, qc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n1 _ => ?_
        rw [Finset.mul_sum]
      rw [hR1]
      rw [Finset.sum_sigma' (Finset.range (m + 1)) (fun a => Finset.range (a + 1))
        (fun a n1 => ∑ n2 ∈ Finset.range (m - a + 1),
          ((-1 : ℚ) ^ n1 * coeff (a - n1) (qa (coeff n1 F))) *
            ((-1 : ℚ) ^ n2 * coeff (m - a - n2) (qa (coeff n2 G))))]
      exact Finset.sum_sigma' _ _ _
    rw [hR]
    refine Finset.sum_nbij (fun x => (x.1.2, x.2, x.1.1 - x.1.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega, by omega⟩, by omega⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hx hy
      have h1 : x.1.2 = y.1.2 := congrArg Prod.fst hxy
      have h2 : x.2 = y.2 := congrArg (fun p => p.2.1) hxy
      have h3 : x.1.1 - x.1.2 = y.1.1 - y.1.2 := congrArg (fun p => p.2.2) hxy
      have h11 : x.1.1 = y.1.1 := by omega
      exact Sigma.ext (Sigma.ext h11 (heq_of_eq h1)) (heq_of_eq h2)
    · intro t ht
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨⟨⟨t.1 + t.2.2, t.1⟩, t.2.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · refine Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [term]
      rw [pow_add, show m - x.1.2 - x.2 - (x.1.1 - x.1.2) = m - x.1.1 - x.2 by omega]
      ring
  rw [hLHS_eq, hRHS_eq]

private lemma qs (F : PowerSeries (Polynomial ℚ)) (k : ℕ) :
    qd (F ^ k) = (qd F) ^ k := by
  induction k with
  | zero => simp [qt]
  | succ k ih => rw [pow_succ, pow_succ, qk, ih]

private lemma evalSub_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries (Polynomial ℚ)) :
    qd (∑ i ∈ s, f i) = ∑ i ∈ s, qd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      apply ext; intro m; simp [qc]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha, qz, ih]

private lemma q0 (n : ℕ) : qa (qe n) = gPoly n := by
  simp only [qa, qe, gPoly, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  rfl

private noncomputable def qj : PowerSeries (Polynomial ℚ) :=
  mk fun n => if n = 0 then 0 else Polynomial.C ((1 : ℚ) / (n : ℚ)) * qe n


private lemma qv : qd qj = balaLog := by
  apply ext; intro m
  rw [qc, balaLog, coeff_mk, balaLogTrunc, map_sum, Finset.sum_range_succ']
  simp only [qj, coeff_mk, ↓reduceIte, map_zero, mul_zero, add_zero]
  refine Finset.sum_nbij (fun n => n + 1) ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
  · intro a _ b _ hab; dsimp only at hab; omega
  · intro n hn; simp only [Finset.mem_coe, Finset.mem_Icc] at hn
    exact ⟨n - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
  · intro n hn
    simp only [Finset.mem_range] at hn
    rw [if_neg (by omega), coeff_C_mul]
    have hnegX : (-PowerSeries.X : PowerSeries ℚ) ^ (n + 1) = PowerSeries.C ((-1 : ℚ) ^ (n + 1)) * PowerSeries.X ^ (n + 1) := by
      rw [show (-PowerSeries.X : PowerSeries ℚ) = PowerSeries.C (-1 : ℚ) * PowerSeries.X by simp,
          mul_pow, map_pow]
    rw [hnegX, show gPoly (n + 1) * (PowerSeries.C ((-1 : ℚ) ^ (n + 1)) * PowerSeries.X ^ (n + 1)) =
        PowerSeries.C ((-1 : ℚ) ^ (n + 1)) * (PowerSeries.X ^ (n + 1) * gPoly (n + 1)) by ring,
        coeff_C_mul, coeff_X_pow_mul', if_pos (by omega)]
    simp only [qa, map_mul, Polynomial.aeval_C]
    rw [show Polynomial.aeval PowerSeries.X (qe (n + 1)) = gPoly (n + 1) from q0 (n + 1)]
    change (-1 : ℚ) ^ (n + 1) * coeff (m - (n + 1))
        (PowerSeries.C ((1 : ℚ) / ((n + 1 : ℕ) : ℚ)) * gPoly (n + 1)) = _
    rw [coeff_C_mul]; ring

private noncomputable def qh (N : ℕ) : PowerSeries (Polynomial ℚ) :=
  ∑ k ∈ Finset.range (N + 1),
    PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial k : ℚ))) * qj ^ k

private lemma qw (k n : ℕ) (h : n < k) : coeff n (qj ^ k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
      rw [pow_succ, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (qj ^ k) * coeff b qj)]
      refine Finset.sum_eq_zero fun a ha => ?_
      have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases hlt : a < k
      · rw [ih a hlt, zero_mul]
      · rw [show n - a = 0 by omega]; simp [qj]

private lemma Etrunc_agree (N₁ N₂ n : ℕ) (h1 : n ≤ N₁) (h2 : n ≤ N₂) :
    coeff n (qh N₁) = coeff n (qh N₂) := by
  have htrim : ∀ N, n ≤ N → coeff n (qh N) = coeff n (qh n) := by
    intro N hN
    simp only [qh, map_sum, coeff_C_mul]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ N + 1)) ?_
    intro k hk hnot
    simp only [Finset.mem_range] at hk hnot
    rw [qw k n (by omega), mul_zero]
  rw [htrim N₁ h1, htrim N₂ h2]

private noncomputable def qi : PowerSeries (Polynomial ℚ) :=
  mk fun n => coeff n (qh n)

private lemma qg (N n : ℕ) (hn : n ≤ N) :
    coeff n qi = coeff n (qh N) := by
  rw [qi, coeff_mk]
  exact Etrunc_agree n N n (le_refl n) hn

private lemma Epoly_ode :
    PowerSeries.X * derivative (Polynomial ℚ) qi = qi * (qb - 1) := by
  have hdL : PowerSeries.X * derivative (Polynomial ℚ) qj = qb - 1 := by
    apply ext; intro n
    cases n with
    | zero =>
        rw [coeff_zero_X_mul, map_sub, coeff_one, if_pos rfl]
        simp [qb, qe]
    | succ n =>
        rw [coeff_succ_X_mul, coeff_derivative, map_sub,
            coeff_one, if_neg (by omega), sub_zero]
        simp only [qj, qb, coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
        have hpos : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [show ((n : Polynomial ℚ) + 1) = Polynomial.C ((n + 1 : ℕ) : ℚ) by rw [map_natCast]; push_cast; ring,
            mul_comm (Polynomial.C ((1 : ℚ) / ((n + 1 : ℕ) : ℚ)) * qe (n + 1)), ← mul_assoc,
            ← map_mul, mul_one_div_cancel hpos, map_one, one_mul]
  apply ext; intro n
  -- Compare with `qh n`!
  have hdE : PowerSeries.X * derivative (Polynomial ℚ) (qh n) =
      (qh n - PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial n : ℚ))) * qj ^ n) * (qb - 1) := by
    have hderiv : derivative (Polynomial ℚ) (qh n) =
        (∑ k ∈ Finset.range n, PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial k : ℚ))) * qj ^ k) *
          derivative (Polynomial ℚ) qj := by
      simp only [qh, map_sum]
      rw [Finset.sum_range_succ']
      have hd1 : derivative (Polynomial ℚ) (1 : PowerSeries (Polynomial ℚ)) = 0 := by
        simp
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
        hd1, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [qf, derivative_C, mul_zero, add_zero,
          qn, Nat.add_sub_cancel]
      have hc : PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial (k + 1) : ℚ))) *
          ((k + 1 : ℕ) : PowerSeries (Polynomial ℚ)) =
          PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial k : ℚ))) := by
        rw [show ((k + 1 : ℕ) : PowerSeries (Polynomial ℚ)) = PowerSeries.C (Polynomial.C ((k + 1 : ℕ) : ℚ)) by
          rw [map_natCast, map_natCast], ← map_mul, ← map_mul]
        congr 2
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hpos : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hpos]
      calc PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial (k + 1) : ℚ))) *
            (((k + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * qj ^ k * derivative (Polynomial ℚ) qj)
        _ = (PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial (k + 1) : ℚ))) *
              ((k + 1 : ℕ) : PowerSeries (Polynomial ℚ))) * (qj ^ k * derivative (Polynomial ℚ) qj) := by ring
        _ = PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial k : ℚ))) * qj ^ k *
              derivative (Polynomial ℚ) qj := by rw [hc]; ring
    have hsplit : ∑ k ∈ Finset.range n, PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial k : ℚ))) * qj ^ k =
        qh n - PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial n : ℚ))) * qj ^ n := by
      rw [qh, Finset.sum_range_succ]; ring
    rw [hderiv, hsplit]
    calc PowerSeries.X * ((qh n - PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial n : ℚ))) * qj ^ n) *
            derivative (Polynomial ℚ) qj)
      _ = (qh n - PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial n : ℚ))) * qj ^ n) *
            (PowerSeries.X * derivative (Polynomial ℚ) qj) := by ring
      _ = (qh n - PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial n : ℚ))) * qj ^ n) * (qb - 1) := by
            rw [hdL]
  have hLHS : coeff n (PowerSeries.X * derivative (Polynomial ℚ) qi) =
      coeff n (PowerSeries.X * derivative (Polynomial ℚ) (qh n)) := by
    cases n with
    | zero => simp [coeff_zero_X_mul]
    | succ m =>
        rw [coeff_succ_X_mul, coeff_succ_X_mul,
            coeff_derivative, coeff_derivative,
            qg (m + 1) (m + 1) (le_refl _)]
  have hRHS : coeff n (qi * (qb - 1)) =
      coeff n (qh n * (qb - 1)) := by
    rw [coeff_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a qi * coeff b (qb - 1)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (qh n) * coeff b (qb - 1))]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [qg n a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
  have htail0 : coeff n
      ((PowerSeries.C (Polynomial.C ((1 : ℚ) / (Nat.factorial n : ℚ))) * qj ^ n) * (qb - 1)) = 0 := by
    rw [mul_assoc, coeff_C_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (qj ^ n) * coeff b (qb - 1))]
    have hsum : ∑ a ∈ Finset.range (n + 1), coeff a (qj ^ n) * coeff (n - a) (qb - 1) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases heq : a = n
      · subst heq; rw [Nat.sub_self, map_sub, coeff_one, if_pos rfl]
        simp [qb, qe]
      · rw [qw n a (by omega), zero_mul]
    rw [hsum, mul_zero]
  rw [hLHS, hdE, sub_mul, map_sub, htail0, sub_zero, hRHS]

private lemma Epoly_quad :
    PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * qi ^ 2 -
      (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X) * qi + 1 = 0 := by
  set R : PowerSeries (Polynomial ℚ) := ql * qb
  have hRP : R * qb = 1 := by
    calc R * qb = ql * qb ^ 2 := by simp only [R]; ring
      _ = 1 := qo
  have hR2 : R ^ 2 = ql := by
    calc R ^ 2 = ql * (ql * qb ^ 2) := by simp only [R]; ring
      _ = ql := by rw [qo, mul_one]
  set Q : PowerSeries (Polynomial ℚ) :=
    PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) * (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X + R)
  have h2half : PowerSeries.C (Polynomial.C (2 : ℚ)) * PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num
  have h2Q : PowerSeries.C (Polynomial.C (2 : ℚ)) * Q =
      1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X + R := by
    simp only [Q, ← mul_assoc, h2half, one_mul]
  -- Prove `X * Q' = -Q * (qb - 1)` by multiplying by `2 * R` (whose inverse is `(1/2) * qb`)!
  have hd1 : derivative (Polynomial ℚ) (1 : PowerSeries (Polynomial ℚ)) = 0 := by
    simp
  have hR_deriv : PowerSeries.C (Polynomial.C (2 : ℚ)) * (R * derivative (Polynomial ℚ) R) =
      -PowerSeries.C (Polynomial.C (2 : ℚ)) *
        (PowerSeries.C (1 + Polynomial.X) - PowerSeries.C ((1 - Polynomial.X) ^ 2) * PowerSeries.X) := by
    have hd := congrArg (derivative (Polynomial ℚ)) hR2
    rw [qn, show 2 - 1 = 1 by rfl, pow_one] at hd
    have h2 : ((2 : ℕ) : PowerSeries (Polynomial ℚ)) = PowerSeries.C (Polynomial.C 2) := by
      rw [← map_natCast PowerSeries.C, ← map_natCast Polynomial.C]; norm_num
    rw [h2] at hd
    have hRmul : PowerSeries.C (Polynomial.C 2) * (R * derivative (Polynomial ℚ) R) =
        PowerSeries.C (Polynomial.C 2) * R * derivative (Polynomial ℚ) R := by ring
    rw [hRmul, hd]
    simp only [ql, map_add, map_sub, hd1, qf,
      derivative_C, derivative_X, qn,
      mul_one, mul_zero, add_zero, zero_sub, Nat.reduceSub, pow_one, h2,
      map_mul PowerSeries.C, map_add PowerSeries.C, map_one]
    ring
  have hRR' : R * derivative (Polynomial ℚ) R =
      -(PowerSeries.C (1 + Polynomial.X) - PowerSeries.C ((1 - Polynomial.X) ^ 2) * PowerSeries.X) := by
    have h := congrArg (fun z => PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) * z) hR_deriv
    linear_combination h - (R * derivative (Polynomial ℚ) R) * h2half -
      (PowerSeries.C (1 + Polynomial.X) - PowerSeries.C ((1 - Polynomial.X) ^ 2) * PowerSeries.X) * h2half
  have h2Q' : PowerSeries.C (Polynomial.C (2 : ℚ)) * derivative (Polynomial ℚ) Q =
      -PowerSeries.C (1 + Polynomial.X) + derivative (Polynomial ℚ) R := by
    have h := congrArg (derivative (Polynomial ℚ)) h2Q
    rw [qf (PowerSeries.C (Polynomial.C (2 : ℚ))) Q, derivative_C, mul_zero, add_zero,
        map_add, map_sub, hd1, zero_sub,
        qf (PowerSeries.C (1 + Polynomial.X)) PowerSeries.X, derivative_C,
        derivative_X, mul_one, mul_zero, add_zero] at h
    exact h
  have hQ_ode_mul : PowerSeries.C (Polynomial.C (2 : ℚ)) * R * (PowerSeries.X * derivative (Polynomial ℚ) Q) =
      PowerSeries.C (Polynomial.C (2 : ℚ)) * R * (-Q * (qb - 1)) := by
    have hLHS : PowerSeries.C (Polynomial.C (2 : ℚ)) * R * (PowerSeries.X * derivative (Polynomial ℚ) Q) =
        PowerSeries.X * (R * (-PowerSeries.C (1 + Polynomial.X) + derivative (Polynomial ℚ) R)) := by
      rw [← h2Q']; ring
    have hRHS : PowerSeries.C (Polynomial.C (2 : ℚ)) * R * (-Q * (qb - 1)) =
        -(1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X + R) * (1 - R) := by
      calc PowerSeries.C (Polynomial.C (2 : ℚ)) * R * (-Q * (qb - 1))
        _ = -(PowerSeries.C (Polynomial.C (2 : ℚ)) * Q) * (R * qb - R) := by ring
        _ = -(1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X + R) * (1 - R) := by rw [h2Q, hRP]
    rw [hLHS, hRHS, mul_add, hRR']
    have hD_exp : ql = 1 - PowerSeries.C (Polynomial.C 2) * PowerSeries.C (1 + Polynomial.X) * PowerSeries.X +
        PowerSeries.C ((1 - Polynomial.X) ^ 2) * PowerSeries.X ^ 2 := by
      simp only [ql, map_mul]
    have h2eq : PowerSeries.C (Polynomial.C (2 : ℚ)) = 2 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, map_natCast, map_natCast]; norm_num
    rw [h2eq] at hD_exp
    have hR2' : R ^ 2 = 1 - 2 * PowerSeries.C (1 + Polynomial.X) * PowerSeries.X +
        PowerSeries.C ((1 - Polynomial.X) ^ 2) * PowerSeries.X ^ 2 := hR2.trans hD_exp
    linear_combination -hR2'
  have hQ_ode : PowerSeries.X * derivative (Polynomial ℚ) Q = -Q * (qb - 1) := by
    have h := congrArg (fun z => PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) * qb * z) hQ_ode_mul
    have hinv : PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) * qb * (PowerSeries.C (Polynomial.C (2 : ℚ)) * R) = 1 := by
      calc PowerSeries.C (Polynomial.C (1 / 2 : ℚ)) * qb * (PowerSeries.C (Polynomial.C (2 : ℚ)) * R)
        _ = (PowerSeries.C (Polynomial.C (2 : ℚ)) * PowerSeries.C (Polynomial.C (1 / 2 : ℚ))) * (R * qb) := by ring
        _ = 1 := by rw [h2half, hRP, mul_one]
    linear_combination h - (PowerSeries.X * derivative (Polynomial ℚ) Q) * hinv +
      (-Q * (qb - 1)) * hinv
  have hQE : Q * qi = 1 := by
    have hd : PowerSeries.X * derivative (Polynomial ℚ) (Q * qi - 1) = 0 := by
      rw [map_sub, hd1, sub_zero, qf, mul_add]
      calc PowerSeries.X * (Q * derivative (Polynomial ℚ) qi) +
            PowerSeries.X * (qi * derivative (Polynomial ℚ) Q)
        _ = Q * (PowerSeries.X * derivative (Polynomial ℚ) qi) +
            qi * (PowerSeries.X * derivative (Polynomial ℚ) Q) := by ring
        _ = Q * (qi * (qb - 1)) + qi * (-Q * (qb - 1)) := by rw [hQ_ode, Epoly_ode]
        _ = 0 := by ring
    have hd0 : derivative (Polynomial ℚ) (Q * qi - 1) = 0 := by
      apply ext; intro n
      have h := congrArg (coeff (n + 1)) hd
      rw [coeff_succ_X_mul, map_zero] at h
      exact h
    have h0 : coeff 0 (Q * qi - 1) = 0 := by
      rw [map_sub, coeff_zero_eq_constantCoeff, map_mul, map_one]
      have hD0 : constantCoeff ql = 1 := by
        simp [ql, map_add, map_sub, map_mul, map_pow, constantCoeff_X]
      have hP0 : constantCoeff qb = 1 := by
        rw [← coeff_zero_eq_constantCoeff]; simp [qb, qe]
      have hQ0 : constantCoeff Q = 1 := by
        simp only [Q, R, map_mul, map_add, map_sub, map_one, constantCoeff_C,
          constantCoeff_X, hD0, hP0, mul_zero, sub_zero, mul_one]
        have : (1 : Polynomial ℚ) + 1 = Polynomial.C 2 := by rw [map_ofNat]; ring
        rw [this, ← map_mul]; norm_num
      have hE0 : constantCoeff qi = 1 := by
        rw [← coeff_zero_eq_constantCoeff, qg 0 0 (le_refl 0)]
        simp [qh]
      rw [hQ0, hE0]; ring
    exact sub_eq_zero.mp (qm _ h0 hd0)
  -- Finally deduce the quadratic `C T * Y^2 * qi^2 - (1 - C (1 + T) * Y) * qi + 1 = 0`!
  have hdiff_sq : (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X) ^ 2 - R ^ 2 =
      PowerSeries.C (Polynomial.C (4 : ℚ)) * PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 := by
    rw [hR2, ql]
    have h2 : PowerSeries.C (Polynomial.C (2 : ℚ) * (1 + Polynomial.X)) =
        PowerSeries.C (Polynomial.C (2 : ℚ)) * PowerSeries.C (1 + Polynomial.X) := map_mul _ _ _
    have h4 : PowerSeries.C (Polynomial.C (4 : ℚ)) * PowerSeries.C Polynomial.X =
        PowerSeries.C ((1 + Polynomial.X) ^ 2 - (1 - Polynomial.X) ^ 2) := by
      rw [← map_mul]; congr 1
      have : Polynomial.C (4 : ℚ) = 4 := by rw [map_ofNat]
      rw [this]; ring
    have h2eq : PowerSeries.C (Polynomial.C (2 : ℚ)) = 2 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, map_natCast, map_natCast]; norm_num
    rw [h2, h2eq, h4, map_sub, map_pow, map_pow]
    ring
  have h2eq : PowerSeries.C (Polynomial.C (2 : ℚ)) = 2 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, map_natCast, map_natCast]; norm_num
  have h4eq : PowerSeries.C (Polynomial.C (4 : ℚ)) = 4 := by
    rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, map_natCast, map_natCast]; norm_num
  rw [h2eq] at h2Q
  rw [h4eq] at hdiff_sq
  have hQE2 : (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X + R) * qi = 2 := by
    linear_combination -qi * h2Q + 2 * hQE
  have h4quad : 4 * (PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 * qi ^ 2 -
      (1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X) * qi + 1) = 0 := by
    linear_combination -qi ^ 2 * hdiff_sq +
      ((1 - PowerSeries.C (1 + Polynomial.X) * PowerSeries.X - R) * qi - 2) * hQE2
  have h4ne : (4 : PowerSeries (Polynomial ℚ)) ≠ 0 := by
    intro h
    have h0 := congrArg (coeff 0) h
    rw [coeff_zero_eq_constantCoeff, map_ofNat, map_zero] at h0
    exact absurd h0 (by norm_num)
  exact (mul_eq_zero.mp h4quad).resolve_left h4ne


private lemma qu : qd qi = balaExp := by
  have hL0 : coeff 0 balaLog = 0 := by
    rw [← qv, qc]
    simp [qj]
  have hL_pow_lt : ∀ k m, m < k → coeff m (balaLog ^ k) = 0 := by
    intro k; induction k with
    | zero => intro m hm; omega
    | succ k ih =>
        intro m hm
        rw [pow_succ, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a (balaLog ^ k) * coeff b balaLog)]
        refine Finset.sum_eq_zero fun a ha => ?_
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        by_cases hlt : a < k
        · rw [ih a hlt, zero_mul]
        · rw [show m - a = 0 by omega, hL0, mul_zero]
  have hE_ode : PowerSeries.X * derivative ℚ balaExp =
      balaExp * (PowerSeries.X * derivative ℚ balaLog) := by
    apply ext; intro n
    cases n with
    | zero =>
        rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff, map_mul,
            ← coeff_zero_eq_constantCoeff, coeff_zero_X_mul, mul_zero]
    | succ n =>
        rw [coeff_succ_X_mul, coeff_derivative, coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => coeff a balaExp * coeff b (PowerSeries.X * derivative ℚ balaLog))]
        rw [Finset.sum_range_succ, Nat.sub_self, coeff_zero_X_mul, mul_zero, add_zero]
        simp only [balaExp, coeff_mk, expCoeffs]
        have hpos : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [show ((n : ℚ) + 1) = ((n + 1 : ℕ) : ℚ) by push_cast; ring, div_mul_cancel₀ _ hpos,
            Fin.sum_univ_eq_sum_range (fun k =>
          ((k + 1 : ℕ) : ℚ) * coeff (k + 1) balaLog * expCoeffs balaLog (n - k))]
        refine Finset.sum_nbij (fun k => n - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at hab; omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨n - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro k hk
          simp only [Finset.mem_range] at hk
          rw [show n + 1 - (n - k) = k + 1 by omega, coeff_succ_X_mul,
              coeff_derivative]
          push_cast; ring
  apply ext; intro m
  have h1 : coeff m (qd qi) = coeff m (qd (qh m)) := by
    rw [qc, qc]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [qg m n hnm]
  rw [h1]
  have heval_trunc : qd (qh m) =
      ∑ k ∈ Finset.range (m + 1), PowerSeries.C ((1 : ℚ) / (Nat.factorial k : ℚ)) * balaLog ^ k := by
    simp only [qh, evalSub_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [qk, qx, qs, qv]
    simp only [qa, Polynomial.aeval_C]
    rfl
  set T := ∑ k ∈ Finset.range (m + 1), PowerSeries.C ((1 : ℚ) / (Nat.factorial k : ℚ)) * balaLog ^ k
  have hT_ode : ∀ r ≤ m,
      coeff r (PowerSeries.X * derivative ℚ T) =
      coeff r (T * (PowerSeries.X * derivative ℚ balaLog)) := by
    have hdT : PowerSeries.X * derivative ℚ T =
        (T - PowerSeries.C ((1 : ℚ) / (Nat.factorial m : ℚ)) * balaLog ^ m) *
          (PowerSeries.X * derivative ℚ balaLog) := by
      have hderiv : derivative ℚ T =
          (∑ k ∈ Finset.range m, PowerSeries.C ((1 : ℚ) / (Nat.factorial k : ℚ)) * balaLog ^ k) *
            derivative ℚ balaLog := by
        simp only [T, map_sum]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
          Derivation.map_one_eq_zero, add_zero, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Derivation.leibniz, derivative_C, smul_eq_mul, smul_eq_mul,
            mul_zero, add_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
        have hc : PowerSeries.C ((1 : ℚ) / (Nat.factorial (k + 1) : ℚ)) * ((k + 1 : ℕ) : PowerSeries ℚ) =
            PowerSeries.C ((1 : ℚ) / (Nat.factorial k : ℚ)) := by
          rw [show ((k + 1 : ℕ) : PowerSeries ℚ) = PowerSeries.C ((k + 1 : ℕ) : ℚ) by rw [map_natCast],
              ← map_mul]
          congr 1; rw [Nat.factorial_succ, Nat.cast_mul]
          have hpos : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          field_simp [hpos]
        calc PowerSeries.C ((1 : ℚ) / (Nat.factorial (k + 1) : ℚ)) *
              (((k + 1 : ℕ) : PowerSeries ℚ) * (balaLog ^ k * derivative ℚ balaLog))
          _ = (PowerSeries.C ((1 : ℚ) / (Nat.factorial (k + 1) : ℚ)) * ((k + 1 : ℕ) : PowerSeries ℚ)) *
                (balaLog ^ k * derivative ℚ balaLog) := by ring
          _ = PowerSeries.C ((1 : ℚ) / (Nat.factorial k : ℚ)) * balaLog ^ k *
                derivative ℚ balaLog := by rw [hc]; ring
      have hsplit : ∑ k ∈ Finset.range m, PowerSeries.C ((1 : ℚ) / (Nat.factorial k : ℚ)) * balaLog ^ k =
          T - PowerSeries.C ((1 : ℚ) / (Nat.factorial m : ℚ)) * balaLog ^ m := by
        dsimp only [T]; rw [Finset.sum_range_succ]; ring
      rw [hderiv, hsplit]; ring
    intro r hr
    rw [hdT, sub_mul, map_sub]
    have htail : coeff r
        ((PowerSeries.C ((1 : ℚ) / (Nat.factorial m : ℚ)) * balaLog ^ m) *
          (PowerSeries.X * derivative ℚ balaLog)) = 0 := by
      rw [mul_assoc, coeff_C_mul, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun a b => coeff a (balaLog ^ m) * coeff b (PowerSeries.X * derivative ℚ balaLog))]
      have hsum : ∑ a ∈ Finset.range (r + 1),
          coeff a (balaLog ^ m) * coeff (r - a) (PowerSeries.X * derivative ℚ balaLog) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        by_cases hlt : a < m
        · rw [hL_pow_lt m a hlt, zero_mul]
        · rw [show r - a = 0 by omega, coeff_zero_X_mul, mul_zero]
      rw [hsum, mul_zero]
    rw [htail, sub_zero]
  have hT_eq : ∀ r ≤ m, coeff r T = coeff r balaExp := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      cases r with
      | zero =>
          simp only [T, map_sum, coeff_C_mul]
          rw [Finset.sum_range_succ']
          have hrest : ∑ k ∈ Finset.range m, ((1 : ℚ) / (Nat.factorial (k + 1) : ℚ)) *
              coeff 0 (balaLog ^ (k + 1)) = 0 := by
            refine Finset.sum_eq_zero fun k _ => by rw [hL_pow_lt (k + 1) 0 (by omega), mul_zero]
          rw [hrest, zero_add]
          simp [balaExp, expCoeffs]
      | succ r =>
          have h1 := hT_ode (r + 1) hr
          have h2 := congrArg (coeff (r + 1)) hE_ode
          rw [coeff_succ_X_mul, coeff_derivative] at h1 h2
          have hmul_eq : coeff (r + 1) (T * (PowerSeries.X * derivative ℚ balaLog)) =
              coeff (r + 1) (balaExp * (PowerSeries.X * derivative ℚ balaLog)) := by
            rw [coeff_mul, coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a T * coeff b (PowerSeries.X * derivative ℚ balaLog)),
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun a b => coeff a balaExp * coeff b (PowerSeries.X * derivative ℚ balaLog))]
            refine Finset.sum_congr rfl fun a ha => ?_
            have har : a ≤ r + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            by_cases heq : a = r + 1
            · subst heq; rw [Nat.sub_self, coeff_zero_X_mul, mul_zero, mul_zero]
            · rw [ih a (by omega) (by omega)]
          have hpos : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hr1 : ((r : ℚ) + 1) = ((r + 1 : ℕ) : ℚ) := by push_cast; ring
          rw [hr1] at h1 h2
          have heq : coeff (r + 1) T * ((r + 1 : ℕ) : ℚ) =
              coeff (r + 1) balaExp * ((r + 1 : ℕ) : ℚ) := by
            rw [h1, h2, hmul_eq]
          exact mul_right_cancel₀ hpos heq
  rw [heval_trunc]
  exact hT_eq m (le_refl m)

private lemma qp (F U : PowerSeries ℚ) (hU0 : coeff 0 U ≠ 0) (hFU : F * U = 0) :
    F = 0 := by
  apply ext; intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := congrArg (coeff n) hFU
    rw [map_zero, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a F * coeff b U),
        Finset.sum_range_succ, Nat.sub_self] at h
    have hrest : ∑ a ∈ Finset.range n, coeff a F * coeff (n - a) U = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [ih a (Finset.mem_range.mp ha), map_zero, zero_mul]
    rw [hrest, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right hU0

theorem main_proof :
    ∀ A : PowerSeries ℚ,
      coeff 0 A = 0 →
      A ^ 2 - (1 + PowerSeries.X + PowerSeries.X ^ 2) * A + PowerSeries.X ^ 3 = 0 →
      (∀ G : PowerSeries ℚ,
        coeff 0 G = 1 →
        G * (G + PowerSeries.X ^ 2) = G + PowerSeries.X ^ 2 + PowerSeries.X * G →
        G * (PowerSeries.X ^ 2 - A) = PowerSeries.X ^ 2) ∧
      A = PowerSeries.X ^ 3 * balaExp := by
  intro A hA0 hAeq
  refine ⟨?_, ?_⟩
  · -- Part 1: Continued fraction `G * (X^2 - A) = X^2`!
    intro G hG0 hGeq
    have hG1 : (1 + PowerSeries.X - A) * ((1 + PowerSeries.X - A) + PowerSeries.X ^ 2) =
        (1 + PowerSeries.X - A) + PowerSeries.X ^ 2 + PowerSeries.X * (1 + PowerSeries.X - A) := by
      linear_combination hAeq
    have hdiff : (G - (1 + PowerSeries.X - A)) *
        (G + (1 + PowerSeries.X - A) - 1 - PowerSeries.X + PowerSeries.X ^ 2) = 0 := by
      linear_combination hGeq - hG1
    have hU0 : coeff 0 (G + (1 + PowerSeries.X - A) - 1 - PowerSeries.X + PowerSeries.X ^ 2) ≠ 0 := by
      simp only [map_add, map_sub, coeff_one, coeff_zero_X,
        coeff_X_pow, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte, hG0, hA0]
      norm_num
    have hG_eq : G = 1 + PowerSeries.X - A := sub_eq_zero.mp (qp _ _ hU0 hdiff)
    rw [hG_eq]
    linear_combination hAeq
  · -- Part 2: `A = X^3 * balaExp`!
    have hEquad : PowerSeries.X ^ 3 * balaExp ^ 2 -
        (1 + PowerSeries.X + PowerSeries.X ^ 2) * balaExp + 1 = 0 := by
      have h := congrArg qd Epoly_quad
      rw [qz, qy, qt, qk, qk, qk,
          qy, qt, qk, qx, qx, qs, qs,
          evalSub_X, qu] at h
      have h0 : qd 0 = 0 := by
        apply ext; intro m; simp [qc]
      rw [h0] at h
      have hT : qa Polynomial.X = PowerSeries.X := by simp [qa]
      have h1T : qa (1 + Polynomial.X) = 1 + PowerSeries.X := by simp [qa]
      rw [hT, h1T] at h
      linear_combination h
    set A₀ : PowerSeries ℚ := PowerSeries.X ^ 3 * balaExp
    have hA₀0 : coeff 0 A₀ = 0 := by
      simp only [A₀, coeff_X_pow_mul', show ¬ 3 ≤ 0 by omega, ↓reduceIte]
    have hA₀eq : A₀ ^ 2 - (1 + PowerSeries.X + PowerSeries.X ^ 2) * A₀ + PowerSeries.X ^ 3 = 0 := by
      simp only [A₀]
      linear_combination PowerSeries.X ^ 3 * hEquad
    have hdiff : (A - A₀) * (A + A₀ - (1 + PowerSeries.X + PowerSeries.X ^ 2)) = 0 := by
      linear_combination hAeq - hA₀eq
    have hU0 : coeff 0 (A + A₀ - (1 + PowerSeries.X + PowerSeries.X ^ 2)) ≠ 0 := by
      simp only [map_sub, map_add, hA0, hA₀0, coeff_one,
        coeff_zero_X, coeff_X_pow, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte]
      norm_num
    exact sub_eq_zero.mp (qp _ _ hU0 hdiff)

end OMA.S_oeis_a129509

theorem OMA.solution : type_of% @OMA.S_oeis_a129509.main :=
  OMA.S_oeis_a129509.main_proof
