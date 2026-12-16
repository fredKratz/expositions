import OMAStatements.S_oeis_a198631

namespace OMA.P198631

open OMA.S_oeis_a198631 PowerSeries Polynomial

noncomputable section

abbrev E := exp ℚ
abbrev cc (k : ℕ) := ((2 : ℚ) ^ k * k.factorial)⁻¹
def F (k : ℕ) := PowerSeries.C (cc k) * (E * (E ^ 2 - 1) ^ k)

-- Differentiating the column generating functions reproduces the triangle recurrence.
lemma dFs (k : ℕ) :
    d⁄dX ℚ (F (k + 1)) = PowerSeries.C (2 * ((k : ℚ) + 1) + 1) * F (k + 1) + F k := by
  have hW : d⁄dX ℚ (E ^ 2 - 1) = 2 * E ^ 2 := by
    simp [pow_two, Derivation.leibniz, E, derivative_exp, smul_eq_mul]
    ring
  have hcc : cc (k + 1) * (2 * ((k : ℚ) + 1)) = cc k := by
    simp only [cc, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  unfold F
  rw [← hcc, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hW]
  simp [E, derivative_exp, nsmul_eq_mul, smul_eq_mul, map_ofNat]
  ring

lemma coeffF (n : ℕ) : ∀ k, PowerSeries.coeff n (F k) * (n.factorial : ℚ) = T n k := by
  induction n with
  | zero => intro k; cases k <;> simp [F, E, cc, T, coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    intro k
    rw [Nat.factorial_succ, Nat.cast_mul, ← mul_assoc, Nat.cast_add, Nat.cast_one, ← PowerSeries.coeff_derivative]
    cases k with
    | zero => simpa [F, E, cc, derivative_exp, T] using ih 0
    | succ k =>
      rw [dFs, map_add, PowerSeries.coeff_C_mul, add_mul, mul_assoc, ih, ih]
      simp [T]; ring

lemma dfact (k : ℕ) :
    (2 * k - 1).doubleFactorial * 2 ^ k * k.factorial = (2 * k).factorial := by
  cases k with
  | zero => simp
  | succ k =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.doubleFactorial_two_mul] at h
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, h]; ring

lemma scal (k : ℕ) :
    ((2 * k - 1).doubleFactorial : ℚ) * (-1) ^ k / ((k : ℚ) + 1) * cc k =
      (catalan k : ℚ) * (-1 / 4 : ℚ) ^ k := by
  have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k=k by omega, ← Nat.centralBinom_eq_two_mul_choose,
    ← succ_mul_catalan_eq_centralBinom, ← dfact] at h
  have h' := congrArg (Nat.cast : ℕ → ℚ) (Nat.mul_right_cancel (Nat.factorial_pos k) h)
  push_cast at h'
  rw [show (-1 / 4 : ℚ) ^ k = (-1) ^ k / (2 ^ k * 2 ^ k) by rw [div_pow, ← mul_pow]; norm_num]
  unfold cc
  field_simp
  linear_combination - h'

def P (n : ℕ) : ℚ[X] := ∑ k ∈ Finset.range (n + 1), monomial k (catalan k : ℚ)

lemma coeffP (n d : ℕ) : (P n).coeff d = if d < n + 1 then (catalan d : ℚ) else 0 := by
  simp [P, finsetSum_coeff, Polynomial.coeff_monomial]

-- The Catalan recurrence gives the quadratic identity through degree n.
lemma Pdvd (n : ℕ) : Polynomial.X ^ (n + 1) ∣ 1 + Polynomial.X * P n ^ 2 - P n := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  cases d with
  | zero => simp [coeffP]
  | succ j =>
    rw [coeff_sub, coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_mul, pow_two, Polynomial.coeff_mul,
      coeffP, if_pos hd, catalan_succ']
    push_cast
    simp only [zero_add, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeffP, coeffP, if_pos (by omega), if_pos (by omega)]

def z : PowerSeries ℚ := PowerSeries.C (-1 / 4 : ℚ) * (E ^ 2 - 1)
def G (n : ℕ) := aeval z (P n)

-- Evaluating the quadratic at z produces two factors; the second has constant term -2.
lemma Ddvd (n : ℕ) : PowerSeries.X ^ (n + 1) ∣ G n * (E + 1) - 2 := by
  obtain ⟨q, h⟩ := Pdvd n
  have K := congrArg (aeval z) h
  simp only [map_sub, map_add, map_one, map_mul, map_pow, aeval_X] at K
  rw [← G] at K
  have hu : IsUnit ((1 - E) * G n - 2) := by
    rw [isUnit_iff_constantCoeff]; norm_num [E, map_ofNat]
  have hz : PowerSeries.X ∣ z := by rw [PowerSeries.X_dvd_iff]; simp [z, E]
  have hz4 : 4 * z = 1 - E ^ 2 := by
    unfold z
    rw [← mul_assoc, ← (map_ofNat PowerSeries.C 4 : PowerSeries.C (4 : ℚ) = 4), ← map_mul]
    norm_num
  apply hu.dvd_mul_right.mp
  have heq : (G n * (E + 1) - 2) * ((1 - E) * G n - 2) = 4 * (z ^ (n + 1) * aeval z q) := by
    linear_combination 4 * K - G n ^ 2 * hz4
  rw [heq]
  exact ((pow_dvd_pow_of_dvd hz _).mul_right _).mul_left _

lemma termwise (k : ℕ) :
    PowerSeries.C (((2 * k - 1).doubleFactorial : ℚ) * (-1) ^ k / ((k : ℚ) + 1)) * F k =
      E * (PowerSeries.C (catalan k : ℚ) * z ^ k) := by
  unfold F z
  rw [← mul_assoc, ← map_mul, scal, mul_pow, map_mul, ← map_pow]
  ring

end
end OMA.P198631

open OMA.P198631 OMA.S_oeis_a198631 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a198631.main := by
  intro n
  have hs : G n = ∑ k ∈ Finset.range (n + 1), C (catalan k : ℚ) * z ^ k := by
    simp [G, P, Polynomial.aeval_monomial]
  calc
    r n = (n.factorial : ℚ) * coeff n (E * G n) := by
      rw [r]
      congr 1
      let A := 1 + rescale (-1 : ℚ) E
      have hc : constantCoeff A ≠ 0 := by
        rw [show A = _ from rfl, map_add, map_one, ← coeff_zero_eq_constantCoeff_apply,
          coeff_rescale, coeff_exp]
        norm_num
      have hi := PowerSeries.mul_inv_cancel _ hc
      have he : E * rescale (-1 : ℚ) E = 1 := exp_mul_exp_neg_eq_one
      have hd : E * G n - 2 * A⁻¹ = (G n * (E + 1) - 2) * A⁻¹ := by
        dsimp [A] at *
        linear_combination - (G n * E) * hi + G n * (1 + rescale (-1 : ℚ) E)⁻¹ * he
      have h := (Ddvd n).mul_right A⁻¹
      rw [← hd, X_pow_dvd_iff] at h
      exact (sub_eq_zero.mp (by simpa only [map_sub] using h n n.lt_succ_self)).symm
    _ = _ := by
      rw [hs, Finset.mul_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← termwise, coeff_C_mul, ← coeffF n k]
      ring
