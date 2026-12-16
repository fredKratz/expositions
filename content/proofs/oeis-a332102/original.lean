import OMAStatements.S_oeis_a332102

-- A convergent to the reciprocal of the logarithm supplies the exponent.
-- The polynomial majorant for the individual terms adapts MattGaiser's proof
-- for A072633. The ratio 2/3, its moments, the explicit witness, and the
-- fixed-point certificate for the logarithm are calculated for this problem.

open Finset

namespace DoublePowerSum

theorem exp_quadratic_cubic (x : ℝ) (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + |x| ^ 3 := by
  by_cases h : x ≤ 0
  · let y : ℝ := -x
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have he := Real.quadratic_le_exp_of_nonneg hy
    have hp : 0 < Real.exp y := Real.exp_pos y
    have hb : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
    have hmul : 0 ≤ (Real.exp y - (1 + y + y ^ 2 / 2)) * (1 - y + y ^ 2 / 2) :=
      mul_nonneg (sub_nonneg.mpr he) hb
    have hinv : (Real.exp y)⁻¹ ≤ 1 - y + y ^ 2 / 2 := by
      rw [← one_div, div_le_iff₀ hp]
      nlinarith [sq_nonneg (y ^ 2)]
    have habs : 0 ≤ |x| ^ 3 := by positivity
    have hexp : Real.exp x = (Real.exp y)⁻¹ := by
      rw [show x = -y by dsimp [y]; ring, Real.exp_neg]
    rw [hexp]
    dsimp [y] at hinv
    nlinarith
  · have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ 1 := by linarith
    have hbound := Real.exp_bound' hx0 hx1 (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound
    rw [abs_of_nonneg hx0]
    nlinarith [mul_nonneg (sq_nonneg x) hx0]

theorem log_one_sub_cubic (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 := by
  have habs : |x| < 1 := by simpa [abs_of_nonneg hx0] using hx1
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hl := hs.summable.sum_le_tsum (Finset.range 3) (fun i hi => by positivity)
  rw [hs.tsum_eq] at hl
  norm_num [Finset.sum_range_succ] at hl
  linarith

theorem exp_quadratic_remainder {x v U V E R : ℝ} (hx : x ≤ 1 / 2)
    (hU : |x| ≤ U) (hV : |v| ≤ V) (hE : |x - v| ≤ E)
    (hR : U ^ 3 + V * E + E ^ 2 / 2 ≤ R) :
    Real.exp x ≤ 1 + x + v ^ 2 / 2 + R := by
  have hU0 : 0 ≤ U := (abs_nonneg x).trans hU
  have hV0 : 0 ≤ V := (abs_nonneg v).trans hV
  have hE0 : 0 ≤ E := (abs_nonneg (x - v)).trans hE
  have hcub : |x| ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hU 3
  have hcross : v * (x - v) ≤ V * E := by
    calc
      v * (x - v) ≤ |v * (x - v)| := le_abs_self _
      _ = |v| * |x - v| := abs_mul _ _
      _ ≤ V * E := mul_le_mul hV hE (abs_nonneg _) hV0
  have hsq : (x - v) ^ 2 ≤ E ^ 2 := by
    rw [← sq_abs (x - v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hexp := exp_quadratic_cubic x hx
  nlinarith

theorem remainder_polynomial {t j : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hj : 1 ≤ j) :
    (3*t*j^3)^3 + (3*t*j^2) * ((13/3)*t^2*j^3) +
      ((13/3)*t^2*j^3)^2 / 2 ≤ 1000*t^3*j^9 := by
  have hj0 : 0 ≤ j := by linarith
  have ht3 : 0 ≤ t^3 := by positivity
  have hj59 : j^5 ≤ j^9 := pow_le_pow_right₀ hj (by norm_num)
  have hj69 : j^6 ≤ j^9 := pow_le_pow_right₀ hj (by norm_num)
  have ht4 : t^4 ≤ t^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ht3]
  have hp5 : t^3*j^5 ≤ t^3*j^9 := mul_le_mul_of_nonneg_left hj59 ht3
  have hp6 : t^4*j^6 ≤ t^3*j^9 := by
    calc
      t^4*j^6 ≤ t^3*j^6 := mul_le_mul_of_nonneg_right ht4 (by positivity)
      _ ≤ t^3*j^9 := mul_le_mul_of_nonneg_left hj69 ht3
  nlinarith

theorem exp_polynomial_majorant {t a b d j : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (hj : 1 ≤ j)
    (ha0 : 0 < a) (ha : a ≤ t / 2) (hb0 : 0 ≤ b) (hb : b ≤ t^2 / 3)
    (hd0 : 0 ≤ d) (hd : d ≤ 2*t) (hclose : |d - 5*a| ≤ 4*t^2)
    (hd2 : d^2 ≤ 2*a) :
    Real.exp (j*d - a*j^2 - b*j^3) ≤
      1 + (j*d - a*j^2 - b*j^3) + (a*(5*j-j^2))^2/2 + 1000*t^3*j^9 := by
  let x := j*d - a*j^2 - b*j^3
  let v := a*(5*j-j^2)
  have hj0 : 0 ≤ j := by linarith
  have hj12 : j ≤ j^2 := by simpa using (pow_le_pow_right₀ hj (by norm_num : 1 ≤ 2))
  have hj13 : j ≤ j^3 := by simpa using (pow_le_pow_right₀ hj (by norm_num : 1 ≤ 3))
  have hj23 : j^2 ≤ j^3 := pow_le_pow_right₀ hj (by norm_num)
  have hj2 : 0 ≤ j^2 := by positivity
  have hj3 : 0 ≤ j^3 := by positivity
  have ht2 : 0 ≤ t^2 := sq_nonneg t
  have hb12 : b ≤ t/12 := by
    have hh := mul_nonneg ht0 (sub_nonneg.mpr ht1)
    nlinarith
  have hx : x ≤ 1/2 := by
    have hs := sq_nonneg (2*a*j-d)
    have hp : 0 ≤ 4*a*(b*j^3) := by positivity
    have hm : 4*a*x ≤ 2*a := by dsimp [x]; nlinarith
    nlinarith
  have hv : |v| ≤ 3*t*j^2 := by
    have htri : |5*j-j^2| ≤ 6*j^2 := by
      apply abs_le.mpr
      constructor <;> nlinarith
    calc
      |v| = a * |5*j-j^2| := by simp [v, abs_mul, abs_of_pos ha0]
      _ ≤ a * (6*j^2) := mul_le_mul_of_nonneg_left htri ha0.le
      _ ≤ (t/2) * (6*j^2) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 3*t*j^2 := by ring
  have he : |x-v| ≤ (13/3)*t^2*j^3 := by
    have hlo : -(4*t^2) ≤ d-5*a := (abs_le.mp hclose).1
    have hhi : d-5*a ≤ 4*t^2 := (abs_le.mp hclose).2
    have hlo' := mul_le_mul_of_nonneg_left hlo hj0
    have hhi' := mul_le_mul_of_nonneg_left hhi hj0
    have hbj : 0 ≤ b*j^3 := by positivity
    have htri : |x-v| ≤ 4*t^2*j + b*j^3 := by
      apply abs_le.mpr
      dsimp [x, v]
      constructor <;> nlinarith
    have h1 : 4*t^2*j ≤ 4*t^2*j^3 := by gcongr
    have h2 : b*j^3 ≤ (t^2/3)*j^3 := mul_le_mul_of_nonneg_right hb hj3
    nlinarith
  have hxb : |x| ≤ 3*t*j^3 := by
    have h1 : 0 ≤ j*d := by positivity
    have h2 : 0 ≤ a*j^2 := by positivity
    have h3 : 0 ≤ b*j^3 := by positivity
    have htri : |x| ≤ j*d + a*j^2 + b*j^3 := by
      apply abs_le.mpr
      dsimp [x]
      constructor <;> nlinarith
    have h4 : j*d ≤ 2*t*j^3 := by
      calc
        j*d ≤ j*(2*t) := mul_le_mul_of_nonneg_left hd hj0
        _ ≤ j^3*(2*t) := mul_le_mul_of_nonneg_right hj13 (by positivity)
        _ = 2*t*j^3 := by ring
    have h5 : a*j^2 ≤ (t/2)*j^3 := by
      calc
        a*j^2 ≤ (t/2)*j^2 := mul_le_mul_of_nonneg_right ha hj2
        _ ≤ (t/2)*j^3 := mul_le_mul_of_nonneg_left hj23 (by positivity)
    have h6 : b*j^3 ≤ (t/12)*j^3 := mul_le_mul_of_nonneg_right hb12 hj3
    nlinarith
  have hr := remainder_polynomial ht0 (by linarith) hj
  have hm := exp_quadratic_remainder hx hxb hv he hr
  exact hm

end DoublePowerSum

open Finset

namespace DoubleSumMoments

noncomputable def moment (k : ℕ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) ^ k * (2 / 3 : ℝ) ^ j

theorem summable_moment (k : ℕ) :
    Summable (fun j : ℕ => (j : ℝ) ^ k * (2 / 3 : ℝ) ^ j) := by
  apply summable_pow_mul_geometric_of_norm_lt_one k
  norm_num

theorem moment_zero : moment 0 = 3 := by
  unfold moment
  simp only [pow_zero, one_mul]
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(2 / 3 : ℝ)‖ < 1)]
  norm_num

theorem moment_one : moment 1 = 6 := by
  unfold moment
  simp only [pow_one]
  rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(2 / 3 : ℝ)‖ < 1)]
  norm_num

theorem choose_two_polynomial (j : ℕ) :
    2 * ((j + 2).choose 2 : ℝ) = (j : ℝ)^2 + 3 * j + 2 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (j + 2) 2
  simp [Nat.descFactorial, Nat.factorial] at h
  have hc : (((j + 1) * (j + 2) : ℕ) : ℝ) = 2 * ((j + 2).choose 2 : ℝ) := by
    exact_mod_cast h
  push_cast at hc
  nlinarith

theorem moment_two : moment 2 = 30 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(2 / 3 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 (r := (2 / 3 : ℝ)) (by norm_num)
  have h := ((h2.mul_left 2).sub (h1.mul_left 3)).sub (h0.mul_left 2)
  have hsum : HasSum (fun j : ℕ => (j : ℝ)^2 * (2 / 3 : ℝ)^j) 30 := by
    have hval : 2 * (1 / (1 - (2 / 3 : ℝ)) ^ (2 + 1)) -
        3 * (2 / 3 / (1 - (2 / 3 : ℝ)) ^ 2) - 2 * (1 - (2 / 3 : ℝ))⁻¹ = 30 := by
      norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ)^2 * (2 / 3 : ℝ)^j) =
        (fun j : ℕ => 2 * (((j + 2).choose 2 : ℝ) * (2 / 3 : ℝ)^j) -
          3 * ((j : ℝ) * (2 / 3 : ℝ)^j) - 2 * (2 / 3 : ℝ)^j) := by
      funext j
      have hc := congrArg (fun t : ℝ => t * (2 / 3 : ℝ)^j) (choose_two_polynomial j)
      nlinarith
    rw [hfun]
    exact h
  exact hsum.tsum_eq

theorem choose_three_polynomial (j : ℕ) :
    6 * ((j + 3).choose 3 : ℝ) =
      (j : ℝ)^3 + 6 * (j : ℝ)^2 + 11 * j + 6 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (j + 3) 3
  simp [Nat.descFactorial, Nat.factorial] at h
  have hc : (((j + 1) * ((j + 2) * (j + 3)) : ℕ) : ℝ) =
      6 * ((j + 3).choose 3 : ℝ) := by
    exact_mod_cast h
  push_cast at hc
  nlinarith

theorem moment_three : moment 3 = 222 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(2 / 3 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
  have h2 := (summable_moment 2).hasSum
  change HasSum _ (moment 2) at h2
  rw [moment_two] at h2
  have h3 := hasSum_choose_mul_geometric_of_norm_lt_one 3 (r := (2 / 3 : ℝ)) (by norm_num)
  have h := (((h3.mul_left 6).sub (h2.mul_left 6)).sub (h1.mul_left 11)).sub (h0.mul_left 6)
  have hsum : HasSum (fun j : ℕ => (j : ℝ)^3 * (2 / 3 : ℝ)^j) 222 := by
    have hval : 6 * (1 / (1 - (2 / 3 : ℝ)) ^ (3 + 1)) - 6 * 30 -
        11 * (2 / 3 / (1 - (2 / 3 : ℝ)) ^ 2) - 6 * (1 - (2 / 3 : ℝ))⁻¹ = 222 := by
      norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ)^3 * (2 / 3 : ℝ)^j) =
        (fun j : ℕ => 6 * (((j + 3).choose 3 : ℝ) * (2 / 3 : ℝ)^j) -
          6 * ((j : ℝ)^2 * (2 / 3 : ℝ)^j) -
          11 * ((j : ℝ) * (2 / 3 : ℝ)^j) - 6 * (2 / 3 : ℝ)^j) := by
      funext j
      have hc := congrArg (fun t : ℝ => t * (2 / 3 : ℝ)^j) (choose_three_polynomial j)
      nlinarith
    rw [hfun]
    exact h
  exact hsum.tsum_eq

theorem choose_four_polynomial (j : ℕ) :
    24 * ((j + 4).choose 4 : ℝ) =
      (j : ℝ)^4 + 10 * (j : ℝ)^3 + 35 * (j : ℝ)^2 + 50 * j + 24 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (j + 4) 4
  simp [Nat.descFactorial, Nat.factorial] at h
  have hc : (((j + 1) * ((j + 2) * ((j + 3) * (j + 4))) : ℕ) : ℝ) =
      24 * ((j + 4).choose 4 : ℝ) := by
    exact_mod_cast h
  push_cast at hc
  nlinarith

theorem moment_four : moment 4 = 2190 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(2 / 3 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
  have h2 := (summable_moment 2).hasSum
  change HasSum _ (moment 2) at h2
  rw [moment_two] at h2
  have h3 := (summable_moment 3).hasSum
  change HasSum _ (moment 3) at h3
  rw [moment_three] at h3
  have h4 := hasSum_choose_mul_geometric_of_norm_lt_one 4 (r := (2 / 3 : ℝ)) (by norm_num)
  have h := ((((h4.mul_left 24).sub (h3.mul_left 10)).sub (h2.mul_left 35)).sub
    (h1.mul_left 50)).sub (h0.mul_left 24)
  have hsum : HasSum (fun j : ℕ => (j : ℝ)^4 * (2 / 3 : ℝ)^j) 2190 := by
    have hval : 24 * (1 / (1 - (2 / 3 : ℝ)) ^ (4 + 1)) - 10 * 222 - 35 * 30 -
        50 * (2 / 3 / (1 - (2 / 3 : ℝ)) ^ 2) - 24 * (1 - (2 / 3 : ℝ))⁻¹ = 2190 := by
      norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ)^4 * (2 / 3 : ℝ)^j) =
        (fun j : ℕ => 24 * (((j + 4).choose 4 : ℝ) * (2 / 3 : ℝ)^j) -
          10 * ((j : ℝ)^3 * (2 / 3 : ℝ)^j) - 35 * ((j : ℝ)^2 * (2 / 3 : ℝ)^j) -
          50 * ((j : ℝ) * (2 / 3 : ℝ)^j) - 24 * (2 / 3 : ℝ)^j) := by
      funext j
      have hc := congrArg (fun t : ℝ => t * (2 / 3 : ℝ)^j) (choose_four_polynomial j)
      nlinarith
    rw [hfun]
    exact h
  exact hsum.tsum_eq

theorem moment_nine_le : moment 9 ≤ 21427701120 := by
  have hp (j : ℕ) : (j : ℝ)^9 ≤ (Nat.factorial 9 : ℝ) * ((j + 9).choose 9 : ℝ) := by
    have hchoose := Nat.pow_le_choose (α := ℝ) 9 (j + 9)
    have heq : j + 9 + 1 - 9 = j + 1 := by omega
    rw [heq] at hchoose
    have hpow : (j : ℝ)^9 ≤ ((j + 1 : ℕ) : ℝ)^9 := by
      gcongr
      exact_mod_cast Nat.le_succ j
    have hfac : (0 : ℝ) < (Nat.factorial 9 : ℝ) := by norm_num
    have h := (div_le_iff₀ hfac).mp hchoose
    nlinarith
  have hg := summable_choose_mul_geometric_of_norm_lt_one 9
    (r := (2 / 3 : ℝ)) (by norm_num)
  have hle := (summable_moment 9).tsum_le_tsum
    (fun j => by
      have hj := hp j
      have hq : 0 ≤ (2 / 3 : ℝ)^j := by positivity
      have hprod := mul_nonneg (sub_nonneg.mpr hj) hq
      nlinarith) (hg.mul_left (Nat.factorial 9 : ℝ))
  have hsum : (∑' j : ℕ, ((j + 9).choose 9 : ℝ) * (2 / 3 : ℝ)^j) = 3^10 := by
    rw [tsum_choose_mul_geometric_of_norm_lt_one 9 (r := (2 / 3 : ℝ)) (by norm_num)]
    norm_num
  change (∑' j : ℕ, (j : ℝ)^9 * (2 / 3 : ℝ)^j) ≤ _ at hle
  rw [tsum_mul_left, hsum] at hle
  norm_num at hle
  exact hle

end DoubleSumMoments

namespace DoubleSumBounds

noncomputable def major (t a b d : ℝ) (j : ℕ) : ℝ :=
  (2 / 3 : ℝ)^j * (1 + ((j : ℝ)*d - a*(j : ℝ)^2 - b*(j : ℝ)^3) +
    (a*(5*(j : ℝ)-(j : ℝ)^2))^2/2 + 1000*t^3*(j : ℝ)^9)

theorem major_has_sum (t a b d : ℝ) :
    HasSum (major t a b d)
      (3 + 6*d - 30*a - 222*b + 360*a^2 + 1000*t^3*DoubleSumMoments.moment 9) := by
  have h0 := (DoubleSumMoments.summable_moment 0).hasSum
  change HasSum _ (DoubleSumMoments.moment 0) at h0
  rw [DoubleSumMoments.moment_zero] at h0
  have h1 := (DoubleSumMoments.summable_moment 1).hasSum
  change HasSum _ (DoubleSumMoments.moment 1) at h1
  rw [DoubleSumMoments.moment_one] at h1
  have h2 := (DoubleSumMoments.summable_moment 2).hasSum
  change HasSum _ (DoubleSumMoments.moment 2) at h2
  rw [DoubleSumMoments.moment_two] at h2
  have h3 := (DoubleSumMoments.summable_moment 3).hasSum
  change HasSum _ (DoubleSumMoments.moment 3) at h3
  rw [DoubleSumMoments.moment_three] at h3
  have h4 := (DoubleSumMoments.summable_moment 4).hasSum
  change HasSum _ (DoubleSumMoments.moment 4) at h4
  rw [DoubleSumMoments.moment_four] at h4
  have h9 := (DoubleSumMoments.summable_moment 9).hasSum
  change HasSum _ (DoubleSumMoments.moment 9) at h9
  have h := ((((h0.add (h1.mul_left d)).sub (h2.mul_left a)).sub (h3.mul_left b)).add
    (((h2.mul_left 25).sub (h3.mul_left 10)).add h4 |>.mul_left (a^2/2))).add
      (h9.mul_left (1000*t^3))
  have hval : 3 + d*6 - a*30 - b*222 + (a^2/2)*(25*30 - 10*222 + 2190) +
      (1000*t^3)*DoubleSumMoments.moment 9 =
      3 + 6*d - 30*a - 222*b + 360*a^2 + 1000*t^3*DoubleSumMoments.moment 9 := by ring
  rw [hval] at h
  have hfun : major t a b d = fun j : ℕ =>
      ((j : ℝ)^0 * (2/3 : ℝ)^j + d*((j : ℝ)^1 * (2/3 : ℝ)^j) -
        a*((j : ℝ)^2 * (2/3 : ℝ)^j) - b*((j : ℝ)^3 * (2/3 : ℝ)^j)) +
        (a^2/2)*(25*((j : ℝ)^2 * (2/3 : ℝ)^j) -
          10*((j : ℝ)^3 * (2/3 : ℝ)^j) + ((j : ℝ)^4 * (2/3 : ℝ)^j)) +
        (1000*t^3)*((j : ℝ)^9 * (2/3 : ℝ)^j) := by
    funext j
    simp only [major, pow_zero, pow_one]
    ring
  rw [hfun]
  exact h

theorem major_sum_lt_two {N : ℕ} {t a b d : ℝ}
    (ht0 : 0 ≤ t)
    (hnonneg : ∀ j : ℕ, 1 ≤ j → 0 ≤ major t a b d j)
    (hmargin : 6*d - 30*a - 222*b + 360*a^2 + 1000000000000000*t^3 < 0) :
    (∑ j ∈ Ico 1 N, major t a b d j) < 2 := by
  have hnonneg_all (j : ℕ) : 0 ≤ major t a b d j := by
    by_cases hj : j = 0
    · simp [major, hj]
    · exact hnonneg j (by omega)
  have hsum := (major_has_sum t a b d).summable.sum_le_tsum
    (insert 0 (Ico 1 N)) (fun j hj => hnonneg_all j)
  have hzero : 0 ∉ Ico 1 N := by simp
  rw [sum_insert hzero] at hsum
  have h0 : major t a b d 0 = 1 := by simp [major]
  rw [h0, (major_has_sum t a b d).tsum_eq] at hsum
  have ht3 : 0 ≤ t^3 := by positivity
  have h9 := mul_le_mul_of_nonneg_left DoubleSumMoments.moment_nine_le (show 0 ≤ 1000*t^3 by positivity)
  nlinarith

end DoubleSumBounds

namespace DoubleSumBounds

noncomputable def invN (N : ℕ) : ℝ := (N : ℝ)⁻¹
noncomputable def coefA (N n : ℕ) : ℝ := (n : ℝ) / (2 * (N : ℝ)^2)
noncomputable def coefB (N n : ℕ) : ℝ := (n : ℝ) / (3 * (N : ℝ)^3)
noncomputable def delta (N n : ℕ) : ℝ := Real.log (3/2) - (n : ℝ) / (N : ℝ)

theorem normalized_term_le {N n j : ℕ} (hN : 4 ≤ N) (hj1 : 1 ≤ j) (hjN : j < N)
    (ht1 : invN N ≤ 1/4)
    (ha0 : 0 < coefA N n) (ha : coefA N n ≤ invN N / 2)
    (hb : coefB N n ≤ (invN N)^2 / 3)
    (hd0 : 0 ≤ delta N n) (hd : delta N n ≤ 2*invN N)
    (hclose : |delta N n - 5*coefA N n| ≤ 4*(invN N)^2)
    (hd2 : (delta N n)^2 ≤ 2*coefA N n) :
    (1 - (j : ℝ)/(N : ℝ))^n ≤ major (invN N) (coefA N n) (coefB N n) (delta N n) j := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hjr : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hjlt : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
  have hjone : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hratio0 : 0 ≤ (j : ℝ)/(N : ℝ) := div_nonneg hjr hNr.le
  have hratio1 : (j : ℝ)/(N : ℝ) < 1 := (div_lt_one hNr).2 hjlt
  have hpos : 0 < 1 - (j : ℝ)/(N : ℝ) := by linarith
  have hlog := DoublePowerSum.log_one_sub_cubic ((j : ℝ)/(N : ℝ)) hratio0 hratio1
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hlog' := mul_le_mul_of_nonneg_left hlog hn
  have heq : (n : ℝ) * (-((j : ℝ)/(N : ℝ)) - ((j : ℝ)/(N : ℝ))^2/2 -
      ((j : ℝ)/(N : ℝ))^3/3) =
      -(j : ℝ)*Real.log (3/2 : ℝ) + ((j : ℝ)*delta N n - coefA N n*(j : ℝ)^2 -
        coefB N n*(j : ℝ)^3) := by
    simp only [delta, coefA, coefB, div_eq_mul_inv, mul_inv_rev]
    ring
  have hexp := Real.exp_le_exp.mpr (hlog'.trans_eq heq)
  have hbase : Real.exp (-(j : ℝ)*Real.log (3/2 : ℝ)) = (2/3 : ℝ)^j := by
    rw [show -(j : ℝ)*Real.log (3/2 : ℝ) = -((j : ℝ)*Real.log (3/2 : ℝ)) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3/2)]
    rw [← inv_pow]
    congr 1
    norm_num
  have hnorm : (1 - (j : ℝ)/(N : ℝ))^n =
      Real.exp ((n : ℝ)*Real.log (1 - (j : ℝ)/(N : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  have ht0 : 0 ≤ invN N := by unfold invN; positivity
  have hb0 : 0 ≤ coefB N n := by unfold coefB; positivity
  have hmajor := DoublePowerSum.exp_polynomial_majorant ht0 ht1 hjone ha0 ha hb0 hb hd0 hd hclose hd2
  calc
    _ = Real.exp ((n : ℝ)*Real.log (1 - (j : ℝ)/(N : ℝ))) := hnorm
    _ ≤ Real.exp (-(j : ℝ)*Real.log (3/2 : ℝ) + ((j : ℝ)*delta N n -
          coefA N n*(j : ℝ)^2 - coefB N n*(j : ℝ)^3)) := hexp
    _ = (2/3 : ℝ)^j * Real.exp ((j : ℝ)*delta N n -
          coefA N n*(j : ℝ)^2 - coefB N n*(j : ℝ)^3) := by rw [Real.exp_add, hbase]
    _ ≤ major (invN N) (coefA N n) (coefB N n) (delta N n) j := by
      unfold major
      exact mul_le_mul_of_nonneg_left hmajor (by positivity)

theorem normalized_sum_lt_two {N n : ℕ} (hN : 4 ≤ N)
    (ht1 : invN N ≤ 1/4)
    (ha0 : 0 < coefA N n) (ha : coefA N n ≤ invN N / 2)
    (hb : coefB N n ≤ (invN N)^2 / 3)
    (hd0 : 0 ≤ delta N n) (hd : delta N n ≤ 2*invN N)
    (hclose : |delta N n - 5*coefA N n| ≤ 4*(invN N)^2)
    (hd2 : (delta N n)^2 ≤ 2*coefA N n)
    (hmargin : 6*delta N n - 30*coefA N n - 222*coefB N n + 360*(coefA N n)^2 +
      1000000000000000*(invN N)^3 < 0) :
    (∑ j ∈ Ico 1 N, (1 - (j : ℝ)/(N : ℝ))^n) < 2 := by
  have ht0 : 0 ≤ invN N := by unfold invN; positivity
  have hb0 : 0 ≤ coefB N n := by unfold coefB; positivity
  have hnonneg (j : ℕ) (hj : 1 ≤ j) :
      0 ≤ major (invN N) (coefA N n) (coefB N n) (delta N n) j := by
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have he := DoublePowerSum.exp_polynomial_majorant ht0 ht1 hj1 ha0 ha hb0 hb hd0 hd hclose hd2
    exact mul_nonneg (by positivity) (le_trans (Real.exp_pos _).le he)
  refine lt_of_le_of_lt ?_ (major_sum_lt_two (N := N) ht0 hnonneg hmargin)
  apply sum_le_sum
  intro j hj
  obtain ⟨hj1, hjN⟩ := Finset.mem_Ico.mp hj
  exact normalized_term_le hN hj1 hjN ht1 ha0 ha hb hd0 hd hclose hd2

theorem sum_fails_of_normalized {N n : ℕ} (hN : 4 ≤ N)
    (hsum : (∑ j ∈ Ico 1 N, (1 - (j : ℝ)/(N : ℝ))^n) < 2) :
    ¬ 2 * N^n ≤ ∑ k ∈ Ico 1 N, k^n := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpow : 0 < (N : ℝ)^n := pow_pos hNr n
  have hset : Icc 1 (N-1) = Ico 1 N := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  have hreflect := Finset.sum_Ico_reflect (fun k : ℕ => (k : ℝ)^n) 1
    (m := N) (n := N) (by omega)
  have hreflect' : (∑ j ∈ Ico 1 N, ((N-j : ℕ) : ℝ)^n) =
      ∑ j ∈ Ico 1 N, (j : ℝ)^n := by
    simpa using hreflect
  have hid : (N : ℝ)^n * (∑ j ∈ Ico 1 N, (1 - (j : ℝ)/(N : ℝ))^n) =
      ∑ j ∈ Ico 1 N, (j : ℝ)^n := by
    rw [Finset.mul_sum, ← hreflect']
    apply sum_congr rfl
    intro j hj
    have hjN : j ≤ N := (mem_Ico.mp hj).2.le
    rw [← mul_pow, Nat.cast_sub hjN]
    congr 1
    field_simp [ne_of_gt hNr]
  have hlt := mul_lt_mul_of_pos_left hsum hpow
  rw [hid] at hlt
  intro hbad
  have hcast : 2 * (N : ℝ)^n ≤ ∑ k ∈ Ico 1 N, (k : ℝ)^n := by
    exact_mod_cast hbad
  linarith


end DoubleSumBounds

namespace DoubleSumCert

def exponent : ℕ := 270423632827570868026408634195029362848208743602043826459402935026119322382015210317197662298170372124480481086914066238190544368634158396766977380902011062506046319561039469913410301483320508184847422899407795669040384898890496679683639684363680202965483305847184314092654355937716769071179769816854406080102570532236145442737026142778127622729088253324671727126590030377158738186286617768790681343880545271259982498293039654190995934348719590459035388632477032300757491902145670914459886351799691414982904525797900215978507943944133031949757316564107191906193264119742580218282798373843246511530376519711077418663922413092556867445046992904002626308133542208675384344909450157222508896865875409331773719979733614697489885423789895945242697545138499076592835463226698666056444785078507229736448737271258515243285639114122402584588856084000274069701630096304607863324048014738990461126215198141870391646449274121759925263292103793196521864684676487747029159074745310010123869984660841543677379175010932282737228731265571256518185493967703267346763304481773295267166013670259142567281394037099795457542439643431771817237207339665520871371237560410257490374160992452648107656582058765743605913780374123064887363769755332919890287803937359527503494368365742468036714703002914658204857810855819026203884956635872346219487388071457306907578247376442661875704649816520060043984629377959593153037661545533283580402685305571666818300265946028235253932487793404050846778919829026594358853504669534426689205177861296501448336899622554124020427953461303202428242746743020703679404925683811961921578777009253854705870847977506
def threshold : ℕ := 666946741951050904905543240534736216987438472536395437528957135430100538890817088608693090406706959308902651193759377527752695158532222872203511340470475447353314887913794857693100562435999523000035703941204418840456894300119971871967180980853135034479439356614658198263337462459843857123609282377607787613587488840100000063072764982422723074999672477951741000438844164115010217229771717894503297350545603223939680280088819655655631559974805576332111135334549485796022699044729651819750023161748348946397626736499292258376381126322015903342564445896059102599057027841816855885757763207762101088060262844234296853944554623253321222419966635977867613921145505574932799725485127680232536165673088850489981345769487923930008815172986012919058919997179633719805715747752472380086602468484155219641991825639920848865738233508478782411154542744897581392371485992045014157570290160409947884519044898268190118433857129657991775833032540063309207593718238719060327026137535802446322236333241218493574599231719240202418908789659762996053109378723503928947501063552602313007318520928548180876404314465634322505844864642227029448071410163846935815376202622382843056641029209622393950507221610334348720273773478383546522603613101581083352536482050156536112758444603689799524639929317835346958980265963582310531390508387910361762232021917608712868586329474363025920964589973785682366738886658799178172597923919454341214373224955299388575940373288262832716507741421131274960566913083590264747067267807169147171210522714855493699961042775565396567967044911439645898950262233435357765904811728927235045244524865728314421999317241695
def logNumerator : ℕ := 405465108108164381978013115464349136571990423462494197614014324144100671248914251267752427817313401245968548045387180008682483990172389264020131119132201448672435198355009931989066660220469286432619220201431413565906471442577989772122875011250846082677287302493890465363739878851538628980221365329558147396866189710621490146630375317263855458337701695721926594926551302233689055571829235456326535053183450677719813773771938123119538803648950067261490799444766959627245462100025416882592828202282562465091378041231441143248425535854917126081469880684842351711928819174484940191760054168659429453816674205010509565695631736201122840059969673371993698316253035975608501061838650961729819789416138332287058445637253802762132630741053867242775093155086784807273010089973297879164995129979597369906457058308995756215089310677394599934892442987237332403035578549547617232509139372762359800294553705225810168842339416772580039489377898647818265280911881574318720264420505933325748936596124860504764058943797575305880132973590216957795259222832151826723621529068445736002708184741700100014122791081472531367824772731747504698588455524349932556296080832791122563041896311827353911713905594926971957853628501220212756164891724420324032734668536740411508289573019198564285145443689736869384624367216125657839697826865671383173626988096241563276795712248481451789331208072668124761539954495040148457566665080051582745202249465714273610573803199261576683688918812119151828773250681741176195400488409647709241096884757820425599006003777927025554833108575836654469149586407980370659501026398518918980609643008109207861494943051028268061426349098495241589671835454260916717763020885832944704616238228214125339015069989295577949262676750692101090914016999334655712383356013309871565718462256680004049407861632411935783857298437673549834625123836649190290039910142085116014298436542787035998659766003143179635410278528355005593736433490590886904389204798205522783655467025265784670886089890701031696537498081407532632884470353832393989381040460075381880797418808623986885990832006897701586644585527276530293425831259411592723662823308095896980528442191796615360157210214242550051626859497608411076004173798430777961066243101286388235644627785290431685413130692529387321600148181028337317381579864277312568562394899267321108789663530047073009413288565764830501689129104281953222916506840845107370257837746399732498075598961660199131290565072478926477197558062179811226729698034745203423096176814309128425369482928855444862109419169085281818505867573671020907967805356707502773495705594120050372332040217918904904465135928292924604355258709161101340073081668366428341742480561986727409334168782779933620151759302189590852181241380847917303690232526648111882725100836303890114189102401603683073805731655582804323483645587470634053812597458675777558814125437586105994901576806334403872693200301469623025036881781143587141002310930037648436872368111489591512837307024306145433892863063466468862357512578357242247853700245630297221391184510136719976132799055816585330866692640804358552442775639482633982000876591154791706724254854106113143568357025238601334390243352487511166532454440567577719402357676293301091194880819918102874532644710153017552786558745504089218
def logScale : ℕ := 10^3240
def lowerQ : ℚ := (logNumerator : ℚ) / logScale
def upperQ : ℚ := ((logNumerator+1 : ℕ) : ℚ) / logScale

def tQ : ℚ := 1/(threshold:ℚ)
def aQ : ℚ := (exponent:ℚ)/(2*(threshold:ℚ)^2)
def bQ : ℚ := (exponent:ℚ)/(3*(threshold:ℚ)^3)
def dLowQ : ℚ := lowerQ - (exponent:ℚ)/(threshold:ℚ)
def dHighQ : ℚ := upperQ - (exponent:ℚ)/(threshold:ℚ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem numeric_bounds :
    0 < exponent ∧ 4 ≤ threshold ∧ 0 < lowerQ ∧ tQ ≤ 1/4 ∧
    0 < aQ ∧ aQ ≤ tQ/2 ∧ bQ ≤ tQ^2/3 ∧ 0 ≤ dLowQ ∧ dHighQ ≤ 2*tQ ∧
    -(4*tQ^2) ≤ dLowQ-5*aQ ∧ dHighQ-5*aQ ≤ 4*tQ^2 ∧ dHighQ^2 ≤ 2*aQ ∧
    6*dHighQ-30*aQ-222*bQ+360*aQ^2+1000000000000000*tQ^3 < 0 ∧
    (threshold:ℚ)-7/2 ≤ (exponent:ℚ)/upperQ ∧ (exponent:ℚ)/lowerQ < (threshold:ℚ)-5/2 := by
  decide +kernel

open Finset

noncomputable def t : ℝ := 1/(threshold:ℝ)
noncomputable def a : ℝ := (exponent:ℝ)/(2*(threshold:ℝ)^2)
noncomputable def b : ℝ := (exponent:ℝ)/(3*(threshold:ℝ)^3)
noncomputable def d : ℝ := Real.log (3/2) - (exponent:ℝ)/(threshold:ℝ)

private theorem witness_facts (hl : (lowerQ : ℝ) ≤ Real.log (3/2))
    (hu : Real.log (3/2) ≤ (upperQ : ℝ)) :
    4 ≤ threshold ∧ t ≤ 1/4 ∧ 0 < a ∧ a ≤ t/2 ∧ b ≤ t^2/3 ∧
    0 ≤ d ∧ d ≤ 2*t ∧ |d-5*a| ≤ 4*t^2 ∧ d^2 ≤ 2*a ∧
    6*d-30*a-222*b+360*a^2+1000000000000000*t^3 < 0 ∧
    round ((exponent:ℝ)/Real.log (3/2) + 3) = (threshold : ℤ) := by
  obtain ⟨hn, hm, hlpos, htmax, hapos, hamax, hbmax,
    hd0, hdup, hlow, hhigh, hsq, hmargin, hround1, hround2⟩ := numeric_bounds
  have dl : (dLowQ : ℝ) ≤ d := by simpa [dLowQ, d] using sub_le_sub_right hl ((exponent:ℝ)/threshold)
  have du : d ≤ (dHighQ : ℝ) := by simpa [dHighQ, d] using sub_le_sub_right hu ((exponent:ℝ)/threshold)
  have hlow' := (Rat.cast_le (K := ℝ)).mpr hlow
  have hhigh' := (Rat.cast_le (K := ℝ)).mpr hhigh
  have hsq' := (Rat.cast_le (K := ℝ)).mpr hsq
  have hmargin' := (Rat.cast_lt (K := ℝ)).mpr hmargin
  have hround1' := (Rat.cast_le (K := ℝ)).mpr hround1
  have hround2' := (Rat.cast_lt (K := ℝ)).mpr hround2
  have htc : (tQ : ℝ) = t := by simp [tQ, t]
  have hac : (aQ : ℝ) = a := by simp [aQ, a]
  have hbc : (bQ : ℝ) = b := by simp [bQ, b]
  push_cast at hlow' hhigh' hsq' hmargin' hround1' hround2'
  simp only [htc, hac, hbc] at hlow' hhigh' hsq' hmargin'
  have hdl : (0:ℝ) ≤ (dLowQ:ℝ) := by exact_mod_cast hd0
  have hd : 0 ≤ d := hdl.trans dl
  refine ⟨hm, ?_, ?_, ?_, ?_, hd, ?_, abs_le.mpr ⟨by linarith, by linarith⟩,
     ((sq_le_sq₀ hd (hd.trans du)).mpr du).trans hsq', by linarith, ?_⟩
  · rw [← htc]
    simpa using (Rat.cast_le (K := ℝ)).mpr htmax
  · rw [← hac]
    exact_mod_cast hapos
  · rw [← hac, ← htc]
    exact_mod_cast hamax
  · rw [← hbc, ← htc]
    exact_mod_cast hbmax
  · refine du.trans ?_
    rw [← htc]
    exact_mod_cast hdup
  · apply round_eq_iff.mpr
    change ((threshold:ℕ):ℝ) - 1/2 ≤ (exponent:ℝ)/Real.log (3/2)+3 ∧
      (exponent:ℝ)/Real.log (3/2)+3 < ((threshold:ℕ):ℝ)+1/2
    have hlowpos : (0 : ℝ) < (lowerQ : ℝ) := by exact_mod_cast hlpos
    have hmono1 := div_le_div_of_nonneg_left (Nat.cast_nonneg exponent) (hlowpos.trans_le hl) hu
    have hmono2 := div_le_div_of_nonneg_left (Nat.cast_nonneg exponent) hlowpos hl
    constructor <;> linarith

end DoubleSumCert

namespace DoubleSumLog
open Classical
noncomputable section

def den (i : ℕ) : ℕ := (2*i+1)*5^(2*i+1)
def sumnat (C K : ℕ) : ℕ := ∑ i ∈ range K, C / den i

theorem div_floor_bounds (C d : ℕ) (hd : 0 < d) :
    ((C / d : ℕ) : ℝ) ≤ (C : ℝ) / d ∧ (C : ℝ) / d < ((C / d : ℕ) : ℝ) + 1 := by
  have h₁ : (C / d) * d ≤ C := Nat.div_mul_le_self C d
  have h₂ : C < (C / d + 1) * d := by
    have h := Nat.mod_lt C hd
    have h' := Nat.mod_add_div C d
    nlinarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hd').2
    exact_mod_cast h₁
  · apply (div_lt_iff₀ hd').2
    exact_mod_cast h₂

theorem term_floor_bounds (C i : ℕ) :
    ((C / den i : ℕ) : ℝ) ≤ (C : ℝ) * ((1/5 : ℝ)^(2*i+1)/(2*i+1)) ∧
    (C : ℝ) * ((1/5 : ℝ)^(2*i+1)/(2*i+1)) < ((C / den i : ℕ) : ℝ) + 1 := by
  have hd : 0 < den i := by unfold den; positivity
  have h := div_floor_bounds C (den i) hd
  have he : (C : ℝ) / (den i : ℝ) = (C : ℝ) * ((1/5 : ℝ)^(2*i+1)/(2*i+1)) := by
    simp only [den, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
    field_simp
    ring
  rwa [he] at h

theorem sumnat_bounds (C K : ℕ) :
    (sumnat C K : ℝ) ≤ (C : ℝ) * ∑ i ∈ range K, ((1/5 : ℝ)^(2*i+1)/(2*i+1)) ∧
    (C : ℝ) * ∑ i ∈ range K, ((1/5 : ℝ)^(2*i+1)/(2*i+1)) ≤ (sumnat C K : ℝ) + K := by
  constructor
  · simp only [sumnat, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact (term_floor_bounds C i).1
  · calc
      (C : ℝ) * ∑ i ∈ range K, ((1/5 : ℝ)^(2*i+1)/(2*i+1)) =
          ∑ i ∈ range K, (C : ℝ) * ((1/5 : ℝ)^(2*i+1)/(2*i+1)) := Finset.mul_sum ..
      _ ≤ ∑ i ∈ range K, (((C / den i : ℕ) : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        exact (term_floor_bounds C i).2.le
      _ = (sumnat C K : ℝ) + K := by simp [sumnat, Finset.sum_add_distrib]

theorem log_bracket (C K : ℕ) (hC : 0 < C) :
    2*(sumnat C K : ℝ)/(C : ℝ) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ 2*((sumnat C K : ℝ)+K)/(C : ℝ) +
      2*(1/5 : ℝ)^(2*K+1)/(1-(1/5 : ℝ)^2) := by
  have hlo := Real.sum_range_le_log_div (x := (1/5 : ℝ)) (by norm_num) (by norm_num) K
  have hhi := Real.log_div_le_sum_range_add (x := (1/5 : ℝ)) (by norm_num) (by norm_num) K
  have hratio : (1 + (1/5 : ℝ)) / (1 - (1/5 : ℝ)) = (3/2 : ℝ) := by norm_num
  rw [hratio] at hlo hhi
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  obtain ⟨hp1,hp2⟩ := sumnat_bounds C K
  have hp1' : (sumnat C K : ℝ)/(C:ℝ) ≤ ∑ i ∈ range K, ((1/5 : ℝ)^(2*i+1)/(2*i+1)) := (div_le_iff₀ hC').2 (by nlinarith [hp1])
  have hp2' : (∑ i ∈ range K, ((1/5 : ℝ)^(2*i+1)/(2*i+1))) ≤ ((sumnat C K : ℝ)+K)/(C:ℝ) := (le_div_iff₀ hC').2 (by nlinarith [hp2])
  simp only [div_eq_mul_inv] at *
  constructor <;> nlinarith
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem sumnat_eval : sumnat (10^3250) 2350 = 2027325540540821909890065577321745682859952117312470988070071620720503356244571256338762139086567006229842740226935900043412419950861946320100655595661007243362175991775049659945333301102346432163096101007157067829532357212889948860614375056254230413386436512469452326818699394257693144901106826647790736984330948553107450733151876586319277291688508478609632974632756511168445277859146177281632675265917253388599068868859690615597694018244750336307453997223834798136227310500127084412964141011412812325456890206157205716242127679274585630407349403424211758559644095872424700958800270843297147269083371025052547828478158681005614200299848366859968491581265179878042505309193254808649098947080691661435292228186269013810663153705269336213875465775433924036365050449866489395824975649897986849532285291544978781075446553386972999674462214936186662015177892747738086162545696863811799001472768526129050844211697083862900197446889493239091326404559407871593601322102529666628744682980624302523820294718987876529400664867951084788976296114160759133618107645342228680013540923708500500070613955407362656839123863658737523492942277621749662781480404163955612815209481559136769558569527974634859789268142506101063780824458622101620163673342683702057541447865095992821425727218448684346923121836080628289198489134328356915868134940481207816383978561242407258946656040363340623807699772475200742287833325400257913726011247328571368052869015996307883418444594060595759143866253408705880977002442048238546205484423789102127995030018889635127774165542879183272345747932039901853297505131992594594903048215040546039307474715255141340307131745492476207948359177271304583588815104429164723523081191141070626695075349946477889746313383753460505454570084996673278561916780066549357828592311283400020247039308162059678919286492188367749173125619183245951450199550710425580071492182713935179993298830015715898177051392641775027968682167452954434521946023991027613918277335126328923354430449453505158482687490407037663164422351769161969946905202300376909403987094043119934429954160034488507933222927636382651467129156297057963618314116540479484902642210958983076800786051071212750258134297488042055380020868992153889805331215506431941178223138926452158427065653462646936608000740905141686586907899321386562842811974496336605543948317650235365047066442828824152508445645521409766114582534204225536851289188731998662490377994808300995656452825362394632385987790310899056133648490173726017115480884071545642126847414644277224310547095845426409092529337868355104539839026783537513867478527970600251861660201089594524522325679641464623021776293545805506700365408341832141708712402809933637046670843913899668100758796510947954260906206904239586518451162633240559413625504181519450570945512008018415369028658277914021617418227937353170269062987293378887794070627187930529974507884031672019363466001507348115125184408905717935705011554650188242184361840557447957564186535121530727169464315317332344311787562891786211239268501228151486106955922550683599880663995279082926654333463204021792762213878197413169910004382955773958533621274270530565717841785126193006671951216762437555832662272202837888597011788381466505455974404099590514372663223550765087763932793727520446090798252921 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem log_bounds : ((DoubleSumCert.lowerQ : ℚ) : ℝ) ≤ Real.log (3/2) ∧
    Real.log (3/2) ≤ ((DoubleSumCert.upperQ : ℚ) : ℝ) := by
  have h := log_bracket (10^3250) 2350 (pow_pos (by decide) _)
  have hloQ : DoubleSumCert.lowerQ ≤ 2*(sumnat (10^3250) 2350 : ℚ) / (10^3250 : ℕ) := by
    rw [sumnat_eval]
    decide +kernel
  have hhiQ : 2*((sumnat (10^3250) 2350 : ℚ)+2350)/(10^3250 : ℕ) +
      2*(1/5 : ℚ)^(2*2350+1)/(1-(1/5 : ℚ)^2) ≤ DoubleSumCert.upperQ := by
    rw [sumnat_eval]
    decide +kernel
  have hlo : ((DoubleSumCert.lowerQ : ℚ) : ℝ) ≤ 2*(sumnat (10^3250) 2350 : ℝ) / (10^3250 : ℕ) := by
    have hcast := (Rat.cast_le.mpr hloQ : (DoubleSumCert.lowerQ : ℝ) ≤ ((2*(sumnat (10^3250) 2350 : ℚ) / (10^3250 : ℕ) : ℚ) : ℝ))
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_sub, Rat.cast_ofNat, Rat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hhi : 2*((sumnat (10^3250) 2350 : ℝ)+2350)/(10^3250 : ℕ) +
      2*(1/5 : ℝ)^(2*2350+1)/(1-(1/5 : ℝ)^2) ≤ ((DoubleSumCert.upperQ : ℚ) : ℝ) := by
    have hcast := (Rat.cast_le.mpr hhiQ : ((2*((sumnat (10^3250) 2350 : ℚ)+2350)/(10^3250 : ℕ) + 2*(1/5 : ℚ)^(2*2350+1)/(1-(1/5 : ℚ)^2) : ℚ) : ℝ) ≤ (DoubleSumCert.upperQ : ℝ))
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_sub, Rat.cast_ofNat, Rat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hcast
  constructor <;> linarith

end
end DoubleSumLog

open DoubleSumCert in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a332102.main) := by
  obtain ⟨hl, hu⟩ := DoubleSumLog.log_bounds
  intro hmain
  obtain ⟨hN,ht,ha,ha',hb,hd,hd',hc,hs,hm,hr⟩ := witness_facts hl hu
  have hfailure := DoubleSumBounds.sum_fails_of_normalized hN
    (DoubleSumBounds.normalized_sum_lt_two (n := exponent) hN
      (by simpa only [t, one_div, DoubleSumBounds.invN] using ht)
      ha (by simpa only [t, one_div, DoubleSumBounds.invN, a, DoubleSumBounds.coefA] using ha')
      (by simpa only [t, one_div, DoubleSumBounds.invN, b, DoubleSumBounds.coefB] using hb)
      hd (by simpa only [t, one_div, DoubleSumBounds.invN, d, DoubleSumBounds.delta] using hd')
      (by simpa only [t, one_div, DoubleSumBounds.invN, d, DoubleSumBounds.delta, a, DoubleSumBounds.coefA] using hc)
      hs (by simpa only [t, one_div, DoubleSumBounds.invN, d, DoubleSumBounds.delta, a, DoubleSumBounds.coefA,
        b, DoubleSumBounds.coefB] using hm))
  obtain ⟨m, hm, hround⟩ := hmain exponent
  have heq : m = threshold := by exact_mod_cast hround.trans hr
  subst m
  exact hfailure hm.1.2
