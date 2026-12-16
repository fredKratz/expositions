import OMAStatements.S_oeis_a010049

open Finset Polynomial OMA.S_oeis_a010049

private noncomputable def d : ℂ := (Real.sqrt 5 : ℝ)
private noncomputable def p : ℂ := (Real.goldenRatio : ℝ)
private noncomputable def q : ℂ := (Real.goldenConj : ℝ)

private theorem pSq : p ^ 2 = p + 1 := by
  unfold p
  exact_mod_cast Real.goldenRatio_sq

private theorem qSq : q ^ 2 = q + 1 := by
  unfold q
  exact_mod_cast Real.goldenConj_sq

private theorem pAddQ : p + q = 1 := by
  unfold p q
  exact_mod_cast Real.goldenRatio_add_goldenConj

private theorem pSubQ : p - q = d := by
  unfold p q d
  exact_mod_cast Real.goldenRatio_sub_goldenConj

private theorem dSq : d ^ 2 = 5 := by
  unfold d
  exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)

private theorem binet (n : ℕ) : d * (Nat.fib n : ℂ) = p ^ n - q ^ n := by
  unfold d p q
  rw [mul_comm]
  exact_mod_cast (eq_div_iff (show Real.sqrt 5 ≠ 0 by positivity)).mp (Real.coe_fib_eq n)

private def U (r : ℂ) (n : ℕ) : ℂ := (n : ℂ) * r ^ (n - 1)

private theorem powStep (r : ℂ) (hr : r ^ 2 = r + 1) (n : ℕ) :
    r ^ (n + 2) = r ^ (n + 1) + r ^ n := by
  rw [pow_add r n 2, pow_succ r n, hr, mul_add, mul_one]

private theorem weightedStep (r : ℂ) (hr : r ^ 2 = r + 1) (n : ℕ) :
    U r (n + 2) = U r (n + 1) + U r n + (2 * r - 1) * r ^ n := by
  cases n with
  | zero => simp [U]
  | succ n =>
    simp only [U, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [show n + 1 + 2 - 1 = n + 2 by omega, pow_add r n 2, pow_succ r n]
    linear_combination ((n : ℂ) + 1) * r ^ n * hr

private noncomputable def expr (n : ℕ) : ℂ :=
  d * (U p n + U q n) + 3 * (p ^ n - q ^ n)

private theorem exprStep (n : ℕ) :
    expr (n + 2) = expr (n + 1) + expr n + 5 * d * (Nat.fib n : ℂ) := by
  have hp : 2 * p - 1 = d := by linear_combination pSubQ + pAddQ
  have hq : 2 * q - 1 = -d := by linear_combination pAddQ - pSubQ
  calc
    _ = expr (n + 1) + expr n + d ^ 2 * (p ^ n - q ^ n) := by
      simp only [expr, weightedStep p pSq n, weightedStep q qSq n, powStep p pSq n,
        powStep q qSq n, hp, hq]
      ring
    _ = _ := by rw [dSq, ← binet]; ring

private theorem recurrence (n : ℕ) : a (n + 2) = a (n + 1) + a n + Nat.fib n := by
  cases n <;> rfl

private theorem closedForm (n : ℕ) : 5 * d * (a n : ℂ) = expr n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [expr, U, a]
  | one =>
    simp [expr, U, a, pSubQ]
    ring
  | more n h₀ h₁ =>
    rw [recurrence, Nat.cast_add, Nat.cast_add, exprStep, ← h₀, ← h₁]
    ring

private theorem binomialSum (r z : ℂ) (n : ℕ) :
    (∑ k ∈ range (n + 1), (n.choose k : ℂ) * r ^ (n - k) * (-z) ^ k) = (r - z) ^ n := by
  rw [sub_eq_neg_add, add_pow]
  apply sum_congr rfl
  intro k _
  ring

private theorem weightedSum (r z : ℂ) (n : ℕ) :
    (∑ k ∈ range (n + 1), (n.choose k : ℂ) * U r (n - k) * (-z) ^ k) = U (r - z) n := by
  cases n with
  | zero => simp [U]
  | succ n =>
    rw [sum_range_succ]
    norm_num [U, Nat.succ_sub_one, ← binomialSum r z n, mul_sum]
    apply sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simpa using mem_range.mp hk
    have choose : ((n + 1).choose k : ℂ) * ((n + 1 - k : ℕ) : ℂ) =
        ((n : ℂ) + 1) * (n.choose k : ℂ) := by
      exact_mod_cast (Nat.choose_mul_succ_eq n k).symm.trans (Nat.mul_comm _ _)
    rw [show n + 1 - k - 1 = n - k by omega]
    linear_combination r ^ (n - k) * (-z) ^ k * choose

private theorem transformed (n : ℕ) (z : ℂ) :
    5 * d * (F2neg n).eval z =
      d * (U (p - z) n + U (q - z) n) + 3 * ((p - z) ^ n - (q - z) ^ n) := by
  simp only [F2neg, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_neg, eval_X]
  rw [mul_sum]
  calc
    _ = ∑ k ∈ range (n + 1), (n.choose k : ℂ) * expr (n - k) * (-z) ^ k := by
      apply sum_congr rfl
      intro k _
      rw [← closedForm]
      ring
    _ = _ := by
      have split (k : ℕ) : (n.choose k : ℂ) * expr (n - k) * (-z) ^ k =
          d * ((n.choose k : ℂ) * U p (n - k) * (-z) ^ k) +
          d * ((n.choose k : ℂ) * U q (n - k) * (-z) ^ k) +
          (3 * ((n.choose k : ℂ) * p ^ (n - k) * (-z) ^ k) -
           3 * ((n.choose k : ℂ) * q ^ (n - k) * (-z) ^ k)) := by
        unfold expr
        ring
      simp only [split, sum_add_distrib, sum_sub_distrib, ← mul_sum, weightedSum, binomialSum]
      ring

private theorem nearFar (z : ℂ) (b : ℝ) (hb : 0 < b) (hz : 0 < z.re) :
    ‖(b : ℂ) - z‖ < ‖(b : ℂ) + z‖ := by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.add_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_add, zero_sub]
  nlinarith [mul_pos hb hz]

private theorem termCompare (z : ℂ) (r b : ℝ) (hr : 0 < r) (hb : 0 < b) (hz : 0 < z.re)
    (n : ℕ) :
    ‖((b : ℂ) - 3 * z) * ((r : ℂ) - z) ^ n‖ < ‖((b : ℂ) + 3 * z) * ((r : ℂ) + z) ^ n‖ := by
  have hbase := nearFar z r hr hz
  have hfactor := nearFar (3 * z) b hb (by simpa using mul_pos (by norm_num : (0:ℝ) < 3) hz)
  simp only [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hbase.le n) (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_right hfactor (pow_pos ((norm_nonneg _).trans_lt hbase) n))

theorem OMA.solution : type_of% @OMA.S_oeis_a010049.main := by
  intro n hn z zeroEval
  let r : ℝ := Real.sqrt 5 / 2
  let b : ℝ := Real.sqrt 5 * (n : ℝ) + 3 * r
  let v : ℂ := 1 / 2 - z
  have hr : 0 < r := by dsimp [r]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hp : p - z = (r : ℂ) + v := by
    simp [p, r, v, Real.goldenRatio]
    ring
  have hq : q - z = -((r : ℂ) - v) := by
    simp [q, r, v, Real.goldenConj]
    ring
  have hpFactor : d * (n : ℂ) + 3 * (p - z) = (b : ℂ) + 3 * v := by
    rw [hp]
    simp [b, d]
    ring
  have hqFactor : d * (n : ℂ) - 3 * (q - z) = (b : ℂ) - 3 * v := by
    rw [hq]
    simp [b, d]
    ring
  have hsum := transformed n z
  rw [zeroEval, mul_zero] at hsum
  have fac :
      (d * (n : ℂ) + 3 * (p - z)) * (p - z) ^ (n - 1) +
      (d * (n : ℂ) - 3 * (q - z)) * (q - z) ^ (n - 1) = 0 := by
    rw [← show n - 1 + 1 = n by omega, pow_succ, pow_succ] at hsum
    unfold U at hsum
    rw [show n - 1 + 1 = n by omega] at hsum
    linear_combination -hsum
  have hnEq := congrArg norm (eq_neg_of_add_eq_zero_left fac)
  rw [norm_neg, hpFactor, hqFactor, hp, hq] at hnEq
  simp only [norm_mul, norm_pow, norm_neg] at hnEq
  by_contra hbad
  have hv : v.re ≠ 0 := by
    intro h
    apply hbad
    simp [v] at h
    linarith
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · have opp : 0 < (-v).re := by simpa using neg_pos.mpr hneg
    have h := termCompare (-v) r b hr hb opp (n - 1)
    simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, norm_mul, norm_pow] at h
    exact (ne_of_lt h) hnEq
  · have h := termCompare v r b hr hb hpos (n - 1)
    simp only [norm_mul, norm_pow] at h
    exact (ne_of_lt h) hnEq.symm
