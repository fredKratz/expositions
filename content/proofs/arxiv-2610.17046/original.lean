import OMAStatements.S_arxiv_2610_17046
import Mathlib.Analysis.SpecialFunctions.Stirling

open Filter Topology Finset

namespace Arxiv2610

noncomputable def triP (a b c : ℕ) : ℝ :=
  ((a + b + c).factorial : ℝ) /
    ((a.factorial : ℝ) * (b.factorial : ℝ) * (c.factorial : ℝ) * (3 : ℝ) ^ (a + b + c))

noncomputable def q (m k : ℕ) : ℝ :=
  if 2 * k ≤ m then triP (m - 2 * k) k k else 0

noncomputable def q0 (k : ℕ) : ℝ := triP k k k

noncomputable def T (m : ℕ) : ℝ := ∑ k ∈ range (m + 1), q m k

noncomputable def D (m : ℕ) : ℝ :=
  ∑ k ∈ range (m + 1),
    if 3 * k < m then q m k else if m < 3 * k then -q m k else 0

lemma triP_pos (a b c : ℕ) : 0 < triP a b c := by
  unfold triP; positivity

lemma triP_nonneg (a b c : ℕ) : 0 ≤ triP a b c :=
  (triP_pos a b c).le

lemma q_nonneg (m k : ℕ) : 0 ≤ q m k := by
  unfold q; split_ifs
  · exact triP_nonneg _ _ _
  · exact le_rfl

lemma q_eq_zero_of_gt {m k : ℕ} (h : m < 2 * k) : q m k = 0 := by
  unfold q; rw [if_neg (by omega)]

lemma q_three_mul (k : ℕ) : q (3 * k) k = q0 k := by
  unfold q q0
  rw [if_pos (by omega)]
  have h : 3 * k - 2 * k = k := by omega
  rw [h]

lemma q_zero (m : ℕ) : q m 0 = 1 / (3 : ℝ) ^ m := by
  unfold q triP
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  simp only [mul_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, add_zero, Nat.factorial_zero,
    Nat.cast_one, mul_one]
  field_simp

lemma q_one_zero : q 1 0 = 1 / 3 := by simp [q_zero]
lemma q_two_zero : q 2 0 = 1 / 9 := by rw [q_zero]; norm_num
lemma q_two_one : q 2 1 = 2 / 9 := by unfold q triP; norm_num

lemma T_one : T 1 = 1 / 3 := by
  unfold T
  rw [Finset.sum_range_succ, Finset.sum_range_one, q_one_zero, q_eq_zero_of_gt (by omega)]
  ring

lemma T_two : T 2 = 1 / 3 := by
  unfold T
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      q_two_zero, q_two_one, q_eq_zero_of_gt (by omega)]
  ring

lemma q_zeilberger (m k : ℕ) :
    3 * ((m : ℝ) + 2) * q (m + 2) k - (2 * (m : ℝ) + 3) * q (m + 1) k - ((m : ℝ) + 1) * q m k =
      -(4 * ((m : ℝ) + 1) / 3) * (q m k - if k = 0 then 0 else q m (k - 1)) := by
  cases k with
  | zero =>
    simp only [↓reduceIte, sub_zero, q_zero]
    have h3 : (3 : ℝ) ^ m ≠ 0 := by positivity
    rw [pow_succ, pow_succ]
    field_simp; ring
  | succ j =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    by_cases h1 : 2 * (j + 1) ≤ m
    · obtain ⟨r, hr⟩ : ∃ r, m = r + 2 * j + 2 := ⟨m - 2 * (j + 1), by omega⟩
      subst hr
      unfold q triP
      rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      have hsub1 : r + 2 * j + 2 + 2 - 2 * (j + 1) = r + 2 := by omega
      have hsub2 : r + 2 * j + 2 + 1 - 2 * (j + 1) = r + 1 := by omega
      have hsub3 : r + 2 * j + 2 - 2 * (j + 1) = r := by omega
      have hsub4 : r + 2 * j + 2 - 2 * j = r + 2 := by omega
      rw [hsub1, hsub2, hsub3, hsub4]
      have ha1 : r + 2 + (j + 1) + (j + 1) = (r + 2 * j + 2) + 2 := by omega
      have ha2 : r + 1 + (j + 1) + (j + 1) = (r + 2 * j + 2) + 1 := by omega
      have ha3 : r + (j + 1) + (j + 1) = r + 2 * j + 2 := by omega
      have ha4 : r + 2 + j + j = r + 2 * j + 2 := by omega
      rw [ha1, ha2, ha3, ha4]
      set N := r + 2 * j + 2
      have hfacN2 : ((N + 2).factorial : ℝ) = ((N : ℝ) + 2) * ((N : ℝ) + 1) * (N.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hfacN1 : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfacj : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfacr2 : ((r + 2).factorial : ℝ) = ((r : ℝ) + 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hfacr1 : ((r + 1).factorial : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfacN2, hfacN1, hfacj, hfacr2, hfacr1, pow_succ, pow_succ]
      have hN : (N : ℝ) = (r : ℝ) + 2 * (j : ℝ) + 2 := by push_cast [N]; ring
      have h1' : (N.factorial : ℝ) ≠ 0 := by positivity
      have h2' : (j.factorial : ℝ) ≠ 0 := by positivity
      have h3' : (r.factorial : ℝ) ≠ 0 := by positivity
      have h4' : (3 : ℝ) ^ N ≠ 0 := by positivity
      field_simp; rw [hN]; ring
    · by_cases h2 : 2 * (j + 1) = m + 1
      · have hm : m = 2 * j + 1 := by omega
        subst hm
        unfold q triP
        rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        have hsub1 : 2 * j + 1 + 2 - 2 * (j + 1) = 1 := by omega
        have hsub2 : 2 * j + 1 + 1 - 2 * (j + 1) = 0 := by omega
        have hsub4 : 2 * j + 1 - 2 * j = 1 := by omega
        rw [hsub1, hsub2, hsub4]
        have ha1 : 1 + (j + 1) + (j + 1) = (2 * j + 1) + 2 := by omega
        have ha2 : 0 + (j + 1) + (j + 1) = (2 * j + 1) + 1 := by omega
        have ha4 : 1 + j + j = 2 * j + 1 := by omega
        rw [ha1, ha2, ha4]
        set N := 2 * j + 1
        have hfacN2 : ((N + 2).factorial : ℝ) = ((N : ℝ) + 2) * ((N : ℝ) + 1) * (N.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
        have hfacN1 : ((N + 1).factorial : ℝ) = ((N : ℝ) + 1) * (N.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfacj : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hfacN2, hfacN1, hfacj, pow_succ, pow_succ]
        have hN : (N : ℝ) = 2 * (j : ℝ) + 1 := by push_cast [N]; ring
        have h1' : (N.factorial : ℝ) ≠ 0 := by positivity
        have h2' : (j.factorial : ℝ) ≠ 0 := by positivity
        have h4' : (3 : ℝ) ^ N ≠ 0 := by positivity
        simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, mul_zero, sub_zero, zero_sub]
        field_simp; rw [hN]; ring
      · by_cases h3 : 2 * (j + 1) = m + 2
        · have hm : m = 2 * j := by omega
          subst hm
          unfold q triP
          rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          have hsub1 : 2 * j + 2 - 2 * (j + 1) = 0 := by omega
          have hsub4 : 2 * j - 2 * j = 0 := by omega
          rw [hsub1, hsub4]
          have ha1 : 0 + (j + 1) + (j + 1) = 2 * j + 2 := by omega
          have ha4 : 0 + j + j = 2 * j := by omega
          rw [ha1, ha4]
          set N := 2 * j
          have hfacN2 : ((N + 2).factorial : ℝ) = ((N : ℝ) + 2) * ((N : ℝ) + 1) * (N.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
          have hfacj : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [hfacN2, hfacj, pow_succ, pow_succ]
          have hN : (N : ℝ) = 2 * (j : ℝ) := by push_cast [N]; ring
          have h1' : (N.factorial : ℝ) ≠ 0 := by positivity
          have h2' : (j.factorial : ℝ) ≠ 0 := by positivity
          have h4' : (3 : ℝ) ^ N ≠ 0 := by positivity
          simp only [Nat.factorial_zero, Nat.cast_one, one_mul, mul_zero, sub_zero, zero_sub]
          field_simp; rw [hN]; ring
        · rw [q_eq_zero_of_gt (by omega), q_eq_zero_of_gt (by omega),
              q_eq_zero_of_gt (by omega), q_eq_zero_of_gt (by omega)]
          ring

lemma sum_zeilberger_range (m K : ℕ) :
    ∑ k ∈ range (K + 1), (3 * ((m : ℝ) + 2) * q (m + 2) k - (2 * (m : ℝ) + 3) * q (m + 1) k -
        ((m : ℝ) + 1) * q m k) =
      -(4 * ((m : ℝ) + 1) / 3) * q m K := by
  have h1 : ∀ k, 3 * ((m : ℝ) + 2) * q (m + 2) k - (2 * (m : ℝ) + 3) * q (m + 1) k -
        ((m : ℝ) + 1) * q m k =
      -(4 * ((m : ℝ) + 1) / 3) * (q m k - if k = 0 then 0 else q m (k - 1)) :=
    q_zeilberger m
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp

lemma T_eq_sum_range (m N : ℕ) (hN : m + 1 ≤ N) : T m = ∑ k ∈ range N, q m k := by
  unfold T
  apply Finset.sum_subset (Finset.range_mono hN)
  intro k _ hk
  rw [Finset.mem_range] at hk
  exact q_eq_zero_of_gt (by omega)

lemma T_rec (m : ℕ) :
    3 * ((m : ℝ) + 2) * T (m + 2) = (2 * (m : ℝ) + 3) * T (m + 1) + ((m : ℝ) + 1) * T m := by
  have h := sum_zeilberger_range m (m + 2)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h
  rw [← T_eq_sum_range (m + 2) (m + 3) (by omega),
      ← T_eq_sum_range (m + 1) (m + 3) (by omega),
      ← T_eq_sum_range m (m + 3) (by omega)] at h
  have hzero : q m (m + 2) = 0 := q_eq_zero_of_gt (by omega)
  rw [hzero, mul_zero] at h
  linarith

-- Section 2: T(m) upper and lower bounds
lemma sqrt_step_c1 (m : ℕ) :
    (2 * (m : ℝ) + 3) / Real.sqrt ((m : ℝ) + 2) + ((m : ℝ) + 1) / Real.sqrt ((m : ℝ) + 1) ≤
      3 * ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 3) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have s1 : 0 < Real.sqrt ((m : ℝ) + 1) := by positivity
  have s2 : 0 < Real.sqrt ((m : ℝ) + 2) := by positivity
  have s3 : 0 < Real.sqrt ((m : ℝ) + 3) := by positivity
  have h1 : ((m : ℝ) + 1) / Real.sqrt ((m : ℝ) + 1) = Real.sqrt ((m : ℝ) + 1) := by
    rw [div_eq_iff s1.ne', Real.mul_self_sqrt (by linarith)]
  rw [h1, ← sub_nonneg]
  have hmul : 0 < Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3) := by positivity
  rw [← mul_nonneg_iff_of_pos_right hmul]
  have hrew : (3 * ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 3) -
      ((2 * (m : ℝ) + 3) / Real.sqrt ((m : ℝ) + 2) + Real.sqrt ((m : ℝ) + 1))) *
      (Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3)) =
      3 * ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2) - (2 * (m : ℝ) + 3) * Real.sqrt ((m : ℝ) + 3) -
        Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3) := by
    field_simp; ring
  rw [hrew, sub_nonneg]
  have hposA : 0 ≤ 3 * ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2) -
      (2 * (m : ℝ) + 3) * Real.sqrt ((m : ℝ) + 3) := by
    rw [sub_nonneg]
    have : ((2 * (m : ℝ) + 3) * Real.sqrt ((m : ℝ) + 3)) ^ 2 ≤
        (3 * ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      nlinarith
    exact le_of_sq_le_sq this (by positivity)
  have hsq : (Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3)) ^ 2 ≤
      (3 * ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2) - (2 * (m : ℝ) + 3) * Real.sqrt ((m : ℝ) + 3)) ^ 2 := by
    have hL : (Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3)) ^ 2 =
        ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have hR : (3 * ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 2) - (2 * (m : ℝ) + 3) * Real.sqrt ((m : ℝ) + 3)) ^ 2 =
        9 * ((m : ℝ) + 2) ^ 3 + (2 * (m : ℝ) + 3) ^ 2 * ((m : ℝ) + 3) -
          6 * ((m : ℝ) + 2) * (2 * (m : ℝ) + 3) * (Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3)) := by
      have hsq2 : Real.sqrt ((m : ℝ) + 2) ^ 2 = (m : ℝ) + 2 := Real.sq_sqrt (by linarith)
      have hsq3 : Real.sqrt ((m : ℝ) + 3) ^ 2 = (m : ℝ) + 3 := Real.sq_sqrt (by linarith)
      calc _ = 9 * ((m : ℝ) + 2) ^ 2 * Real.sqrt ((m : ℝ) + 2) ^ 2 +
            (2 * (m : ℝ) + 3) ^ 2 * Real.sqrt ((m : ℝ) + 3) ^ 2 -
            6 * ((m : ℝ) + 2) * (2 * (m : ℝ) + 3) * (Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3)) := by ring
        _ = _ := by rw [hsq2, hsq3]; ring
    rw [hL, hR]
    suffices hmid : 6 * ((m : ℝ) + 2) * (2 * (m : ℝ) + 3) * (Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3)) ≤
        9 * ((m : ℝ) + 2) ^ 3 + (2 * (m : ℝ) + 3) ^ 2 * ((m : ℝ) + 3) - ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) by
      linarith
    have hsq2 : (6 * ((m : ℝ) + 2) * (2 * (m : ℝ) + 3) * (Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3))) ^ 2 ≤
        (9 * ((m : ℝ) + 2) ^ 3 + (2 * (m : ℝ) + 3) ^ 2 * ((m : ℝ) + 3) - ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) ^ 2 := by
      have hsq2' : (Real.sqrt ((m : ℝ) + 2) * Real.sqrt ((m : ℝ) + 3)) ^ 2 = ((m : ℝ) + 2) * ((m : ℝ) + 3) := by
        rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      rw [mul_pow, hsq2']
      have hdiff : (9 * ((m : ℝ) + 2) ^ 3 + (2 * (m : ℝ) + 3) ^ 2 * ((m : ℝ) + 3) - ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3)) ^ 2 -
          (6 * ((m : ℝ) + 2) * (2 * (m : ℝ) + 3)) ^ 2 * (((m : ℝ) + 2) * ((m : ℝ) + 3)) =
          60 * (m : ℝ) ^ 4 + 468 * (m : ℝ) ^ 3 + 1372 * (m : ℝ) ^ 2 + 1788 * (m : ℝ) + 873 := by ring
      have hpos : (0 : ℝ) ≤ 60 * (m : ℝ) ^ 4 + 468 * (m : ℝ) ^ 3 + 1372 * (m : ℝ) ^ 2 + 1788 * (m : ℝ) + 873 := by positivity
      linarith
    exact le_of_sq_le_sq hsq2 (by nlinarith)
  exact le_of_sq_le_sq hsq hposA

lemma sqrt_step_c0 (m : ℕ) (hm1 : 1 ≤ m) :
    3 * ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 2) ≤
      (2 * (m : ℝ) + 3) / Real.sqrt ((m : ℝ) + 1) + ((m : ℝ) + 1) / Real.sqrt (m : ℝ) := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have s0 : 0 < Real.sqrt (m : ℝ) := by positivity
  have s1 : 0 < Real.sqrt ((m : ℝ) + 1) := by positivity
  have s2 : 0 < Real.sqrt ((m : ℝ) + 2) := by positivity
  have hL : 3 * ((m : ℝ) + 2) / Real.sqrt ((m : ℝ) + 2) = 3 * Real.sqrt ((m : ℝ) + 2) := by
    rw [div_eq_iff s2.ne', mul_assoc, Real.mul_self_sqrt (by linarith)]
  rw [hL]
  have hmul : 0 < Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1) := by positivity
  rw [← mul_le_mul_iff_of_pos_right hmul]
  have hR : ((2 * (m : ℝ) + 3) / Real.sqrt ((m : ℝ) + 1) + ((m : ℝ) + 1) / Real.sqrt (m : ℝ)) *
      (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1)) =
      (2 * (m : ℝ) + 3) * Real.sqrt (m : ℝ) + ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) := by
    field_simp
  rw [hR]
  have hsq : (3 * Real.sqrt ((m : ℝ) + 2) * (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1))) ^ 2 ≤
      ((2 * (m : ℝ) + 3) * Real.sqrt (m : ℝ) + ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) ^ 2 := by
    have hL2 : (3 * Real.sqrt ((m : ℝ) + 2) * (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1))) ^ 2 =
        9 * (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      ring
    have hR2 : ((2 * (m : ℝ) + 3) * Real.sqrt (m : ℝ) + ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) ^ 2 =
        (2 * (m : ℝ) + 3) ^ 2 * (m : ℝ) + ((m : ℝ) + 1) ^ 3 +
          2 * (2 * (m : ℝ) + 3) * ((m : ℝ) + 1) * (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1)) := by
      have hsq0 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
      have hsq1 : Real.sqrt ((m : ℝ) + 1) ^ 2 = (m : ℝ) + 1 := Real.sq_sqrt (by linarith)
      calc _ = (2 * (m : ℝ) + 3) ^ 2 * Real.sqrt (m : ℝ) ^ 2 +
            ((m : ℝ) + 1) ^ 2 * Real.sqrt ((m : ℝ) + 1) ^ 2 +
            2 * (2 * (m : ℝ) + 3) * ((m : ℝ) + 1) * (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1)) := by ring
        _ = _ := by rw [hsq0, hsq1]; ring
    rw [hL2, hR2]
    suffices hmid : 4 * (m : ℝ) ^ 3 + 12 * (m : ℝ) ^ 2 + 6 * (m : ℝ) - 1 ≤
        2 * (2 * (m : ℝ) + 3) * ((m : ℝ) + 1) * (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1)) by
      linarith
    have hsq2 : (4 * (m : ℝ) ^ 3 + 12 * (m : ℝ) ^ 2 + 6 * (m : ℝ) - 1) ^ 2 ≤
        (2 * (2 * (m : ℝ) + 3) * ((m : ℝ) + 1) * (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1))) ^ 2 := by
      have hsq01 : (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1)) ^ 2 = (m : ℝ) * ((m : ℝ) + 1) := by
        rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      rw [mul_pow, hsq01]
      have hdiff : (2 * (2 * (m : ℝ) + 3) * ((m : ℝ) + 1)) ^ 2 * ((m : ℝ) * ((m : ℝ) + 1)) -
          (4 * (m : ℝ) ^ 3 + 12 * (m : ℝ) ^ 2 + 6 * (m : ℝ) - 1) ^ 2 =
          36 * (m : ℝ) ^ 4 + 132 * (m : ℝ) ^ 3 + 144 * (m : ℝ) ^ 2 + 48 * (m : ℝ) - 1 := by ring
      have hpos : (0 : ℝ) ≤ 36 * (m : ℝ) ^ 4 + 132 * (m : ℝ) ^ 3 + 144 * (m : ℝ) ^ 2 + 48 * (m : ℝ) - 1 := by
        nlinarith [sq_nonneg (m : ℝ), sq_nonneg ((m : ℝ) ^ 2)]
      linarith
    exact le_of_sq_le_sq hsq2 (by positivity)
  exact le_of_sq_le_sq hsq (by positivity)

lemma T_le_bound (m : ℕ) (hm : 1 ≤ m) : T m ≤ 1 / Real.sqrt ((m : ℝ) + 1) := by
  induction m using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [T_one]
      have : Real.sqrt ((1 : ℝ) + 1) ≤ 3 := by
        have h : (Real.sqrt ((1 : ℝ) + 1)) ^ 2 ≤ 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq h (by norm_num)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast; linarith
    | 2 =>
      rw [T_two]
      have : Real.sqrt ((2 : ℝ) + 1) ≤ 3 := by
        have h : (Real.sqrt ((2 : ℝ) + 1)) ^ 2 ≤ 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq h (by norm_num)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast; linarith
    | k + 3 =>
      have hrec := T_rec (k + 1)
      have h1 := ih (k + 2) (by omega) (by omega)
      have h0 := ih (k + 1) (by omega) (by omega)
      have hstep := sqrt_step_c1 (k + 1)
      have hpos : (0 : ℝ) < 3 * (((k + 1 : ℕ) : ℝ) + 2) := by positivity
      have hsum : 3 * (((k + 1 : ℕ) : ℝ) + 2) * T (k + 3) ≤
          3 * (((k + 1 : ℕ) : ℝ) + 2) * (1 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 3)) := by
        calc 3 * (((k + 1 : ℕ) : ℝ) + 2) * T (k + 3)
            = (2 * ((k + 1 : ℕ) : ℝ) + 3) * T (k + 2) + (((k + 1 : ℕ) : ℝ) + 1) * T (k + 1) := hrec
          _ ≤ (2 * ((k + 1 : ℕ) : ℝ) + 3) * (1 / Real.sqrt (((k + 2 : ℕ) : ℝ) + 1)) +
              (((k + 1 : ℕ) : ℝ) + 1) * (1 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) := by gcongr
          _ = (2 * ((k + 1 : ℕ) : ℝ) + 3) / Real.sqrt (((k + 1 : ℕ) : ℝ) + 2) +
              (((k + 1 : ℕ) : ℝ) + 1) / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; ring
          _ ≤ 3 * (((k + 1 : ℕ) : ℝ) + 2) / Real.sqrt (((k + 1 : ℕ) : ℝ) + 3) := hstep
          _ = 3 * (((k + 1 : ℕ) : ℝ) + 2) * (1 / Real.sqrt (((k + 1 : ℕ) : ℝ) + 3)) := by ring
      have hcast : (((k + 3 : ℕ) : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
      rw [hcast]
      exact le_of_mul_le_mul_left hsum hpos

lemma T_ge_bound (m : ℕ) (hm : 1 ≤ m) : (1 / 3 : ℝ) / Real.sqrt (m : ℝ) ≤ T m := by
  induction m using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => rw [T_one]; simp
    | 2 =>
      rw [T_two]
      have : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := by
        have h : (1 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq h (by positivity)
      rw [div_le_iff₀ (by positivity)]
      push_cast; linarith
    | k + 3 =>
      have hrec := T_rec (k + 1)
      have h1 := ih (k + 2) (by omega) (by omega)
      have h0 := ih (k + 1) (by omega) (by omega)
      have hstep := sqrt_step_c0 (k + 1) (by omega)
      have hpos : (0 : ℝ) < 3 * (((k + 1 : ℕ) : ℝ) + 2) := by positivity
      have hsum : 3 * (((k + 1 : ℕ) : ℝ) + 2) * ((1 / 3 : ℝ) / Real.sqrt (((k + 1 : ℕ) : ℝ) + 2)) ≤
          3 * (((k + 1 : ℕ) : ℝ) + 2) * T (k + 3) := by
        calc 3 * (((k + 1 : ℕ) : ℝ) + 2) * ((1 / 3 : ℝ) / Real.sqrt (((k + 1 : ℕ) : ℝ) + 2))
            = (1 / 3 : ℝ) * (3 * (((k + 1 : ℕ) : ℝ) + 2) / Real.sqrt (((k + 1 : ℕ) : ℝ) + 2)) := by ring
          _ ≤ (1 / 3 : ℝ) * ((2 * ((k + 1 : ℕ) : ℝ) + 3) / Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) +
                (((k + 1 : ℕ) : ℝ) + 1) / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by gcongr
          _ = (2 * ((k + 1 : ℕ) : ℝ) + 3) * ((1 / 3 : ℝ) / Real.sqrt ((k + 2 : ℕ) : ℝ)) +
              (((k + 1 : ℕ) : ℝ) + 1) * ((1 / 3 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by push_cast; ring
          _ ≤ (2 * ((k + 1 : ℕ) : ℝ) + 3) * T (k + 2) + (((k + 1 : ℕ) : ℝ) + 1) * T (k + 1) := by gcongr
          _ = 3 * (((k + 1 : ℕ) : ℝ) + 2) * T (k + 3) := hrec.symm
      have hcast : ((k + 3 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      exact le_of_mul_le_mul_left hsum hpos

lemma T_pos (m : ℕ) (hm : 1 ≤ m) : 0 < T m := by
  have h := T_ge_bound m hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have : (0 : ℝ) < (1 / 3 : ℝ) / Real.sqrt (m : ℝ) := by positivity
  linarith

-- Section 3: Stirling + Telescoping for q0(k)
lemma tendsto_mul_q0 :
    Tendsto (fun k : ℕ => (k : ℝ) * q0 k) atTop (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
  have hS := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hS3 : Tendsto (fun k : ℕ => Stirling.stirlingSeq (3 * k)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hS.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => Nat.mul_le_mul_left 3 h)
      (fun b => ⟨b, by omega⟩))
  have hlim : Tendsto (fun k : ℕ => (Real.sqrt 3 / 2) * (Stirling.stirlingSeq (3 * k) / (Stirling.stirlingSeq k) ^ 3))
      atTop (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
    have h1 : Tendsto (fun k : ℕ => (Real.sqrt 3 / 2) * (Stirling.stirlingSeq (3 * k) / (Stirling.stirlingSeq k) ^ 3))
        atTop (𝓝 ((Real.sqrt 3 / 2) * (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 3))) :=
      (hS3.div (hS.pow 3) (by positivity)).const_mul _
    convert h1 using 2
    have hpi : 0 < Real.sqrt Real.pi := by positivity
    field_simp
    exact Real.sq_sqrt Real.pi_pos.le
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Stirling.stirlingSeq, q0, triP]
  have h3k : ((3 * k : ℕ) : ℝ) = 3 * (k : ℝ) := by push_cast; ring
  have hkk : k + k + k = 3 * k := by omega
  rw [hkk, h3k]
  have hpow3 : (3 * (k : ℝ) / Real.exp 1) ^ (3 * k) = (3 : ℝ) ^ (3 * k) * ((k : ℝ) / Real.exp 1) ^ (3 * k) := by
    rw [mul_div_assoc, mul_pow]
  have hpow3' : ((k : ℝ) / Real.exp 1) ^ (3 * k) = (((k : ℝ) / Real.exp 1) ^ k) ^ 3 := by
    rw [← pow_mul, mul_comm]
  have hsq1 : Real.sqrt (2 * (3 * (k : ℝ))) = Real.sqrt 3 * Real.sqrt (2 * (k : ℝ)) := by
    rw [show 2 * (3 * (k : ℝ)) = 3 * (2 * (k : ℝ)) by ring, Real.sqrt_mul (by norm_num)]
  rw [hpow3, hpow3', hsq1]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : Real.sqrt (2 * (k : ℝ)) ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have h4 : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
  have h5 : (3 : ℝ) ^ (3 * k) ≠ 0 := by positivity
  field_simp
  exact Real.sq_sqrt (by positivity)

noncomputable def gSeq (k : ℕ) : ℝ :=
  (k : ℝ) * q0 k * (1 + 2 / (9 * (k : ℝ)) + 2 / (81 * (k : ℝ) ^ 2))

lemma q0_succ_ratio (k : ℕ) :
    q0 (k + 1) = q0 k * ((3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (9 * ((k : ℝ) + 1) ^ 2)) := by
  unfold q0 triP
  have ha1 : (k + 1) + (k + 1) + (k + 1) = 3 * k + 3 := by omega
  have ha0 : k + k + k = 3 * k := by omega
  rw [ha1, ha0]
  have hf3 : ((3 * k + 3).factorial : ℝ) =
      (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * ((3 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hfk : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf3, hfk, pow_succ, pow_succ, pow_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (3 : ℝ) ^ (3 * k) ≠ 0 := by positivity
  field_simp; ring

lemma q_3k1 (k : ℕ) :
    q (3 * k + 1) k = ((3 * (k : ℝ) + 1) / (3 * ((k : ℝ) + 1))) * q0 k := by
  unfold q q0 triP
  rw [if_pos (by omega)]
  have hs : 3 * k + 1 - 2 * k = k + 1 := by omega
  have ha1 : (k + 1) + k + k = 3 * k + 1 := by omega
  have ha0 : k + k + k = 3 * k := by omega
  rw [hs, ha1, ha0]
  have hf3 : ((3 * k + 1).factorial : ℝ) = (3 * (k : ℝ) + 1) * ((3 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfk : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf3, hfk, pow_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (3 : ℝ) ^ (3 * k) ≠ 0 := by positivity
  field_simp

lemma q_3k2 (k : ℕ) :
    q (3 * k + 2) k = ((3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (9 * ((k : ℝ) + 2) * ((k : ℝ) + 1))) * q0 k := by
  unfold q q0 triP
  rw [if_pos (by omega)]
  have hs : 3 * k + 2 - 2 * k = k + 2 := by omega
  have ha1 : (k + 2) + k + k = 3 * k + 2 := by omega
  have ha0 : k + k + k = 3 * k := by omega
  rw [hs, ha1, ha0]
  have hf3 : ((3 * k + 2).factorial : ℝ) =
      (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * ((3 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hfk : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hf3, hfk, pow_succ, pow_succ]
  have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (3 : ℝ) ^ (3 * k) ≠ 0 := by positivity
  field_simp; ring

lemma gSeq_step (k : ℕ) (hk : 1 ≤ k) :
    gSeq (k + 1) = gSeq k *
      (1 - (14 * (k : ℝ) + 18) / (9 * ((k : ℝ) + 1) ^ 3 * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold gSeq
  rw [q0_succ_ratio k]
  have hpoly : (0 : ℝ) < 81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2 := by positivity
  push_cast; field_simp; ring

lemma tendsto_gSeq : Tendsto gSeq atTop (𝓝 (Real.sqrt 3 / (2 * Real.pi))) := by
  unfold gSeq
  have h1 := tendsto_mul_q0
  have h2 : Tendsto (fun k : ℕ => (1 : ℝ) + 2 / (9 * (k : ℝ)) + 2 / (81 * (k : ℝ) ^ 2)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ha : Tendsto (fun k : ℕ => 2 / (9 * (k : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv.const_mul (2 / 9 : ℝ)
    have hb : Tendsto (fun k : ℕ => 2 / (81 * (k : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, inv_pow] using
        (hinv.pow 2).const_mul (2 / 81 : ℝ)
    simpa using (tendsto_const_nhds.add ha).add hb
  simpa using h1.mul h2

lemma gSeq_one : gSeq 1 = 202 / 729 := by
  unfold gSeq q0 triP; norm_num

lemma gSeq_sub_succ_bounds (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ gSeq k - gSeq (k + 1) ∧
    gSeq k - gSeq (k + 1) ≤ gSeq k * ((14 * (k : ℝ) + 18) / (9 * ((k : ℝ) + 1) ^ 3 * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hgpos : 0 < gSeq k := by
    unfold gSeq q0; have := triP_pos k k k; positivity
  rw [gSeq_step k hk]
  constructor
  · have : 0 ≤ (14 * (k : ℝ) + 18) / (9 * ((k : ℝ) + 1) ^ 3 * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) := by positivity
    nlinarith
  · linarith

lemma gSeq_antitone {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : gSeq b ≤ gSeq a := by
  induction b with
  | zero => omega
  | succ n ih =>
    by_cases h : a ≤ n
    · linarith [(gSeq_sub_succ_bounds n (by omega)).1, ih h]
    · have : a = n + 1 := by omega
      subst this; exact le_rfl

lemma gSeq_le_one (k : ℕ) (hk : 1 ≤ k) : gSeq k ≤ 1 := by
  have h := gSeq_antitone (by omega : 1 ≤ 1) hk
  rw [gSeq_one] at h; linarith

lemma q0_le_inv (k : ℕ) (hk : 1 ≤ k) : q0 k ≤ 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h := gSeq_le_one k hk
  unfold gSeq at h
  have h1 : (1 : ℝ) ≤ 1 + 2 / (9 * (k : ℝ)) + 2 / (81 * (k : ℝ) ^ 2) := by
    have : 0 ≤ 2 / (9 * (k : ℝ)) + 2 / (81 * (k : ℝ) ^ 2) := by positivity
    linarith
  have h2 : (k : ℝ) * q0 k ≤ 1 := by
    have hq : 0 ≤ (k : ℝ) * q0 k := by unfold q0; have := triP_pos k k k; positivity
    nlinarith
  rwa [le_div_iff₀ hkpos, mul_comm]

lemma gSeq_sub_limit (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ gSeq k - Real.sqrt 3 / (2 * Real.pi) ∧
    gSeq k - Real.sqrt 3 / (2 * Real.pi) ≤ 1 / (k : ℝ) ^ 3 := by
  have hstep_le : ∀ j : ℕ, 1 ≤ j →
      gSeq j - gSeq (j + 1) ≤
        1 / ((j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2)) -
        1 / (((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
    intro j hj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
    have h1 := (gSeq_sub_succ_bounds j hj).2
    have hg := gSeq_le_one j hj
    have hdiff : 1 / ((j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2)) -
        1 / (((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) =
        3 / ((j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
      field_simp; ring
    rw [hdiff]
    have hfrac_nonneg : 0 ≤ (14 * (j : ℝ) + 18) / (9 * ((j : ℝ) + 1) ^ 3 * (81 * (j : ℝ) ^ 2 + 18 * (j : ℝ) + 2)) := by positivity
    have h2 : gSeq j * ((14 * (j : ℝ) + 18) / (9 * ((j : ℝ) + 1) ^ 3 * (81 * (j : ℝ) ^ 2 + 18 * (j : ℝ) + 2))) ≤
        (14 * (j : ℝ) + 18) / (9 * ((j : ℝ) + 1) ^ 3 * (81 * (j : ℝ) ^ 2 + 18 * (j : ℝ) + 2)) := by nlinarith
    refine h1.trans (h2.trans ?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : 3 * (9 * ((j : ℝ) + 1) ^ 3 * (81 * (j : ℝ) ^ 2 + 18 * (j : ℝ) + 2)) -
        (14 * (j : ℝ) + 18) * ((j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) =
        54 + 540 * (j : ℝ) + 3525 * (j : ℝ) ^ 2 + 7811 * (j : ℝ) ^ 3 + 6945 * (j : ℝ) ^ 4 + 2173 * (j : ℝ) ^ 5 := by ring
    have hpos : (0 : ℝ) ≤ 54 + 540 * (j : ℝ) + 3525 * (j : ℝ) ^ 2 + 7811 * (j : ℝ) ^ 3 + 6945 * (j : ℝ) ^ 4 + 2173 * (j : ℝ) ^ 5 := by positivity
    linarith
  have hfin : ∀ N : ℕ, k ≤ N →
      0 ≤ gSeq k - gSeq N ∧
      gSeq k - gSeq N ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) -
        1 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N hN
    induction N with
    | zero => omega
    | succ n ih =>
      by_cases h : k ≤ n
      · obtain ⟨ha, hb⟩ := ih h
        have hs1 := (gSeq_sub_succ_bounds n (by omega)).1
        have hs2 := hstep_le n (by omega)
        constructor
        · linarith
        · have heq : (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 2)) =
              ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) := by push_cast; ring
          rw [heq]; linarith
      · have : k = n + 1 := by omega
        subst this
        exact ⟨by linarith, by linarith⟩
  have hlim : Tendsto (fun N : ℕ => gSeq k - gSeq N) atTop (𝓝 (gSeq k - Real.sqrt 3 / (2 * Real.pi))) :=
    tendsto_const_nhds.sub tendsto_gSeq
  have hle_k : 1 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 1 / (k : ℝ) ^ 3 := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (k : ℝ)]
  constructor
  · exact ge_of_tendsto hlim (by filter_upwards [eventually_ge_atTop k] with N hN; exact (hfin N hN).1)
  · refine (le_of_tendsto hlim ?_).trans hle_k
    filter_upwards [eventually_ge_atTop k] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 1 ≤ N)
    have hpos : (0 : ℝ) ≤ 1 / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by positivity
    linarith [(hfin N hN).2]

-- Section 4: Recurrence for D(m), Ansatz A(m), Wronskian Contraction, and D(3k)/T(3k) -> 0
lemma D_add_T (m : ℕ) :
    D m + T m = ∑ j ∈ range (m + 1),
      if 3 * j < m then 2 * q m j else if m < 3 * j then 0 else q m j := by
  unfold D T
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma D_eq_mod0 (k : ℕ) :
    D (3 * k) = 2 * (∑ j ∈ range (k + 1), q (3 * k) j) - T (3 * k) - q0 k := by
  have h := D_add_T (3 * k)
  have hsum : (∑ j ∈ range (3 * k + 1),
      if 3 * j < 3 * k then 2 * q (3 * k) j else if 3 * k < 3 * j then 0 else q (3 * k) j) =
      2 * (∑ j ∈ range (k + 1), q (3 * k) j) - q0 k := by
    have h1 : (∑ j ∈ range (3 * k + 1),
        if 3 * j < 3 * k then 2 * q (3 * k) j else if 3 * k < 3 * j then 0 else q (3 * k) j) =
        ∑ j ∈ range (k + 1),
          if 3 * j < 3 * k then 2 * q (3 * k) j else if 3 * k < 3 * j then 0 else q (3 * k) j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), if_pos (by omega)]
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlt : ∀ j ∈ range k, (if 3 * j < 3 * k then 2 * q (3 * k) j
        else if 3 * k < 3 * j then 0 else q (3 * k) j) = 2 * q (3 * k) j := by
      intro j hj; rw [Finset.mem_range] at hj; rw [if_pos (by omega)]
    rw [Finset.sum_congr rfl hlt, ← Finset.mul_sum, if_neg (by omega), if_neg (by omega), q_three_mul]
    ring
  linarith

lemma D_eq_mod1 (k : ℕ) :
    D (3 * k + 1) = 2 * (∑ j ∈ range (k + 1), q (3 * k + 1) j) - T (3 * k + 1) := by
  have h := D_add_T (3 * k + 1)
  have hsum : (∑ j ∈ range (3 * k + 1 + 1),
      if 3 * j < 3 * k + 1 then 2 * q (3 * k + 1) j else if 3 * k + 1 < 3 * j then 0 else q (3 * k + 1) j) =
      2 * (∑ j ∈ range (k + 1), q (3 * k + 1) j) := by
    have h1 : (∑ j ∈ range (3 * k + 1 + 1),
        if 3 * j < 3 * k + 1 then 2 * q (3 * k + 1) j else if 3 * k + 1 < 3 * j then 0 else q (3 * k + 1) j) =
        ∑ j ∈ range (k + 1),
          if 3 * j < 3 * k + 1 then 2 * q (3 * k + 1) j else if 3 * k + 1 < 3 * j then 0 else q (3 * k + 1) j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), if_pos (by omega)]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_pos (by omega)]
  linarith

lemma D_eq_mod2 (k : ℕ) :
    D (3 * k + 2) = 2 * (∑ j ∈ range (k + 1), q (3 * k + 2) j) - T (3 * k + 2) := by
  have h := D_add_T (3 * k + 2)
  have hsum : (∑ j ∈ range (3 * k + 2 + 1),
      if 3 * j < 3 * k + 2 then 2 * q (3 * k + 2) j else if 3 * k + 2 < 3 * j then 0 else q (3 * k + 2) j) =
      2 * (∑ j ∈ range (k + 1), q (3 * k + 2) j) := by
    have h1 : (∑ j ∈ range (3 * k + 2 + 1),
        if 3 * j < 3 * k + 2 then 2 * q (3 * k + 2) j else if 3 * k + 2 < 3 * j then 0 else q (3 * k + 2) j) =
        ∑ j ∈ range (k + 1),
          if 3 * j < 3 * k + 2 then 2 * q (3 * k + 2) j else if 3 * k + 2 < 3 * j then 0 else q (3 * k + 2) j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega), if_pos (by omega)]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_pos (by omega)]
  linarith

noncomputable def Lop (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  3 * ((m : ℝ) + 2) * f (m + 2) - (2 * (m : ℝ) + 3) * f (m + 1) - ((m : ℝ) + 1) * f m

lemma Lop_D_mod0 (k : ℕ) :
    Lop D (3 * k) = -((15 * (k : ℝ) + 5) / 3) * q0 k := by
  unfold Lop
  rw [D_eq_mod2 k, D_eq_mod1 k, D_eq_mod0 k]
  have hT := T_rec (3 * k)
  have hZ := sum_zeilberger_range (3 * k) k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hZ
  rw [q_three_mul] at hZ
  push_cast at hT hZ ⊢
  linarith

lemma Lop_D_mod1 (k : ℕ) :
    Lop D (3 * k + 1) = ((3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (9 * ((k : ℝ) + 1))) * q0 k := by
  unfold Lop
  have h3 : 3 * k + 1 + 2 = 3 * (k + 1) := by omega
  have h2 : 3 * k + 1 + 1 = 3 * k + 2 := by omega
  rw [h3, h2, D_eq_mod0 (k + 1), D_eq_mod2 k, D_eq_mod1 k]
  rw [Finset.sum_range_succ, q_three_mul (k + 1)]
  have hT := T_rec (3 * k + 1)
  have hZ := sum_zeilberger_range (3 * k + 1) k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hZ
  rw [h3, h2] at hT hZ
  have hq01 := q0_succ_ratio k
  have hq1 := q_3k1 k
  have hcomb : 3 * (((3 * k + 1 : ℕ) : ℝ) + 2) *
      (2 * ((∑ j ∈ range (k + 1), q (3 * (k + 1)) j) + q0 (k + 1)) - T (3 * (k + 1)) - q0 (k + 1)) -
      (2 * ((3 * k + 1 : ℕ) : ℝ) + 3) * (2 * (∑ j ∈ range (k + 1), q (3 * k + 2) j) - T (3 * k + 2)) -
      (((3 * k + 1 : ℕ) : ℝ) + 1) * (2 * (∑ j ∈ range (k + 1), q (3 * k + 1) j) - T (3 * k + 1)) =
      2 * (-(4 * (((3 * k + 1 : ℕ) : ℝ) + 1) / 3) * q (3 * k + 1) k) +
      3 * (((3 * k + 1 : ℕ) : ℝ) + 2) * q0 (k + 1) := by linarith
  rw [hcomb, hq01, hq1]
  push_cast
  field_simp; ring

lemma Lop_D_mod2 (k : ℕ) :
    Lop D (3 * k + 2) =
      ((4 * (k : ℝ) + 5) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (9 * ((k : ℝ) + 1) ^ 2)) * q0 k := by
  unfold Lop
  have h4 : 3 * k + 2 + 2 = 3 * (k + 1) + 1 := by omega
  have h3 : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
  rw [h4, h3, D_eq_mod1 (k + 1), D_eq_mod0 (k + 1), D_eq_mod2 k]
  rw [Finset.sum_range_succ (fun j => q (3 * (k + 1) + 1) j) (k + 1),
      Finset.sum_range_succ (fun j => q (3 * (k + 1)) j) (k + 1), q_three_mul (k + 1)]
  have hT := T_rec (3 * k + 2)
  have hZ := sum_zeilberger_range (3 * k + 2) k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hZ
  rw [h4, h3] at hT hZ
  have hq01 := q0_succ_ratio k
  have hq2 := q_3k2 k
  have hq4 := q_3k1 (k + 1)
  have hcomb : 3 * (((3 * k + 2 : ℕ) : ℝ) + 2) *
      (2 * ((∑ j ∈ range (k + 1), q (3 * (k + 1) + 1) j) + q (3 * (k + 1) + 1) (k + 1)) - T (3 * (k + 1) + 1)) -
      (2 * ((3 * k + 2 : ℕ) : ℝ) + 3) *
      (2 * ((∑ j ∈ range (k + 1), q (3 * (k + 1)) j) + q0 (k + 1)) - T (3 * (k + 1)) - q0 (k + 1)) -
      (((3 * k + 2 : ℕ) : ℝ) + 1) * (2 * (∑ j ∈ range (k + 1), q (3 * k + 2) j) - T (3 * k + 2)) =
      2 * (-(4 * (((3 * k + 2 : ℕ) : ℝ) + 1) / 3) * q (3 * k + 2) k) +
      6 * (((3 * k + 2 : ℕ) : ℝ) + 2) * q (3 * (k + 1) + 1) (k + 1) -
      (2 * ((3 * k + 2 : ℕ) : ℝ) + 3) * q0 (k + 1) := by linarith
  rw [hcomb, hq4, hq01, hq2]
  push_cast
  field_simp; ring

noncomputable def A (m : ℕ) : ℝ :=
  let k := m / 3
  match m % 3 with
  | 0 => (1 / 9 + 4 / (243 * (k : ℝ)) + 32 / (2187 * (k : ℝ) ^ 2)) * q0 k
  | 1 => (4 / 9 - 14 / (243 * (k : ℝ)) + 26 / (2187 * (k : ℝ) ^ 2)) * q0 k
  | _ => (-2 / 9 + 22 / (243 * (k : ℝ)) - 142 / (2187 * (k : ℝ) ^ 2)) * q0 k

lemma A_mod0 (k : ℕ) : A (3 * k) = (1 / 9 + 4 / (243 * (k : ℝ)) + 32 / (2187 * (k : ℝ) ^ 2)) * q0 k := by
  unfold A; simp [Nat.mul_div_right _ (by omega : 0 < 3)]

lemma A_mod1 (k : ℕ) : A (3 * k + 1) = (4 / 9 - 14 / (243 * (k : ℝ)) + 26 / (2187 * (k : ℝ) ^ 2)) * q0 k := by
  unfold A
  have hd : (3 * k + 1) / 3 = k := by omega
  have hm : (3 * k + 1) % 3 = 1 := by omega
  simp [hd, hm]

lemma A_mod2 (k : ℕ) : A (3 * k + 2) = (-2 / 9 + 22 / (243 * (k : ℝ)) - 142 / (2187 * (k : ℝ) ^ 2)) * q0 k := by
  unfold A
  have hd : (3 * k + 2) / 3 = k := by omega
  have hm : (3 * k + 2) % 3 = 2 := by omega
  simp [hd, hm]

noncomputable def U (m : ℕ) : ℝ := D m - A m

lemma Lop_U_bound (m : ℕ) (hm : 3 ≤ m) : |Lop U m| ≤ 125 / (m : ℝ) ^ 3 := by
  have hk1 : 1 ≤ m / 3 := by omega
  set k := m / 3
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hqpos : 0 < q0 k := triP_pos k k k
  have hqle : q0 k ≤ 1 / (k : ℝ) := q0_le_inv k hk1
  have hmk : (m : ℝ) ≤ 5 * (k : ℝ) := by
    have : m ≤ 5 * k := by omega
    exact_mod_cast this
  have hkm : 1 / (k : ℝ) ^ 3 ≤ 125 / (m : ℝ) ^ 3 := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (m : ℝ) ^ 3 ≤ (5 * (k : ℝ)) ^ 3 := pow_le_pow_left₀ hmpos.le hmk 3
    linarith
  suffices hsub : |Lop U m| ≤ (1 / (k : ℝ) ^ 2) * q0 k by
    refine hsub.trans ?_
    calc (1 / (k : ℝ) ^ 2) * q0 k ≤ (1 / (k : ℝ) ^ 2) * (1 / (k : ℝ)) := by gcongr
      _ = 1 / (k : ℝ) ^ 3 := by ring
      _ ≤ 125 / (m : ℝ) ^ 3 := hkm
  have hLU : Lop U m = Lop D m - Lop A m := by unfold Lop U; ring
  rw [hLU]
  have hmod : m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := by omega
  rcases hmod with h0 | h1 | h2
  · rw [h0, Lop_D_mod0]
    have hLA : Lop A (3 * k) =
        3 * ((3 * (k : ℝ)) + 2) * A (3 * k + 2) - (2 * (3 * (k : ℝ)) + 3) * A (3 * k + 1) -
          ((3 * (k : ℝ)) + 1) * A (3 * k) := by unfold Lop; push_cast; ring
    rw [hLA, A_mod2, A_mod1, A_mod0]
    have heq : -((15 * (k : ℝ) + 5) / 3) * q0 k -
        (3 * (3 * (k : ℝ) + 2) * ((-2 / 9 + 22 / (243 * (k : ℝ)) - 142 / (2187 * (k : ℝ) ^ 2)) * q0 k) -
         (2 * (3 * (k : ℝ)) + 3) * ((4 / 9 - 14 / (243 * (k : ℝ)) + 26 / (2187 * (k : ℝ) ^ 2)) * q0 k) -
         (3 * (k : ℝ) + 1) * ((1 / 9 + 4 / (243 * (k : ℝ)) + 32 / (2187 * (k : ℝ) ^ 2)) * q0 k)) =
        (962 / (2187 * (k : ℝ) ^ 2)) * q0 k := by field_simp; ring
    rw [heq, abs_of_pos (by positivity)]
    have : 962 / (2187 * (k : ℝ) ^ 2) ≤ 1 / (k : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    gcongr
  · rw [h1, Lop_D_mod1]
    have hLA : Lop A (3 * k + 1) =
        3 * ((3 * (k : ℝ) + 1) + 2) * A (3 * (k + 1)) - (2 * (3 * (k : ℝ) + 1) + 3) * A (3 * k + 2) -
          ((3 * (k : ℝ) + 1) + 1) * A (3 * k + 1) := by
      unfold Lop
      have ha : 3 * k + 1 + 2 = 3 * (k + 1) := by omega
      have hb : 3 * k + 1 + 1 = 3 * k + 2 := by omega
      rw [ha, hb]; push_cast; ring
    rw [hLA, A_mod0 (k + 1), A_mod2 k, A_mod1 k, q0_succ_ratio k]
    have heq : ((3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (9 * ((k : ℝ) + 1))) * q0 k -
        (3 * (3 * (k : ℝ) + 1 + 2) * ((1 / 9 + 4 / (243 * ((k + 1 : ℕ) : ℝ)) + 32 / (2187 * ((k + 1 : ℕ) : ℝ) ^ 2)) *
          (q0 k * ((3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (9 * ((k : ℝ) + 1) ^ 2)))) -
         (2 * (3 * (k : ℝ) + 1) + 3) * ((-2 / 9 + 22 / (243 * (k : ℝ)) - 142 / (2187 * (k : ℝ) ^ 2)) * q0 k) -
         (3 * (k : ℝ) + 1 + 1) * ((4 / 9 - 14 / (243 * (k : ℝ)) + 26 / (2187 * (k : ℝ) ^ 2)) * q0 k)) =
        -((658 + 2668 * (k : ℝ) + 3904 * (k : ℝ) ^ 2 + 2372 * (k : ℝ) ^ 3 + 478 * (k : ℝ) ^ 4) /
          (2187 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 4)) * q0 k := by
      push_cast; field_simp; ring
    rw [heq, neg_mul, abs_neg, abs_of_pos (by positivity)]
    have : (658 + 2668 * (k : ℝ) + 3904 * (k : ℝ) ^ 2 + 2372 * (k : ℝ) ^ 3 + 478 * (k : ℝ) ^ 4) /
        (2187 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 4) ≤ 1 / (k : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : 2187 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 4 -
          (658 + 2668 * (k : ℝ) + 3904 * (k : ℝ) ^ 2 + 2372 * (k : ℝ) ^ 3 + 478 * (k : ℝ) ^ 4) * (k : ℝ) ^ 2 =
          (k : ℝ) ^ 2 * (1529 + 6080 * (k : ℝ) + 9218 * (k : ℝ) ^ 2 + 6376 * (k : ℝ) ^ 3 + 1709 * (k : ℝ) ^ 4) := by ring
      have : (0 : ℝ) ≤ (k : ℝ) ^ 2 * (1529 + 6080 * (k : ℝ) + 9218 * (k : ℝ) ^ 2 + 6376 * (k : ℝ) ^ 3 + 1709 * (k : ℝ) ^ 4) := by positivity
      linarith
    gcongr
  · rw [h2, Lop_D_mod2]
    have hLA : Lop A (3 * k + 2) =
        3 * ((3 * (k : ℝ) + 2) + 2) * A (3 * (k + 1) + 1) - (2 * (3 * (k : ℝ) + 2) + 3) * A (3 * (k + 1)) -
          ((3 * (k : ℝ) + 2) + 1) * A (3 * k + 2) := by
      unfold Lop
      have ha : 3 * k + 2 + 2 = 3 * (k + 1) + 1 := by omega
      have hb : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
      rw [ha, hb]; push_cast; ring
    rw [hLA, A_mod1 (k + 1), A_mod0 (k + 1), A_mod2 k, q0_succ_ratio k]
    have heq : ((4 * (k : ℝ) + 5) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (9 * ((k : ℝ) + 1) ^ 2)) * q0 k -
        (3 * (3 * (k : ℝ) + 2 + 2) * ((4 / 9 - 14 / (243 * ((k + 1 : ℕ) : ℝ)) + 26 / (2187 * ((k + 1 : ℕ) : ℝ) ^ 2)) *
          (q0 k * ((3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (9 * ((k : ℝ) + 1) ^ 2)))) -
         (2 * (3 * (k : ℝ) + 2) + 3) * ((1 / 9 + 4 / (243 * ((k + 1 : ℕ) : ℝ)) + 32 / (2187 * ((k + 1 : ℕ) : ℝ) ^ 2)) *
          (q0 k * ((3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) / (9 * ((k : ℝ) + 1) ^ 2)))) -
         (3 * (k : ℝ) + 2 + 1) * ((-2 / 9 + 22 / (243 * (k : ℝ)) - 142 / (2187 * (k : ℝ) ^ 2)) * q0 k)) =
        -((3834 + 13824 * (k : ℝ) + 19436 * (k : ℝ) ^ 2 + 13710 * (k : ℝ) ^ 3 + 4356 * (k : ℝ) ^ 4) /
          (19683 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 4)) * q0 k := by
      push_cast; field_simp; ring
    rw [heq, neg_mul, abs_neg, abs_of_pos (by positivity)]
    have : (3834 + 13824 * (k : ℝ) + 19436 * (k : ℝ) ^ 2 + 13710 * (k : ℝ) ^ 3 + 4356 * (k : ℝ) ^ 4) /
        (19683 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 4) ≤ 1 / (k : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : 19683 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 4 -
          (3834 + 13824 * (k : ℝ) + 19436 * (k : ℝ) ^ 2 + 13710 * (k : ℝ) ^ 3 + 4356 * (k : ℝ) ^ 4) * (k : ℝ) ^ 2 =
          (k : ℝ) ^ 2 * (15849 + 64908 * (k : ℝ) + 98662 * (k : ℝ) ^ 2 + 65022 * (k : ℝ) ^ 3 + 15327 * (k : ℝ) ^ 4) := by ring
      have : (0 : ℝ) ≤ (k : ℝ) ^ 2 * (15849 + 64908 * (k : ℝ) + 98662 * (k : ℝ) ^ 2 + 65022 * (k : ℝ) ^ 3 + 15327 * (k : ℝ) ^ 4) := by positivity
      linarith
    gcongr

-- Wronskian contraction
noncomputable def W (m : ℕ) : ℝ := U (m + 1) * T m - U m * T (m + 1)

lemma W_rec (m : ℕ) :
    3 * ((m : ℝ) + 2) * W (m + 1) + ((m : ℝ) + 1) * W m = Lop U m * T (m + 1) := by
  unfold W Lop
  have hT := T_rec m
  have h1 : m + 1 + 1 = m + 2 := rfl
  rw [h1]
  linear_combination -U (m + 1) * hT

lemma W_bound : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 10 ≤ m → |W m| ≤ C / ((m : ℝ) ^ 4 * Real.sqrt (m : ℝ)) := by
  refine ⟨max (10 ^ 5 * |W 10|) 400, by positivity, ?_⟩
  set C := max (10 ^ 5 * |W 10|) 400
  have hC1 : 10 ^ 5 * |W 10| ≤ C := le_max_left _ _
  have hC2 : (400 : ℝ) ≤ C := le_max_right _ _
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : 10 ≤ n
    · have ih' := ih hn
      have hrec := W_rec n
      have hLU := Lop_U_bound n (by omega)
      have hT := T_le_bound (n + 1) (by omega)
      have hTpos := T_pos (n + 1) (by omega)
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
      have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
      have h3pos : (0 : ℝ) < 3 * ((n : ℝ) + 2) := by positivity
      have hWstep : |W (n + 1)| ≤ (1 / 3 : ℝ) * |W n| + 50 / ((n : ℝ) ^ 4 * Real.sqrt (n : ℝ)) := by
        have h1 : 3 * ((n : ℝ) + 2) * W (n + 1) = Lop U n * T (n + 1) - ((n : ℝ) + 1) * W n := by linarith
        have h2 : 3 * ((n : ℝ) + 2) * |W (n + 1)| ≤ |Lop U n| * T (n + 1) + ((n : ℝ) + 1) * |W n| := by
          calc 3 * ((n : ℝ) + 2) * |W (n + 1)|
              = |3 * ((n : ℝ) + 2) * W (n + 1)| := by rw [abs_mul, abs_of_pos h3pos]
            _ = |Lop U n * T (n + 1) - ((n : ℝ) + 1) * W n| := by rw [h1]
            _ ≤ |Lop U n * T (n + 1)| + |((n : ℝ) + 1) * W n| := abs_sub _ _
            _ = |Lop U n| * T (n + 1) + ((n : ℝ) + 1) * |W n| := by
                have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                rw [abs_mul, abs_mul, abs_of_pos hTpos, abs_of_pos hn1pos]
        have h3 : |Lop U n| * T (n + 1) ≤ 125 / ((n : ℝ) ^ 3 * Real.sqrt (n : ℝ)) := by
          have hs : Real.sqrt (n : ℝ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by push_cast; linarith)
          have hT' : T (n + 1) ≤ 1 / Real.sqrt (n : ℝ) :=
            hT.trans (one_div_le_one_div_of_le (by positivity) hs)
          calc |Lop U n| * T (n + 1) ≤ (125 / (n : ℝ) ^ 3) * (1 / Real.sqrt (n : ℝ)) := by gcongr
            _ = 125 / ((n : ℝ) ^ 3 * Real.sqrt (n : ℝ)) := by ring
        have h4 : (125 / ((n : ℝ) ^ 3 * Real.sqrt (n : ℝ))) / (3 * ((n : ℝ) + 2)) ≤
            50 / ((n : ℝ) ^ 4 * Real.sqrt (n : ℝ)) := by
          rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hfac : (0 : ℝ) < (n : ℝ) ^ 3 * Real.sqrt (n : ℝ) := by positivity
          have hlin : 125 * (n : ℝ) ≤ 50 * (3 * ((n : ℝ) + 2)) := by linarith
          calc 125 * ((n : ℝ) ^ 4 * Real.sqrt (n : ℝ))
              = (125 * (n : ℝ)) * ((n : ℝ) ^ 3 * Real.sqrt (n : ℝ)) := by ring
            _ ≤ (50 * (3 * ((n : ℝ) + 2))) * ((n : ℝ) ^ 3 * Real.sqrt (n : ℝ)) := by gcongr
            _ = 50 * ((n : ℝ) ^ 3 * Real.sqrt (n : ℝ) * (3 * ((n : ℝ) + 2))) := by ring
        have h5 : (((n : ℝ) + 1) * |W n|) / (3 * ((n : ℝ) + 2)) ≤ (1 / 3 : ℝ) * |W n| := by
          have : ((n : ℝ) + 1) / (3 * ((n : ℝ) + 2)) ≤ 1 / 3 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          calc (((n : ℝ) + 1) * |W n|) / (3 * ((n : ℝ) + 2))
              = (((n : ℝ) + 1) / (3 * ((n : ℝ) + 2))) * |W n| := by ring
            _ ≤ (1 / 3 : ℝ) * |W n| := by gcongr
        have h6 : |W (n + 1)| ≤ (|Lop U n| * T (n + 1) + ((n : ℝ) + 1) * |W n|) / (3 * ((n : ℝ) + 2)) :=
          (le_div_iff₀' h3pos).mpr h2
        rw [add_div] at h6
        have h3' : |Lop U n| * T (n + 1) / (3 * ((n : ℝ) + 2)) ≤
            (125 / ((n : ℝ) ^ 3 * Real.sqrt (n : ℝ))) / (3 * ((n : ℝ) + 2)) := by gcongr
        linarith
      have hratio : ((n : ℝ) + 1) ^ 4 * Real.sqrt ((n : ℝ) + 1) ≤ 2 * ((n : ℝ) ^ 4 * Real.sqrt (n : ℝ)) := by
        have hsq : (((n : ℝ) + 1) ^ 4 * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤
            (2 * ((n : ℝ) ^ 4 * Real.sqrt (n : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
          have h9 : ((n : ℝ) + 1) ^ 9 ≤ 4 * (n : ℝ) ^ 9 := by
            have h11 : ((n : ℝ) + 1) ≤ (11 / 10 : ℝ) * (n : ℝ) := by linarith
            have hpow : ((n : ℝ) + 1) ^ 9 ≤ ((11 / 10 : ℝ) * (n : ℝ)) ^ 9 :=
              pow_le_pow_left₀ (by positivity) h11 9
            rw [mul_pow] at hpow
            have hnum : (11 / 10 : ℝ) ^ 9 ≤ 4 := by norm_num
            have : (0 : ℝ) ≤ (n : ℝ) ^ 9 := by positivity
            nlinarith
          linarith [show (((n : ℝ) + 1) ^ 4) ^ 2 * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ 9 by ring,
                    show 2 ^ 2 * (((n : ℝ) ^ 4) ^ 2 * (n : ℝ)) = 4 * (n : ℝ) ^ 9 by ring]
        exact le_of_sq_le_sq hsq (by positivity)
      have hfin : (1 / 3 : ℝ) * (C / ((n : ℝ) ^ 4 * Real.sqrt (n : ℝ))) +
          50 / ((n : ℝ) ^ 4 * Real.sqrt (n : ℝ)) ≤ C / (((n + 1 : ℕ) : ℝ) ^ 4 * Real.sqrt ((n + 1 : ℕ) : ℝ)) := by
        push_cast
        have hcombine : (1 / 3 : ℝ) * (C / ((n : ℝ) ^ 4 * Real.sqrt (n : ℝ))) +
            50 / ((n : ℝ) ^ 4 * Real.sqrt (n : ℝ)) =
            (C / 3 + 50) / ((n : ℝ) ^ 4 * Real.sqrt (n : ℝ)) := by ring
        rw [hcombine, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (C / 3 + 50) * (((n : ℝ) + 1) ^ 4 * Real.sqrt ((n : ℝ) + 1)) ≤
            (C / 3 + 50) * (2 * ((n : ℝ) ^ 4 * Real.sqrt (n : ℝ))) := by gcongr
        nlinarith [show (0 : ℝ) < (n : ℝ) ^ 4 * Real.sqrt (n : ℝ) by positivity]
      linarith
    · have : n + 1 = 10 := by omega
      rw [this]
      have hsq : Real.sqrt (10 : ℝ) ≤ 10 := by
        have h : (Real.sqrt 10) ^ 2 ≤ 10 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq h (by norm_num)
      rw [le_div_iff₀ (by positivity)]
      push_cast
      have : |W 10| * (10 ^ 4 * Real.sqrt 10) ≤ |W 10| * (10 ^ 4 * 10) := by gcongr
      linarith

-- Telescoping bound on U(N)/T(N) - U(m)/T(m)
lemma U_div_T_diff_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m N : ℕ, 10 ≤ m → m ≤ N →
      |U N / T N - U m / T m| ≤ C / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := by
  obtain ⟨CW, hCWpos, hW⟩ := W_bound
  refine ⟨18 * CW, by positivity, ?_⟩
  have hstep : ∀ j : ℕ, 10 ≤ j →
      |U (j + 1) / T (j + 1) - U j / T j| ≤
        18 * CW * (1 / ((j : ℝ) ^ 2 * Real.sqrt (j : ℝ)) -
          1 / (((j : ℝ) + 1) ^ 2 * Real.sqrt ((j : ℝ) + 1))) := by
    intro j hj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 1 ≤ j)
    have hj10 : (10 : ℝ) ≤ j := by exact_mod_cast hj
    have hTj : (1 / 3 : ℝ) / Real.sqrt (j : ℝ) ≤ T j := T_ge_bound j (by omega)
    have hTj1 : (1 / 3 : ℝ) / Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ T (j + 1) := T_ge_bound (j + 1) (by omega)
    have hTjpos := T_pos j (by omega)
    have hTj1pos := T_pos (j + 1) (by omega)
    have heq : U (j + 1) / T (j + 1) - U j / T j = W j / (T j * T (j + 1)) := by
      unfold W; field_simp
    rw [heq, abs_div, abs_of_pos (mul_pos hTjpos hTj1pos)]
    have hprod : 1 / (9 * ((j : ℝ) + 1)) ≤ T j * T (j + 1) := by
      have h1 : ((1 / 3 : ℝ) / Real.sqrt (j : ℝ)) * ((1 / 3 : ℝ) / Real.sqrt ((j : ℝ) + 1)) ≤ T j * T (j + 1) := by
        push_cast at hTj1; exact mul_le_mul hTj hTj1 (by positivity) hTjpos.le
      have h2 : Real.sqrt (j : ℝ) * Real.sqrt ((j : ℝ) + 1) ≤ (j : ℝ) + 1 := by
        have hsq : (Real.sqrt (j : ℝ) * Real.sqrt ((j : ℝ) + 1)) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hjpos.le, Real.sq_sqrt (by linarith)]
          nlinarith
        exact le_of_sq_le_sq hsq (by positivity)
      have h3 : 1 / (9 * ((j : ℝ) + 1)) ≤
          ((1 / 3 : ℝ) / Real.sqrt (j : ℝ)) * ((1 / 3 : ℝ) / Real.sqrt ((j : ℝ) + 1)) := by
        rw [show ((1 / 3 : ℝ) / Real.sqrt (j : ℝ)) * ((1 / 3 : ℝ) / Real.sqrt ((j : ℝ) + 1)) =
            1 / (9 * (Real.sqrt (j : ℝ) * Real.sqrt ((j : ℝ) + 1))) by ring]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      exact h3.trans h1
    have hW' := hW j hj
    have hdiv : |W j| / (T j * T (j + 1)) ≤ 18 * CW / ((j : ℝ) ^ 3 * Real.sqrt (j : ℝ)) := by
      calc |W j| / (T j * T (j + 1))
          ≤ (CW / ((j : ℝ) ^ 4 * Real.sqrt (j : ℝ))) / (1 / (9 * ((j : ℝ) + 1))) :=
            div_le_div₀ (by positivity) hW' (by positivity) hprod
        _ = 9 * CW * ((j : ℝ) + 1) / ((j : ℝ) ^ 4 * Real.sqrt (j : ℝ)) := by field_simp
        _ ≤ 18 * CW / ((j : ℝ) ^ 3 * Real.sqrt (j : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : 9 * CW * ((j : ℝ) + 1) ≤ 18 * CW * (j : ℝ) := by nlinarith
            have h2 : (0 : ℝ) < (j : ℝ) ^ 3 * Real.sqrt (j : ℝ) := by positivity
            calc 9 * CW * ((j : ℝ) + 1) * ((j : ℝ) ^ 3 * Real.sqrt (j : ℝ))
                ≤ (18 * CW * (j : ℝ)) * ((j : ℝ) ^ 3 * Real.sqrt (j : ℝ)) := by gcongr
              _ = 18 * CW * ((j : ℝ) ^ 4 * Real.sqrt (j : ℝ)) := by ring
    refine hdiv.trans ?_
    have htele : 1 / ((j : ℝ) ^ 3 * Real.sqrt (j : ℝ)) ≤
        1 / ((j : ℝ) ^ 2 * Real.sqrt (j : ℝ)) - 1 / (((j : ℝ) + 1) ^ 2 * Real.sqrt ((j : ℝ) + 1)) := by
      have hrew : 1 / ((j : ℝ) ^ 2 * Real.sqrt (j : ℝ)) - 1 / ((j : ℝ) ^ 3 * Real.sqrt (j : ℝ)) =
          ((j : ℝ) - 1) / ((j : ℝ) ^ 3 * Real.sqrt (j : ℝ)) := by field_simp
      suffices hcmp : 1 / (((j : ℝ) + 1) ^ 2 * Real.sqrt ((j : ℝ) + 1)) ≤
          ((j : ℝ) - 1) / ((j : ℝ) ^ 3 * Real.sqrt (j : ℝ)) by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : ((j : ℝ) ^ 3 * Real.sqrt (j : ℝ)) ^ 2 ≤
          (((j : ℝ) - 1) * (((j : ℝ) + 1) ^ 2 * Real.sqrt ((j : ℝ) + 1))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hjpos.le, Real.sq_sqrt (by linarith)]
        have hdiff : ((j : ℝ) - 1) ^ 2 * ((((j : ℝ) + 1) ^ 2) ^ 2 * ((j : ℝ) + 1)) -
            ((j : ℝ) ^ 3) ^ 2 * (j : ℝ) =
            3 * (j : ℝ) ^ 6 + (j : ℝ) ^ 5 - 5 * (j : ℝ) ^ 4 - 5 * (j : ℝ) ^ 3 +
              (j : ℝ) ^ 2 + 3 * (j : ℝ) + 1 := by ring
        have hpos : (0 : ℝ) ≤ 3 * (j : ℝ) ^ 6 + (j : ℝ) ^ 5 - 5 * (j : ℝ) ^ 4 - 5 * (j : ℝ) ^ 3 +
            (j : ℝ) ^ 2 + 3 * (j : ℝ) + 1 := by
          have : 3 * (j : ℝ) ^ 6 + (j : ℝ) ^ 5 - 5 * (j : ℝ) ^ 4 - 5 * (j : ℝ) ^ 3 =
              (j : ℝ) ^ 3 * (3 * (j : ℝ) ^ 3 + (j : ℝ) ^ 2 - 5 * (j : ℝ) - 5) := by ring
          have : (0 : ℝ) ≤ 3 * (j : ℝ) ^ 3 + (j : ℝ) ^ 2 - 5 * (j : ℝ) - 5 := by
            nlinarith [sq_nonneg (j : ℝ)]
          nlinarith [pow_nonneg hjpos.le 3, sq_nonneg (j : ℝ)]
        linarith
      rw [one_mul]
      exact le_of_sq_le_sq hsq (mul_nonneg (by linarith) (by positivity))
    have : 18 * CW / ((j : ℝ) ^ 3 * Real.sqrt (j : ℝ)) = 18 * CW * (1 / ((j : ℝ) ^ 3 * Real.sqrt (j : ℝ))) := by ring
    rw [this]; gcongr
  intro m N hm hmN
  have hfin : |U N / T N - U m / T m| ≤
      18 * CW * (1 / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) - 1 / ((N : ℝ) ^ 2 * Real.sqrt (N : ℝ))) := by
    induction N with
    | zero => omega
    | succ n ih =>
      by_cases h : m ≤ n
      · have ih' := ih h
        have hs := hstep n (by omega)
        have htri : |U (n + 1) / T (n + 1) - U m / T m| ≤
            |U (n + 1) / T (n + 1) - U n / T n| + |U n / T n - U m / T m| := by
          simpa [sub_add_sub_cancel] using abs_add_le (U (n + 1) / T (n + 1) - U n / T n) (U n / T n - U m / T m)
        push_cast; linarith
      · have : m = n + 1 := by omega
        subst this; simp
  have hNpos : (0 : ℝ) ≤ 1 / ((N : ℝ) ^ 2 * Real.sqrt (N : ℝ)) := by positivity
  have : 18 * CW * (1 / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) - 1 / ((N : ℝ) ^ 2 * Real.sqrt (N : ℝ))) ≤
      18 * CW / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := by
    rw [mul_sub, mul_one_div]; nlinarith
  exact hfin.trans this

-- Now prove D(3k)/T(3k) -> 0 using elementary middle + tail split!
lemma D_three_mul (k : ℕ) :
    D (3 * k) = ∑ j ∈ Icc 1 k, (q (3 * k) (k - j) - q (3 * k) (k + j)) := by
  unfold D
  have hL : ∑ a ∈ range k, q (3 * k) a = ∑ j ∈ Icc 1 k, q (3 * k) (k - j) := by
    refine Finset.sum_bij (fun a _ => k - a) ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_range] at ha; rw [Finset.mem_Icc]; omega
    · intro a1 ha1 a2 ha2 h; rw [Finset.mem_range] at ha1 ha2; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; refine ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro a ha; rw [Finset.mem_range] at ha; congr 1; omega
  have hR : ∑ a ∈ Icc (k + 1) (3 * k), q (3 * k) a = ∑ j ∈ Icc 1 k, q (3 * k) (k + j) := by
    have hsub : ∑ a ∈ Icc (k + 1) (3 * k), q (3 * k) a = ∑ a ∈ Icc (k + 1) (2 * k), q (3 * k) a := by
      symm
      apply Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega))
      intro a ha1 ha2
      rw [Finset.mem_Icc] at ha1 ha2
      exact q_eq_zero_of_gt (by omega)
    rw [hsub]
    refine Finset.sum_bij (fun a _ => a - k) ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
    · intro a1 ha1 a2 ha2 h; rw [Finset.mem_Icc] at ha1 ha2; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; refine ⟨k + j, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro a ha; rw [Finset.mem_Icc] at ha; congr 1; omega
  rw [Finset.sum_sub_distrib, ← hL, ← hR]
  have hsplit1 : range (3 * k + 1) = range k ∪ ({k} ∪ Icc (k + 1) (3 * k)) := by
    ext x; simp only [mem_range, mem_union, mem_singleton, mem_Icc]; omega
  have hd1 : Disjoint (range k) ({k} ∪ Icc (k + 1) (3 * k)) := by
    rw [Finset.disjoint_left]; intro x hx; simp only [mem_range, mem_union, mem_singleton, mem_Icc] at hx ⊢; omega
  have hd2 : Disjoint ({k} : Finset ℕ) (Icc (k + 1) (3 * k)) := by
    rw [Finset.disjoint_left]; intro x hx; simp only [mem_singleton, mem_Icc] at hx ⊢; omega
  rw [hsplit1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
  have h1 : ∑ x ∈ range k, (if 3 * x < 3 * k then q (3 * k) x else if 3 * k < 3 * x then -q (3 * k) x else 0) =
      ∑ x ∈ range k, q (3 * k) x := by
    refine Finset.sum_congr rfl fun x hx => ?_; rw [mem_range] at hx; rw [if_pos (by omega)]
  have h2 : ∑ x ∈ Icc (k + 1) (3 * k), (if 3 * x < 3 * k then q (3 * k) x else if 3 * k < 3 * x then -q (3 * k) x else 0) =
      -∑ x ∈ Icc (k + 1) (3 * k), q (3 * k) x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_; rw [mem_Icc] at hx; rw [if_neg (by omega), if_pos (by omega)]
  rw [h1, h2, if_neg (by omega), if_neg (by omega)]
  ring

noncomputable def rL (k i : ℕ) : ℝ :=
  (((k : ℝ) - (i : ℝ) + 1) ^ 2) / (((k : ℝ) + 2 * (i : ℝ) - 1) * ((k : ℝ) + 2 * (i : ℝ)))

noncomputable def rR (k i : ℕ) : ℝ :=
  (((k : ℝ) - 2 * (i : ℝ) + 2) * ((k : ℝ) - 2 * (i : ℝ) + 1)) / (((k : ℝ) + (i : ℝ)) ^ 2)

lemma q_left_step (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    q (3 * k) (k - i) = rL k i * q (3 * k) (k - (i - 1)) := by
  unfold q triP rL
  rw [if_pos (by omega), if_pos (by omega)]
  set a := k - i
  set b := k + 2 * i - 2
  have hs1 : 3 * k - 2 * a = b + 2 := by omega
  have hs2 : 3 * k - 2 * (k - (i - 1)) = b := by omega
  have hki : k - (i - 1) = a + 1 := by omega
  have ha1 : (b + 2) + a + a = 3 * k := by omega
  have ha2 : b + (a + 1) + (a + 1) = 3 * k := by omega
  rw [hs1, hs2, hki, ha1, ha2]
  have hf1 : ((a + 1).factorial : ℝ) = ((k : ℝ) - (i : ℝ) + 1) * (a.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    have ha_cast : (a : ℝ) = (k : ℝ) - (i : ℝ) := by dsimp [a]; rw [Nat.cast_sub hik]
    push_cast; rw [ha_cast]
  have hf2 : ((b + 2).factorial : ℝ) =
      ((k : ℝ) + 2 * (i : ℝ)) * ((k : ℝ) + 2 * (i : ℝ) - 1) * (b.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    have hb_cast : (b : ℝ) = (k : ℝ) + 2 * (i : ℝ) - 2 := by
      dsimp [b]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast; rw [hb_cast]; ring
  rw [hf1, hf2]
  have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (b.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (3 : ℝ) ^ (3 * k) ≠ 0 := by positivity
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hk' : (i : ℝ) ≤ k := by exact_mod_cast hik
  have h4 : (k : ℝ) + 2 * (i : ℝ) - 1 ≠ 0 := by linarith
  have h5 : (k : ℝ) + 2 * (i : ℝ) ≠ 0 := by linarith
  have h6 : (k : ℝ) - (i : ℝ) + 1 ≠ 0 := by linarith
  field_simp [h1, h2, h3, h4, h5, h6]

lemma q_right_step (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ k) :
    q (3 * k) (k + i) = rR k i * q (3 * k) (k + (i - 1)) := by
  unfold q triP rR
  rw [if_pos (by omega), if_pos (by omega)]
  set a := k + (i - 1)
  set b := k - 2 * i
  have hs1 : 3 * k - 2 * (k + i) = b := by omega
  have hs2 : 3 * k - 2 * a = b + 2 := by omega
  have hki : k + i = a + 1 := by omega
  have ha1 : b + (a + 1) + (a + 1) = 3 * k := by omega
  have ha2 : (b + 2) + a + a = 3 * k := by omega
  rw [hs1, hs2, hki, ha1, ha2]
  have hf1 : ((a + 1).factorial : ℝ) = ((k : ℝ) + (i : ℝ)) * (a.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    have ha_cast : (a : ℝ) = (k : ℝ) + (i : ℝ) - 1 := by
      dsimp [a]; rw [Nat.cast_add, Nat.cast_sub hi1]; push_cast; ring
    push_cast; rw [ha_cast]; ring
  have hf2 : ((b + 2).factorial : ℝ) =
      ((k : ℝ) - 2 * (i : ℝ) + 2) * ((k : ℝ) - 2 * (i : ℝ) + 1) * (b.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    have hb_cast : (b : ℝ) = (k : ℝ) - 2 * (i : ℝ) := by
      dsimp [b]; rw [Nat.cast_sub hi2]; push_cast; ring
    push_cast; rw [hb_cast]; ring
  rw [hf1, hf2]
  have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (b.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (3 : ℝ) ^ (3 * k) ≠ 0 := by positivity
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hk2' : 2 * (i : ℝ) ≤ k := by exact_mod_cast hi2
  have h4 : (k : ℝ) + (i : ℝ) ≠ 0 := by linarith
  have h5 : (k : ℝ) - 2 * (i : ℝ) + 2 ≠ 0 := by linarith
  have h6 : (k : ℝ) - 2 * (i : ℝ) + 1 ≠ 0 := by linarith
  have h56 : ((k : ℝ) - (i : ℝ) * 2 + 2) * ((k : ℝ) - (i : ℝ) * 2 + 1) ≠ 0 :=
    mul_ne_zero (by linarith) (by linarith)
  field_simp [h1, h2, h3, h4, h5, h6]
  rw [div_self h56]

lemma rL_bounds (k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    0 ≤ rL k i ∧ rL k i ≤ (k : ℝ) / ((k : ℝ) + (i : ℝ)) := by
  unfold rL
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hk : (i : ℝ) ≤ k := by exact_mod_cast hik
  have hden : (0 : ℝ) < ((k : ℝ) + 2 * (i : ℝ) - 1) * ((k : ℝ) + 2 * (i : ℝ)) := by nlinarith
  constructor
  · positivity
  · rw [div_le_div_iff₀ hden (by linarith)]
    have h1 : (0 : ℝ) ≤ (i : ℝ) ^ 2 * ((k : ℝ) - (i : ℝ)) := by nlinarith
    have h2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 * ((i : ℝ) - 1) := by nlinarith
    have h3 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have h4 : (0 : ℝ) ≤ (k : ℝ) * (i : ℝ) * ((i : ℝ) - 1) := by nlinarith
    nlinarith

lemma rR_bounds (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ k) :
    0 ≤ rR k i ∧ rR k i ≤ (k : ℝ) / ((k : ℝ) + (i : ℝ)) := by
  unfold rR
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hk : 2 * (i : ℝ) ≤ k := by exact_mod_cast hi2
  constructor
  · have : 0 ≤ (k : ℝ) - 2 * (i : ℝ) + 2 := by linarith
    have : 0 ≤ (k : ℝ) - 2 * (i : ℝ) + 1 := by linarith
    positivity
  · rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have hpos : (0 : ℝ) < (k : ℝ) + (i : ℝ) := by linarith
    have h1 : ((k : ℝ) - 2 * (i : ℝ) + 2) * ((k : ℝ) - 2 * (i : ℝ) + 1) ≤ (k : ℝ) * ((k : ℝ) + (i : ℝ)) := by
      have ha : (0 : ℝ) ≤ (i : ℝ) * ((k : ℝ) - 2 * (i : ℝ)) := by nlinarith
      have hb : (0 : ℝ) ≤ ((i : ℝ) - 1) * (k : ℝ) := by nlinarith
      nlinarith
    nlinarith

lemma rL_sub_rR_bound (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ k) :
    |rL k i - rR k i| ≤ 100 * (i : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  unfold rL rR
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi1
  have hk2 : 2 * (i : ℝ) ≤ k := by exact_mod_cast hi2
  have hkpos : (0 : ℝ) < k := by linarith
  have hd1 : (0 : ℝ) < (k : ℝ) + 2 * (i : ℝ) - 1 := by linarith
  have hd2 : (0 : ℝ) < (k : ℝ) + 2 * (i : ℝ) := by linarith
  have hd3 : (0 : ℝ) < (k : ℝ) + (i : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < ((k : ℝ) + 2 * (i : ℝ) - 1) * ((k : ℝ) + 2 * (i : ℝ)) * ((k : ℝ) + (i : ℝ)) ^ 2 :=
    mul_pos (mul_pos hd1 hd2) (sq_pos_of_pos hd3)
  have heq : (((k : ℝ) - (i : ℝ) + 1) ^ 2) / (((k : ℝ) + 2 * (i : ℝ) - 1) * ((k : ℝ) + 2 * (i : ℝ))) -
      (((k : ℝ) - 2 * (i : ℝ) + 2) * ((k : ℝ) - 2 * (i : ℝ) + 1)) / (((k : ℝ) + (i : ℝ)) ^ 2) =
      (6 * (k : ℝ) ^ 2 * (i : ℝ) ^ 2 - 6 * (k : ℝ) ^ 2 * (i : ℝ) + 2 * (k : ℝ) ^ 2 +
       6 * (k : ℝ) * (i : ℝ) ^ 2 - 6 * (k : ℝ) * (i : ℝ) + 2 * (k : ℝ) -
       15 * (i : ℝ) ^ 4 + 30 * (i : ℝ) ^ 3 - 19 * (i : ℝ) ^ 2 + 4 * (i : ℝ)) /
      (((k : ℝ) + 2 * (i : ℝ) - 1) * ((k : ℝ) + 2 * (i : ℝ)) * ((k : ℝ) + (i : ℝ)) ^ 2) := by
    rw [div_sub_div _ _ (mul_ne_zero hd1.ne' hd2.ne') (pow_ne_zero 2 hd3.ne')]
    congr 1; ring
  rw [heq, abs_div, abs_of_pos hden_pos]
  have hden : (k : ℝ) ^ 4 ≤ ((k : ℝ) + 2 * (i : ℝ) - 1) * ((k : ℝ) + 2 * (i : ℝ)) * ((k : ℝ) + (i : ℝ)) ^ 2 := by
    have h1 : (k : ℝ) ≤ (k : ℝ) + 2 * (i : ℝ) - 1 := by linarith
    have h2 : (k : ℝ) ≤ (k : ℝ) + 2 * (i : ℝ) := by linarith
    have h3 : (k : ℝ) ≤ (k : ℝ) + (i : ℝ) := by linarith
    calc (k : ℝ) ^ 4 = (k : ℝ) * (k : ℝ) * (k : ℝ) ^ 2 := by ring
      _ ≤ ((k : ℝ) + 2 * (i : ℝ) - 1) * ((k : ℝ) + 2 * (i : ℝ)) * ((k : ℝ) + (i : ℝ)) ^ 2 := by gcongr
  have hnum : |6 * (k : ℝ) ^ 2 * (i : ℝ) ^ 2 - 6 * (k : ℝ) ^ 2 * (i : ℝ) + 2 * (k : ℝ) ^ 2 +
      6 * (k : ℝ) * (i : ℝ) ^ 2 - 6 * (k : ℝ) * (i : ℝ) + 2 * (k : ℝ) -
      15 * (i : ℝ) ^ 4 + 30 * (i : ℝ) ^ 3 - 19 * (i : ℝ) ^ 2 + 4 * (i : ℝ)| ≤
      100 * (k : ℝ) ^ 2 * (i : ℝ) ^ 2 := by
    set x : ℝ := (k : ℝ)
    set y : ℝ := (i : ℝ)
    have hy1 : 1 ≤ y := hi
    have hxy : y ≤ x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hy_le_y2 : y ≤ y ^ 2 := by nlinarith
    have hx_le_x2 : x ≤ x ^ 2 := by nlinarith
    have hy2_le_x2 : y ^ 2 ≤ x ^ 2 := by nlinarith
    have h1 : y ^ 4 ≤ x ^ 2 * y ^ 2 := by
      calc y ^ 4 = y ^ 2 * y ^ 2 := by ring
        _ ≤ x ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right hy2_le_x2 (sq_nonneg y)
    have h2 : y ^ 3 ≤ x ^ 2 * y ^ 2 := by
      calc y ^ 3 = y * y ^ 2 := by ring
        _ ≤ y ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right hy_le_y2 (sq_nonneg y)
        _ ≤ x ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right hy2_le_x2 (sq_nonneg y)
    have h3 : x ^ 2 * y ≤ x ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_left hy_le_y2 (sq_nonneg x)
    have h4 : x ^ 2 ≤ x ^ 2 * y ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left (by nlinarith : (1 : ℝ) ≤ y ^ 2) (sq_nonneg x)
    have h5 : x * y ^ 2 ≤ x ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_right hx_le_x2 (sq_nonneg y)
    have h6 : x * y ≤ x ^ 2 * y ^ 2 := (mul_le_mul_of_nonneg_left hy_le_y2 (by linarith)).trans h5
    have h7 : x ≤ x ^ 2 * y ^ 2 := hx_le_x2.trans h4
    have h8 : y ^ 2 ≤ x ^ 2 * y ^ 2 := hy2_le_x2.trans h4
    have h9 : y ≤ x ^ 2 * y ^ 2 := hy_le_y2.trans h8
    have h0a : 0 ≤ x ^ 2 * y ^ 2 := by positivity
    have h0b : 0 ≤ x ^ 2 * y := by positivity
    have h0c : 0 ≤ x ^ 2 := by positivity
    have h0d : 0 ≤ x * y ^ 2 := by positivity
    have h0e : 0 ≤ x * y := by positivity
    have h0f : 0 ≤ x := by linarith
    have h0g : 0 ≤ y ^ 4 := by positivity
    have h0h : 0 ≤ y ^ 3 := by positivity
    have h0i : 0 ≤ y ^ 2 := by positivity
    have h0j : 0 ≤ y := by linarith
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ (100 * (k : ℝ) ^ 2 * (i : ℝ) ^ 2) / (k : ℝ) ^ 4 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 100 * (i : ℝ) ^ 2 / (k : ℝ) ^ 2 := by field_simp

lemma abs_prod_sub_prod_le {n : ℕ} (a b : ℕ → ℝ)
    (ha : ∀ i < n, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i < n, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ range n, a i - ∏ i ∈ range n, b i| ≤ ∑ i ∈ range n, |a i - b i| := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have hP : 0 ≤ ∏ i ∈ range m, a i ∧ ∏ i ∈ range m, a i ≤ 1 :=
      ⟨Finset.prod_nonneg fun i hi => (ha i (by rw [mem_range] at hi; omega)).1,
       Finset.prod_le_one (fun i hi => (ha i (by rw [mem_range] at hi; omega)).1)
         (fun i hi => (ha i (by rw [mem_range] at hi; omega)).2)⟩
    have hbm := hb m (by omega)
    have hih := ih (fun i hi => ha i (by omega)) (fun i hi => hb i (by omega))
    have hsplit : (∏ i ∈ range m, a i) * a m - (∏ i ∈ range m, b i) * b m =
        (∏ i ∈ range m, a i) * (a m - b m) + ((∏ i ∈ range m, a i) - (∏ i ∈ range m, b i)) * b m := by ring
    rw [hsplit]
    calc |(∏ i ∈ range m, a i) * (a m - b m) + ((∏ i ∈ range m, a i) - (∏ i ∈ range m, b i)) * b m|
        ≤ |(∏ i ∈ range m, a i) * (a m - b m)| + |((∏ i ∈ range m, a i) - (∏ i ∈ range m, b i)) * b m| := abs_add_le _ _
      _ = (∏ i ∈ range m, a i) * |a m - b m| + |∏ i ∈ range m, a i - ∏ i ∈ range m, b i| * b m := by
          rw [abs_mul, abs_mul, abs_of_nonneg hP.1, abs_of_nonneg hbm.1]
      _ ≤ 1 * |a m - b m| + |∏ i ∈ range m, a i - ∏ i ∈ range m, b i| * 1 := by gcongr; exact hP.2; exact hbm.2
      _ ≤ (∑ i ∈ range m, |a i - b i|) + |a m - b m| := by linarith

lemma tail_sum_bound (k M : ℕ) (f : ℕ → ℝ) (hM : 4 ≤ M) (hMk : M ≤ k)
    (hnonneg : ∀ j, 0 ≤ f j) (h0 : f 0 ≤ 1 / (k : ℝ))
    (hstep : ∀ j, 1 ≤ j → j ≤ k → f j ≤ ((k : ℝ) / ((k : ℝ) + (j : ℝ))) * f (j - 1)) :
    ∑ j ∈ Icc (M + 1) k, f j ≤ 14 * (k : ℝ) / (M : ℝ) ^ 3 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 1 ≤ k)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 1 ≤ M)
  have hdec : ∀ j, j ≤ k → f j ≤ f 0 := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ n ih =>
      have hs := hstep (n + 1) (by omega) hj
      have hr : (k : ℝ) / ((k : ℝ) + ((n + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc f (n + 1) ≤ ((k : ℝ) / ((k : ℝ) + ((n + 1 : ℕ) : ℝ))) * f n := hs
        _ ≤ 1 * f n := by gcongr; exact hnonneg n
        _ ≤ f 0 := by linarith [ih (by omega)]
  set H := M / 2
  have hH2 : 2 ≤ H := by omega
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 1 ≤ H)
  have hfM : f M ≤ ((k : ℝ) / ((k : ℝ) + (H : ℝ))) ^ (M - H) * f H := by
    have haux : ∀ t, t ≤ M - H → f (H + t) ≤ ((k : ℝ) / ((k : ℝ) + (H : ℝ))) ^ t * f H := by
      intro t ht
      induction t with
      | zero => simp
      | succ n ih =>
        have hs := hstep (H + n + 1) (by omega) (by omega)
        have hsub : H + n + 1 - 1 = H + n := by omega
        rw [hsub] at hs
        have hle : (k : ℝ) / ((k : ℝ) + ((H + n + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k : ℝ) + (H : ℝ)) := by
          gcongr; linarith
        have h1 : f (H + n + 1) ≤ ((k : ℝ) / ((k : ℝ) + (H : ℝ))) * f (H + n) :=
          hs.trans (by gcongr; exact hnonneg _)
        calc f (H + (n + 1)) = f (H + n + 1) := by ring_nf
          _ ≤ ((k : ℝ) / ((k : ℝ) + (H : ℝ))) * f (H + n) := h1
          _ ≤ ((k : ℝ) / ((k : ℝ) + (H : ℝ))) * (((k : ℝ) / ((k : ℝ) + (H : ℝ))) ^ n * f H) := by gcongr; exact ih (by omega)
          _ = ((k : ℝ) / ((k : ℝ) + (H : ℝ))) ^ (n + 1) * f H := by rw [pow_succ]; ring
    simpa [Nat.add_sub_of_le (by omega : H ≤ M)] using haux (M - H) le_rfl
  have hBern : (1 + ((M - H : ℕ) : ℝ) * ((H : ℝ) / (k : ℝ))) ≤ (1 + (H : ℝ) / (k : ℝ)) ^ (M - H) :=
    one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ (H : ℝ) / (k : ℝ) by positivity]) (M - H)
  have hM2 : (M : ℝ) ^ 2 / 7 ≤ ((M - H : ℕ) : ℝ) * (H : ℝ) := by
    have hMH : 2 * H ≤ M ∧ M ≤ 2 * H + 1 := by omega
    have h1 : (M : ℝ) ≤ 2 * (H : ℝ) + 1 := by exact_mod_cast hMH.2
    have h2 : (H : ℝ) ≤ ((M - H : ℕ) : ℝ) := by exact_mod_cast (by omega : H ≤ M - H)
    have hH2' : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH2
    have hsq : (M : ℝ) ^ 2 ≤ (2 * (H : ℝ) + 1) ^ 2 := by nlinarith
    have hsq2 : (2 * (H : ℝ) + 1) ^ 2 ≤ 7 * (H : ℝ) ^ 2 := by nlinarith
    have hprod : (H : ℝ) ^ 2 ≤ ((M - H : ℕ) : ℝ) * (H : ℝ) := by nlinarith
    linarith
  have hfM_le : f M ≤ 7 / (M : ℝ) ^ 2 := by
    have hinv : ((k : ℝ) / ((k : ℝ) + (H : ℝ))) ^ (M - H) = ((1 + (H : ℝ) / (k : ℝ)) ^ (M - H))⁻¹ := by
      rw [← inv_pow]; congr 1; field_simp
    have hpow_ge : (M : ℝ) ^ 2 / (7 * (k : ℝ)) ≤ (1 + (H : ℝ) / (k : ℝ)) ^ (M - H) := by
      have : (M : ℝ) ^ 2 / (7 * (k : ℝ)) ≤ ((M - H : ℕ) : ℝ) * ((H : ℝ) / (k : ℝ)) := by
        rw [show (M : ℝ) ^ 2 / (7 * (k : ℝ)) = ((M : ℝ) ^ 2 / 7) / (k : ℝ) by ring,
            show ((M - H : ℕ) : ℝ) * ((H : ℝ) / (k : ℝ)) = (((M - H : ℕ) : ℝ) * (H : ℝ)) / (k : ℝ) by ring]
        gcongr
      linarith
    have hinv_le : ((k : ℝ) / ((k : ℝ) + (H : ℝ))) ^ (M - H) ≤ 7 * (k : ℝ) / (M : ℝ) ^ 2 := by
      rw [hinv, show 7 * (k : ℝ) / (M : ℝ) ^ 2 = ((M : ℝ) ^ 2 / (7 * (k : ℝ)))⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) hpow_ge
    calc f M ≤ ((k : ℝ) / ((k : ℝ) + (H : ℝ))) ^ (M - H) * f H := hfM
      _ ≤ (7 * (k : ℝ) / (M : ℝ) ^ 2) * (1 / (k : ℝ)) := by
          exact mul_le_mul hinv_le ((hdec H (by omega)).trans h0) (hnonneg H) (by positivity)
      _ = 7 / (M : ℝ) ^ 2 := by field_simp
  set r : ℝ := (k : ℝ) / ((k : ℝ) + (M : ℝ))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hgeom : ∀ t, t ≤ k - M → f (M + t) ≤ r ^ t * f M := by
    intro t ht
    induction t with
    | zero => simp
    | succ n ih =>
      have hs := hstep (M + n + 1) (by omega) (by omega)
      have hsub : M + n + 1 - 1 = M + n := by omega
      rw [hsub] at hs
      have hle : (k : ℝ) / ((k : ℝ) + ((M + n + 1 : ℕ) : ℝ)) ≤ r := by
        dsimp [r]; gcongr; linarith
      have h1 : f (M + n + 1) ≤ r * f (M + n) := hs.trans (by gcongr; exact hnonneg _)
      calc f (M + (n + 1)) = f (M + n + 1) := by ring_nf
        _ ≤ r * f (M + n) := h1
        _ ≤ r * (r ^ n * f M) := by gcongr; exact ih (by omega)
        _ = r ^ (n + 1) * f M := by rw [pow_succ]; ring
  have hsum_eq : ∑ j ∈ Icc (M + 1) k, f j = ∑ t ∈ range (k - M), f (M + (t + 1)) := by
    refine Finset.sum_bij (fun j _ => j - M - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
    · intro j1 h1 j2 h2 h; rw [mem_Icc] at h1 h2; omega
    · intro t ht; rw [mem_range] at ht; refine ⟨M + t + 1, mem_Icc.mpr (by omega), by omega⟩
    · intro j hj; rw [mem_Icc] at hj; congr 1; omega
  rw [hsum_eq]
  calc ∑ t ∈ range (k - M), f (M + (t + 1))
      ≤ ∑ t ∈ range (k - M), r ^ (t + 1) * f M :=
        Finset.sum_le_sum fun t ht => hgeom (t + 1) (by rw [mem_range] at ht; omega)
    _ ≤ ∑ t ∈ range (k - M), r ^ t * f M := by
        refine Finset.sum_le_sum fun t _ => ?_
        have : r ^ (t + 1) ≤ r ^ t := by rw [pow_succ]; nlinarith [pow_nonneg hr0 t]
        gcongr; exact hnonneg M
    _ = (∑ t ∈ range (k - M), r ^ t) * f M := by rw [← Finset.sum_mul]
    _ = ((1 - r ^ (k - M)) / (1 - r)) * f M := by
        rw [geom_sum_eq hr1.ne]
        congr 1
        have hne1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
        have hne2 : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne.symm
        field_simp [hne1, hne2]; ring
    _ ≤ (1 / (1 - r)) * (7 / (M : ℝ) ^ 2) := by
        have h1 : (1 - r ^ (k - M)) / (1 - r) ≤ 1 / (1 - r) := by
          gcongr; linarith [pow_nonneg hr0 (k - M)]
        exact mul_le_mul h1 hfM_le (hnonneg M) (by positivity)
    _ ≤ (2 * (k : ℝ) / (M : ℝ)) * (7 / (M : ℝ) ^ 2) := by
        have h1r : 1 / (1 - r) = ((k : ℝ) + (M : ℝ)) / (M : ℝ) := by
          dsimp [r]
          have hkm_ne : (k : ℝ) + (M : ℝ) ≠ 0 := by positivity
          field_simp [hMpos.ne', hkm_ne]; ring
        rw [h1r]
        have hMk' : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hMk
        have : ((k : ℝ) + (M : ℝ)) / (M : ℝ) ≤ 2 * (k : ℝ) / (M : ℝ) := by
          gcongr; linarith
        gcongr
    _ = 14 * (k : ℝ) / (M : ℝ) ^ 3 := by ring

lemma D_three_mul_bound (k M : ℕ) (hM : 4 ≤ M) (h2M : 2 * M ≤ k) :
    |D (3 * k)| ≤ 100 * (M : ℝ) ^ 4 / (k : ℝ) ^ 3 + 28 * (k : ℝ) / (M : ℝ) ^ 3 := by
  rw [D_three_mul]
  have hsplit : Icc 1 k = Icc 1 M ∪ Icc (M + 1) k := by
    ext x; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 M) (Icc (M + 1) k) := by
    rw [Finset.disjoint_left]; intro x hx; simp only [mem_Icc] at hx ⊢; omega
  rw [hsplit, Finset.sum_union hdisj]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- middle part
    have hqL : ∀ j ≤ M, q (3 * k) (k - j) = q0 k * ∏ i ∈ range j, rL k (i + 1) := by
      intro j hj
      induction j with
      | zero => simp [q_three_mul]
      | succ n ih =>
        rw [Finset.prod_range_succ, q_left_step k (n + 1) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel]
        rw [ih (by omega)]; ring
    have hqR : ∀ j ≤ M, q (3 * k) (k + j) = q0 k * ∏ i ∈ range j, rR k (i + 1) := by
      intro j hj
      induction j with
      | zero => simp [q_three_mul]
      | succ n ih =>
        rw [Finset.prod_range_succ, q_right_step k (n + 1) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel]
        rw [ih (by omega)]; ring
    have hq0pos : 0 < q0 k := triP_pos k k k
    have hterm : ∀ j ∈ Icc 1 M, |q (3 * k) (k - j) - q (3 * k) (k + j)| ≤ 100 * (M : ℝ) ^ 3 / (k : ℝ) ^ 3 := by
      intro j hj
      rw [mem_Icc] at hj
      rw [hqL j hj.2, hqR j hj.2, ← mul_sub, abs_mul, abs_of_pos hq0pos]
      have hprod := abs_prod_sub_prod_le (n := j) (fun i => rL k (i + 1)) (fun i => rR k (i + 1))
        (fun i hi => by
          have hb := rL_bounds k (i + 1) (by omega) (by omega)
          exact ⟨hb.1, hb.2.trans (by rw [div_le_one (by positivity)]; linarith)⟩)
        (fun i hi => by
          have hb := rR_bounds k (i + 1) (by omega) (by omega)
          exact ⟨hb.1, hb.2.trans (by rw [div_le_one (by positivity)]; linarith)⟩)
      have hsum : ∑ i ∈ range j, |rL k (i + 1) - rR k (i + 1)| ≤ 100 * (M : ℝ) ^ 3 / (k : ℝ) ^ 2 := by
        calc ∑ i ∈ range j, |rL k (i + 1) - rR k (i + 1)|
            ≤ ∑ i ∈ range j, 100 * ((i + 1 : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 2 :=
              Finset.sum_le_sum fun i hi => rL_sub_rR_bound k (i + 1) (by omega) (by rw [mem_range] at hi; omega)
          _ ≤ ∑ _i ∈ range j, 100 * (M : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [mem_range] at hi
              have : ((i + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ M)
              gcongr
          _ = (j : ℝ) * (100 * (M : ℝ) ^ 2 / (k : ℝ) ^ 2) := by simp
          _ ≤ (M : ℝ) * (100 * (M : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
              have : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj.2
              gcongr
          _ = 100 * (M : ℝ) ^ 3 / (k : ℝ) ^ 2 := by ring
      calc q0 k * |∏ i ∈ range j, rL k (i + 1) - ∏ i ∈ range j, rR k (i + 1)|
          ≤ (1 / (k : ℝ)) * (100 * (M : ℝ) ^ 3 / (k : ℝ) ^ 2) :=
            mul_le_mul (q0_le_inv k (by omega)) (hprod.trans hsum) (abs_nonneg _) (by positivity)
        _ = 100 * (M : ℝ) ^ 3 / (k : ℝ) ^ 3 := by ring
    calc |∑ j ∈ Icc 1 M, (q (3 * k) (k - j) - q (3 * k) (k + j))|
        ≤ ∑ j ∈ Icc 1 M, |q (3 * k) (k - j) - q (3 * k) (k + j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Icc 1 M, (100 * (M : ℝ) ^ 3 / (k : ℝ) ^ 3) := Finset.sum_le_sum hterm
      _ = (M : ℝ) * (100 * (M : ℝ) ^ 3 / (k : ℝ) ^ 3) := by simp [Nat.card_Icc]
      _ = 100 * (M : ℝ) ^ 4 / (k : ℝ) ^ 3 := by ring
  · -- tail part
    have htL := tail_sum_bound k M (fun j => q (3 * k) (k - j)) hM (by omega)
      (fun j => q_nonneg _ _) (by simpa [q_three_mul] using q0_le_inv k (by omega))
      (fun j hj1 hjk => by
        rw [q_left_step k j hj1 hjk]
        exact mul_le_mul_of_nonneg_right (rL_bounds k j hj1 hjk).2 (q_nonneg _ _))
    have htR := tail_sum_bound k M (fun j => q (3 * k) (k + j)) hM (by omega)
      (fun j => q_nonneg _ _) (by simpa [q_three_mul] using q0_le_inv k (by omega))
      (fun j hj1 hjk => by
        by_cases h2j : 2 * j ≤ k
        · rw [q_right_step k j hj1 h2j]
          exact mul_le_mul_of_nonneg_right (rR_bounds k j hj1 h2j).2 (q_nonneg _ _)
        · rw [q_eq_zero_of_gt (by omega)]
          have : 0 ≤ q (3 * k) (k + (j - 1)) := q_nonneg _ _
          positivity)
    calc |∑ j ∈ Icc (M + 1) k, (q (3 * k) (k - j) - q (3 * k) (k + j))|
        ≤ ∑ j ∈ Icc (M + 1) k, |q (3 * k) (k - j) - q (3 * k) (k + j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Icc (M + 1) k, (q (3 * k) (k - j) + q (3 * k) (k + j)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := q_nonneg (3 * k) (k - j)
          have h2 := q_nonneg (3 * k) (k + j)
          rw [abs_le]; constructor <;> linarith
      _ = (∑ j ∈ Icc (M + 1) k, q (3 * k) (k - j)) + ∑ j ∈ Icc (M + 1) k, q (3 * k) (k + j) :=
          Finset.sum_add_distrib
      _ ≤ 14 * (k : ℝ) / (M : ℝ) ^ 3 + 14 * (k : ℝ) / (M : ℝ) ^ 3 := add_le_add htL htR
      _ = 28 * (k : ℝ) / (M : ℝ) ^ 3 := by ring

lemma tendsto_U_div_T_three_mul :
    Tendsto (fun k : ℕ => U (3 * k) / T (3 * k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC⟩ := exists_nat_gt (max 4 (1200 / ε))
  have hC4 : 4 ≤ C := by
    have : (4 : ℝ) < C := lt_of_le_of_lt (le_max_left _ _) hC
    exact_mod_cast this.le
  have hCε : 1200 / (C : ℝ) < ε := by
    have h1 : 1200 / ε < (C : ℝ) := lt_of_le_of_lt (le_max_right _ _) hC
    have hCpos : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
    exact (div_lt_iff₀ hCpos).mpr (by rwa [div_lt_iff₀ hε, mul_comm] at h1)
  obtain ⟨K0, hK0⟩ := exists_nat_gt (max (16 * (C : ℝ) ^ 2) (((2400 * (C : ℝ) ^ 4 + 24) / ε) ^ 2))
  refine ⟨K0 + 16, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero]
  set s := Nat.sqrt k
  set M := C * s
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 1 ≤ k)
  have hs_ge : Real.sqrt (k : ℝ) / 2 ≤ (s : ℝ) := by
    have h1 : k < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt k
    have h2 : Real.sqrt (k : ℝ) ≤ (s : ℝ) + 1 := by
      have hsq : (Real.sqrt (k : ℝ)) ^ 2 ≤ ((s : ℝ) + 1) ^ 2 := by
        rw [Real.sq_sqrt hkpos.le]; exact_mod_cast h1.le
      exact le_of_sq_le_sq hsq (by positivity)
    have hs1 : 1 ≤ s := by
      have : 1 * 1 ≤ k := by omega
      exact Nat.le_sqrt.mpr this
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
    linarith
  have hs_le : (s : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have h1 : s * s ≤ k := Nat.sqrt_le k
    have hsq : (s : ℝ) ^ 2 ≤ (Real.sqrt (k : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hkpos.le, sq]; exact_mod_cast h1
    exact le_of_sq_le_sq hsq (by positivity)
  have hkK0 : (K0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : K0 ≤ k)
  have hk_big : 16 * (C : ℝ) ^ 2 < (k : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hK0 hkK0)
  have h2M : 2 * M ≤ k := by
    have h1 : (2 * M : ℝ) ≤ 2 * (C : ℝ) * Real.sqrt (k : ℝ) := by
      dsimp [M]; push_cast; rw [mul_assoc]; gcongr
    have h2 : 2 * (C : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have hsq : (2 * (C : ℝ) * Real.sqrt (k : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hkpos.le]; nlinarith
      exact le_of_sq_le_sq hsq hkpos.le
    exact_mod_cast (h1.trans h2)
  have hM4 : 4 ≤ M := by
    have hs1 : 1 ≤ s := Nat.le_sqrt.mpr (by omega)
    dsimp [M]; nlinarith
  have hD := D_three_mul_bound k M hM4 h2M
  have hA : |A (3 * k)| ≤ 1 / (k : ℝ) := by
    have hq0pos : 0 < q0 k := triP_pos k k k
    rw [A_mod0 k, abs_mul, abs_of_pos hq0pos]
    have h1 : (1 / 9 + 4 / (243 * (k : ℝ)) + 32 / (2187 * (k : ℝ) ^ 2)) ≤ 1 := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have : 4 / (243 * (k : ℝ)) ≤ 4 / 243 := by gcongr; linarith
      have : 32 / (2187 * (k : ℝ) ^ 2) ≤ 32 / 2187 := by gcongr; nlinarith
      linarith
    have h0 : 0 ≤ 1 / 9 + 4 / (243 * (k : ℝ)) + 32 / (2187 * (k : ℝ) ^ 2) := by positivity
    rw [abs_of_nonneg h0]
    exact (mul_le_mul h1 (q0_le_inv k (by omega)) hq0pos.le (by norm_num)).trans (by ring_nf; exact le_rfl)
  have hT := T_ge_bound (3 * k) (by omega)
  have hT_ge : 1 / (6 * Real.sqrt (k : ℝ)) ≤ T (3 * k) := by
    have hsq3 : Real.sqrt ((3 * k : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have hsq : (Real.sqrt ((3 * k : ℕ) : ℝ)) ^ 2 ≤ (2 * Real.sqrt (k : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hkpos.le]; push_cast; linarith
      exact le_of_sq_le_sq hsq (by positivity)
    have h3k_pos : (0 : ℝ) < Real.sqrt ((3 * k : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 3 * k))
    calc 1 / (6 * Real.sqrt (k : ℝ)) = (1 / 3 : ℝ) / (2 * Real.sqrt (k : ℝ)) := by ring
      _ ≤ (1 / 3 : ℝ) / Real.sqrt ((3 * k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) h3k_pos hsq3
      _ ≤ T (3 * k) := hT
  have hU : |U (3 * k)| ≤ 100 * (C : ℝ) ^ 4 / (k : ℝ) + 224 / ((C : ℝ) ^ 3 * Real.sqrt (k : ℝ)) + 1 / (k : ℝ) := by
    have hU1 : |U (3 * k)| ≤ |D (3 * k)| + |A (3 * k)| := abs_sub _ _
    have hM_up : 100 * (M : ℝ) ^ 4 / (k : ℝ) ^ 3 ≤ 100 * (C : ℝ) ^ 4 / (k : ℝ) := by
      have hM4' : (M : ℝ) ^ 4 ≤ (C : ℝ) ^ 4 * (k : ℝ) ^ 2 := by
        have hMle : (M : ℝ) ≤ (C : ℝ) * Real.sqrt (k : ℝ) := by dsimp [M]; push_cast; gcongr
        have hp := pow_le_pow_left₀ (by positivity) hMle 4
        rw [mul_pow, show (Real.sqrt (k : ℝ)) ^ 4 = ((Real.sqrt (k : ℝ)) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hkpos.le] at hp
        exact hp
      calc 100 * (M : ℝ) ^ 4 / (k : ℝ) ^ 3 ≤ 100 * ((C : ℝ) ^ 4 * (k : ℝ) ^ 2) / (k : ℝ) ^ 3 := by gcongr
        _ = 100 * (C : ℝ) ^ 4 / (k : ℝ) := by field_simp
    have hM_lo : 28 * (k : ℝ) / (M : ℝ) ^ 3 ≤ 224 / ((C : ℝ) ^ 3 * Real.sqrt (k : ℝ)) := by
      have hMge : ((C : ℝ) * Real.sqrt (k : ℝ) / 2) ^ 3 ≤ (M : ℝ) ^ 3 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 3
        dsimp [M]; push_cast; linarith [mul_le_mul_of_nonneg_left hs_ge (Nat.cast_nonneg C)]
      have hpow : ((C : ℝ) * Real.sqrt (k : ℝ) / 2) ^ 3 = (C : ℝ) ^ 3 * (k : ℝ) * Real.sqrt (k : ℝ) / 8 := by
        rw [div_pow, mul_pow, show Real.sqrt (k : ℝ) ^ 3 = Real.sqrt (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) by ring,
            Real.sq_sqrt hkpos.le]; ring
      rw [hpow] at hMge
      calc 28 * (k : ℝ) / (M : ℝ) ^ 3 ≤ 28 * (k : ℝ) / ((C : ℝ) ^ 3 * (k : ℝ) * Real.sqrt (k : ℝ) / 8) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hMge
        _ = 224 / ((C : ℝ) ^ 3 * Real.sqrt (k : ℝ)) := by field_simp; ring
    linarith
  have hTpos := T_pos (3 * k) (by omega)
  rw [abs_div, abs_of_pos hTpos]
  have hdiv : |U (3 * k)| / T (3 * k) ≤ 6 * Real.sqrt (k : ℝ) * |U (3 * k)| := by
    calc |U (3 * k)| / T (3 * k) ≤ |U (3 * k)| / (1 / (6 * Real.sqrt (k : ℝ))) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hT_ge
      _ = 6 * Real.sqrt (k : ℝ) * |U (3 * k)| := by field_simp
  have hmul : 6 * Real.sqrt (k : ℝ) * |U (3 * k)| ≤
      (600 * (C : ℝ) ^ 4 + 6) / Real.sqrt (k : ℝ) + 1344 / (C : ℝ) ^ 3 := by
    have h1 := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 6 * Real.sqrt (k : ℝ))
    have h2 : 6 * Real.sqrt (k : ℝ) * (100 * (C : ℝ) ^ 4 / (k : ℝ) + 224 / ((C : ℝ) ^ 3 * Real.sqrt (k : ℝ)) + 1 / (k : ℝ)) =
        (600 * (C : ℝ) ^ 4 + 6) / Real.sqrt (k : ℝ) + 1344 / (C : ℝ) ^ 3 := by
      have hspos : Real.sqrt (k : ℝ) ≠ 0 := by positivity
      have hratio : Real.sqrt (k : ℝ) / (k : ℝ) = 1 / Real.sqrt (k : ℝ) := by
        rw [div_eq_div_iff hkpos.ne' hspos, one_mul, Real.mul_self_sqrt hkpos.le]
      calc 6 * Real.sqrt (k : ℝ) * (100 * (C : ℝ) ^ 4 / (k : ℝ) + 224 / ((C : ℝ) ^ 3 * Real.sqrt (k : ℝ)) + 1 / (k : ℝ))
          = (600 * (C : ℝ) ^ 4 + 6) * (Real.sqrt (k : ℝ) / (k : ℝ)) + 1344 / (C : ℝ) ^ 3 := by
              field_simp; ring
        _ = (600 * (C : ℝ) ^ 4 + 6) * (1 / Real.sqrt (k : ℝ)) + 1344 / (C : ℝ) ^ 3 := by rw [hratio]
        _ = (600 * (C : ℝ) ^ 4 + 6) / Real.sqrt (k : ℝ) + 1344 / (C : ℝ) ^ 3 := by ring
    linarith
  have hterm1 : (600 * (C : ℝ) ^ 4 + 6) / Real.sqrt (k : ℝ) < ε / 2 := by
    have hsq_lt : ((2400 * (C : ℝ) ^ 4 + 24) / ε) ^ 2 < (k : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hK0 hkK0)
    have hrt : (2400 * (C : ℝ) ^ 4 + 24) / ε < Real.sqrt (k : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2400 * (C : ℝ) ^ 4 + 24) / ε)]
      exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
    have hCpos : (0 : ℝ) < Real.sqrt (k : ℝ) := by positivity
    rw [div_lt_iff₀ hCpos]
    have hlt := (div_lt_iff₀ hε).mp hrt
    have : (0 : ℝ) ≤ (C : ℝ) ^ 4 := by positivity
    linarith
  have hterm2 : 1344 / (C : ℝ) ^ 3 < ε / 2 := by
    have hC1 : (4 : ℝ) ≤ C := by exact_mod_cast hC4
    have h1 : 1344 / (C : ℝ) ^ 3 ≤ 600 / (C : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 600 / (C : ℝ) = (1200 / (C : ℝ)) / 2 := by ring
    linarith
  linarith

lemma U_cubic_bound : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 10 ≤ m → |U m| ≤ C / (m : ℝ) ^ 3 := by
  obtain ⟨CU, hCUpos, hdiff⟩ := U_div_T_diff_bound
  refine ⟨CU, hCUpos, fun m hm => ?_⟩
  have hlim : Tendsto (fun k : ℕ => |U (3 * k) / T (3 * k) - U m / T m|) atTop (𝓝 |0 - U m / T m|) :=
    (tendsto_U_div_T_three_mul.sub tendsto_const_nhds).abs
  have hle : |0 - U m / T m| ≤ CU / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop m] with k hk
    exact hdiff m (3 * k) hm (by omega)
  rw [zero_sub, abs_neg, abs_div, abs_of_pos (T_pos m (by omega))] at hle
  have hTpos := T_pos m (by omega)
  have hTle := T_le_bound m (by omega)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 1 ≤ m)
  have hTle' : T m ≤ 1 / Real.sqrt (m : ℝ) :=
    hTle.trans (one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith)))
  have h1 : |U m| ≤ (CU / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ))) * T m := (div_le_iff₀ hTpos).mp hle
  calc |U m| ≤ (CU / ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ))) * (1 / Real.sqrt (m : ℝ)) :=
        h1.trans (by gcongr)
    _ = CU / ((m : ℝ) ^ 2 * (Real.sqrt (m : ℝ) ^ 2)) := by ring
    _ = CU / (m : ℝ) ^ 3 := by rw [Real.sq_sqrt hmpos.le]; ring

-- ============================================================================
-- Section 5: Exact 2D-to-1D algebraic reduction of adjacentMoment
-- ============================================================================

noncomputable def myAdj (l : ℕ) : ℝ :=
  (∑ x ∈ Finset.range (l + 1),
      ∑ y ∈ Finset.range (l - x + 1),
        let z := l - x - y
        (l.choose x : ℝ) * ((l - x).choose y : ℝ) * |(y : ℝ) - x| * |(z : ℝ) - y|) / 3 ^ l

noncomputable def mySR (l : ℕ) : ℝ :=
  let leading := 2 * Real.sqrt 3 / (3 * Real.pi) + 1 / 9
  let firstCorrection := -(2 * Real.sqrt 3) / (9 * Real.pi)
  (l : ℝ) * (myAdj l - leading * l - firstCorrection)

def simplex (l : ℕ) : Finset (ℕ × ℕ) :=
  (range (l + 1) ×ˢ range (l + 1)).filter (fun p => p.1 + p.2 ≤ l)

lemma mem_simplex {l : ℕ} {p : ℕ × ℕ} : p ∈ simplex l ↔ p.1 + p.2 ≤ l := by
  simp only [simplex, mem_filter, mem_product, mem_range]
  omega

lemma triP_comm12 (a b c : ℕ) : triP a b c = triP b a c := by
  unfold triP
  have h : a + b + c = b + a + c := by omega
  rw [h]; ring

lemma triP_comm13 (a b c : ℕ) : triP a b c = triP c b a := by
  unfold triP
  have h : a + b + c = c + b + a := by omega
  rw [h]; ring

lemma triP_comm23 (a b c : ℕ) : triP a b c = triP a c b := by
  unfold triP
  have h : a + b + c = a + c + b := by omega
  rw [h]; ring

lemma choose_mul_choose_eq_triP {l x y : ℕ} (h : x + y ≤ l) :
    ((l.choose x : ℝ) * ((l - x).choose y : ℝ)) / (3 : ℝ) ^ l = triP x y (l - x - y) := by
  unfold triP
  have hsum : x + y + (l - x - y) = l := by omega
  rw [hsum]
  have hc1 : (l.choose x : ℝ) * (x.factorial : ℝ) * ((l - x).factorial : ℝ) = (l.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : x ≤ l)
  have hc2 : ((l - x).choose y : ℝ) * (y.factorial : ℝ) * ((l - x - y).factorial : ℝ) = ((l - x).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : y ≤ l - x)
  have h1 : (x.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (y.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((l - x - y).factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((l - x).factorial : ℝ) ≠ 0 := by positivity
  have h5 : (3 : ℝ) ^ l ≠ 0 := by positivity
  rw [div_eq_div_iff h5 (by positivity)]
  have hprod : (l.choose x : ℝ) * ((l - x).choose y : ℝ) *
      ((x.factorial : ℝ) * (y.factorial : ℝ) * ((l - x - y).factorial : ℝ)) = (l.factorial : ℝ) := by
    calc (l.choose x : ℝ) * ((l - x).choose y : ℝ) *
          ((x.factorial : ℝ) * (y.factorial : ℝ) * ((l - x - y).factorial : ℝ))
        = (l.choose x : ℝ) * (x.factorial : ℝ) *
            (((l - x).choose y : ℝ) * (y.factorial : ℝ) * ((l - x - y).factorial : ℝ)) := by ring
      _ = (l.choose x : ℝ) * (x.factorial : ℝ) * ((l - x).factorial : ℝ) := by rw [hc2]
      _ = (l.factorial : ℝ) := hc1
  linear_combination (3 : ℝ) ^ l * hprod

lemma sum_simplex_eq_nested (l : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex l, f p.1 p.2 = ∑ x ∈ range (l + 1), ∑ y ∈ range (l - x + 1), f x y := by
  unfold simplex
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hx
  have hsub : ∑ y ∈ range (l + 1), (if x + y ≤ l then f x y else 0) =
      ∑ y ∈ range (l - x + 1), (if x + y ≤ l then f x y else 0) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro y _ hy
    rw [Finset.mem_range] at hy
    rw [if_neg (by omega)]
  rw [hsub]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_range] at hy
  rw [if_pos (by omega)]

lemma myAdj_eq_simplex (l : ℕ) :
    myAdj l = ∑ p ∈ simplex l,
      triP p.1 p.2 (l - p.1 - p.2) * |(p.2 : ℝ) - p.1| * |((l - p.1 - p.2 : ℕ) : ℝ) - p.2| := by
  unfold myAdj
  rw [Finset.sum_div,
      sum_simplex_eq_nested l (fun x y => triP x y (l - x - y) * |(y : ℝ) - x| * |((l - x - y : ℕ) : ℝ) - y|)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hx
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.mem_range] at hy
  have hxy : x + y ≤ l := by omega
  have h := choose_mul_choose_eq_triP hxy
  rw [← h]
  ring

lemma sum_simplex_triP (l : ℕ) :
    ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) = 1 := by
  rw [sum_simplex_eq_nested l (fun x y => triP x y (l - x - y))]
  have h1 : (∑ x ∈ range (l + 1), ∑ y ∈ range (l - x + 1), triP x y (l - x - y)) =
      (∑ x ∈ range (l + 1), (l.choose x : ℝ) * (∑ y ∈ range (l - x + 1), ((l - x).choose y : ℝ))) / (3 : ℝ) ^ l := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_range] at hy
    exact (choose_mul_choose_eq_triP (by omega)).symm
  rw [h1]
  have hinner : ∀ x ∈ range (l + 1),
      (∑ y ∈ range (l - x + 1), ((l - x).choose y : ℝ)) = (2 : ℝ) ^ (l - x) := by
    intro x _
    have hp := add_pow (1 : ℝ) (1 : ℝ) (l - x)
    norm_num at hp
    simpa [one_pow, one_mul] using hp.symm
  have houter : (∑ x ∈ range (l + 1), (l.choose x : ℝ) * (2 : ℝ) ^ (l - x)) = (3 : ℝ) ^ l := by
    have hp := add_pow (1 : ℝ) (2 : ℝ) l
    norm_num at hp
    rw [hp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [mul_comm]
  rw [Finset.sum_congr rfl (fun x hx => by rw [hinner x hx]), houter]
  have h3 : (3 : ℝ) ^ l ≠ 0 := by positivity
  exact div_self h3

lemma sum_simplex_swapXY (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex l, f p.1 p.2 (l - p.1 - p.2) =
      ∑ p ∈ simplex l, f p.2 p.1 (l - p.1 - p.2) := by
  refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_simplex] at hp ⊢; omega
  · intro p1 _ p2 _ h; ext <;> simp_all
  · intro q hq; rw [mem_simplex] at hq
    exact ⟨(q.2, q.1), mem_simplex.mpr (by omega), rfl⟩
  · intro p _; congr 1; omega

lemma sum_simplex_swapXZ (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex l, f p.1 p.2 (l - p.1 - p.2) =
      ∑ p ∈ simplex l, f (l - p.1 - p.2) p.2 p.1 := by
  refine Finset.sum_bij (fun p _ => (l - p.1 - p.2, p.2)) ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_simplex] at hp ⊢; omega
  · intro p1 hp1 p2 hp2 h
    rw [mem_simplex] at hp1 hp2
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    ext <;> omega
  · intro q hq; rw [mem_simplex] at hq
    refine ⟨(l - q.1 - q.2, q.2), mem_simplex.mpr (by omega), ?_⟩
    ext <;> dsimp <;> omega
  · intro p hp; rw [mem_simplex] at hp
    have h : l - (l - p.1 - p.2) - p.2 = p.1 := by omega
    rw [h]

lemma sum_simplex_swapYZ (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex l, f p.1 p.2 (l - p.1 - p.2) =
      ∑ p ∈ simplex l, f p.1 (l - p.1 - p.2) p.2 := by
  refine Finset.sum_bij (fun p _ => (p.1, l - p.1 - p.2)) ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_simplex] at hp ⊢; omega
  · intro p1 hp1 p2 hp2 h
    rw [mem_simplex] at hp1 hp2
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    ext <;> omega
  · intro q hq; rw [mem_simplex] at hq
    refine ⟨(q.1, l - q.1 - q.2), mem_simplex.mpr (by omega), ?_⟩
    ext <;> dsimp <;> omega
  · intro p hp; rw [mem_simplex] at hp
    have h : l - p.1 - (l - p.1 - p.2) = p.2 := by omega
    rw [h]

lemma mul_succ_triP (a b c : ℕ) :
    ((a + 1 : ℕ) : ℝ) * triP (a + 1) b c =
      ((((a + b + c : ℕ) : ℝ) + 1) / 3) * triP a b c := by
  unfold triP
  have ha : (a + 1) + b + c = (a + b + c) + 1 := by omega
  rw [ha, Nat.factorial_succ (a + b + c), Nat.factorial_succ a, pow_succ]
  have h1 : (a.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (b.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (c.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (3 : ℝ) ^ (a + b + c) ≠ 0 := by positivity
  push_cast
  field_simp

lemma sum_simplex_mul_x (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex (l + 1),
      (p.1 : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f p.1 p.2 (l + 1 - p.1 - p.2) =
      (((l : ℝ) + 1) / 3) *
        ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * f (p.1 + 1) p.2 (l - p.1 - p.2) := by
  rw [Finset.mul_sum]
  have hfilt : (∑ p ∈ simplex (l + 1),
      (p.1 : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f p.1 p.2 (l + 1 - p.1 - p.2)) =
      ∑ p ∈ (simplex (l + 1)).filter (fun p => 0 < p.1),
        (p.1 : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f p.1 p.2 (l + 1 - p.1 - p.2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro p hp hnot
    simp only [mem_filter, not_and, not_lt, Nat.le_zero] at hnot
    rw [hnot hp]; simp
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun p _ => (p.1 + 1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp; rw [mem_simplex] at hp; simp [mem_simplex]; omega
  · intro p1 _ p2 _ h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    ext <;> omega
  · intro q hq
    simp only [mem_filter, mem_simplex] at hq
    refine ⟨(q.1 - 1, q.2), mem_simplex.mpr (by omega), ?_⟩
    ext <;> dsimp <;> omega
  · intro p hp
    rw [mem_simplex] at hp
    have hsub : l + 1 - (p.1 + 1) - p.2 = l - p.1 - p.2 := by omega
    have htot : p.1 + p.2 + (l - p.1 - p.2) = l := by omega
    rw [hsub]
    have hm := mul_succ_triP p.1 p.2 (l - p.1 - p.2)
    rw [htot] at hm
    calc (((l : ℝ) + 1) / 3) * (triP p.1 p.2 (l - p.1 - p.2) * f (p.1 + 1) p.2 (l - p.1 - p.2))
        = ((((l : ℝ) + 1) / 3) * triP p.1 p.2 (l - p.1 - p.2)) * f (p.1 + 1) p.2 (l - p.1 - p.2) := by ring
      _ = ((p.1 + 1 : ℕ) : ℝ) * triP (p.1 + 1) p.2 (l - p.1 - p.2) * f (p.1 + 1) p.2 (l - p.1 - p.2) := by rw [← hm]

lemma sum_simplex_mul_y (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex (l + 1),
      (p.2 : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f p.1 p.2 (l + 1 - p.1 - p.2) =
      (((l : ℝ) + 1) / 3) *
        ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * f p.1 (p.2 + 1) (l - p.1 - p.2) := by
  have h1 := sum_simplex_swapXY (l + 1) (fun a b c => (b : ℝ) * triP a b c * f a b c)
  have h2 := sum_simplex_swapXY l (fun a b c => triP a b c * f a (b + 1) c)
  rw [h1, h2]
  have h3 := sum_simplex_mul_x l (fun a b c => f b a c)
  have hL : (∑ p ∈ simplex (l + 1), (p.1 : ℝ) * triP p.2 p.1 (l + 1 - p.1 - p.2) * f p.2 p.1 (l + 1 - p.1 - p.2)) =
      ∑ p ∈ simplex (l + 1), (p.1 : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f p.2 p.1 (l + 1 - p.1 - p.2) := by
    refine Finset.sum_congr rfl fun p _ => by rw [triP_comm12]
  have hR : (∑ p ∈ simplex l, triP p.2 p.1 (l - p.1 - p.2) * f p.2 (p.1 + 1) (l - p.1 - p.2)) =
      ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * f p.2 (p.1 + 1) (l - p.1 - p.2) := by
    refine Finset.sum_congr rfl fun p _ => by rw [triP_comm12]
  rw [hL, hR]; exact h3

lemma sum_simplex_mul_z (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ simplex (l + 1),
      ((l + 1 - p.1 - p.2 : ℕ) : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f p.1 p.2 (l + 1 - p.1 - p.2) =
      (((l : ℝ) + 1) / 3) *
        ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * f p.1 p.2 (l - p.1 - p.2 + 1) := by
  have h1 := sum_simplex_swapXZ (l + 1) (fun a b c => (c : ℝ) * triP a b c * f a b c)
  have h2 := sum_simplex_swapXZ l (fun a b c => triP a b c * f a b (c + 1))
  rw [h1, h2]
  have h3 := sum_simplex_mul_x l (fun a b c => f c b a)
  have hL : (∑ p ∈ simplex (l + 1), (p.1 : ℝ) * triP (l + 1 - p.1 - p.2) p.2 p.1 * f (l + 1 - p.1 - p.2) p.2 p.1) =
      ∑ p ∈ simplex (l + 1), (p.1 : ℝ) * triP p.1 p.2 (l + 1 - p.1 - p.2) * f (l + 1 - p.1 - p.2) p.2 p.1 := by
    refine Finset.sum_congr rfl fun p _ => by rw [triP_comm13]
  have hR : (∑ p ∈ simplex l, triP (l - p.1 - p.2) p.2 p.1 * f (l - p.1 - p.2) p.2 (p.1 + 1)) =
      ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * f (l - p.1 - p.2) p.2 (p.1 + 1) := by
    refine Finset.sum_congr rfl fun p _ => by rw [triP_comm13]
  rw [hL, hR]; exact h3

lemma sum_simplex_signed_moment (l : ℕ) :
    ∑ p ∈ simplex l,
      triP p.1 p.2 (l - p.1 - p.2) * (-(((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2))) =
      (l : ℝ) / 3 := by
  have hyz : (∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) * ((l - p.1 - p.2 : ℕ) : ℝ))) =
      ∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * ((p.1 : ℝ) * ((l - p.1 - p.2 : ℕ) : ℝ)) := by
    rw [sum_simplex_swapXY l (fun a b c => triP a b c * ((b : ℝ) * (c : ℝ)))]
    refine Finset.sum_congr rfl fun p _ => by rw [triP_comm12]
  have hrew : (∑ p ∈ simplex l,
      triP p.1 p.2 (l - p.1 - p.2) * (-(((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2)))) =
      ∑ p ∈ simplex l, (p.2 : ℝ) * triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) - p.1) := by
    have hsplit : (∑ p ∈ simplex l,
        triP p.1 p.2 (l - p.1 - p.2) * (-(((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2)))) =
        (∑ p ∈ simplex l, (p.2 : ℝ) * triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) - p.1)) -
        (∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) * ((l - p.1 - p.2 : ℕ) : ℝ))) +
        (∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * ((p.1 : ℝ) * ((l - p.1 - p.2 : ℕ) : ℝ))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith
  rw [hrew]
  cases l with
  | zero =>
    have h0 : simplex 0 = {(0, 0)} := by decide
    rw [h0]; simp
  | succ m =>
    rw [sum_simplex_mul_y m (fun a b _ => (b : ℝ) - (a : ℝ))]
    have hxy0 : (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * ((p.2 : ℝ) - p.1)) = 0 := by
      have hsw := sum_simplex_swapXY m (fun a b c => triP a b c * ((b : ℝ) - (a : ℝ)))
      have hneg : (∑ p ∈ simplex m, triP p.2 p.1 (m - p.1 - p.2) * ((p.1 : ℝ) - p.2)) =
          -(∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * ((p.2 : ℝ) - p.1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => by rw [triP_comm12]; ring
      linarith
    have hsum1 : (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (((p.2 + 1 : ℕ) : ℝ) - p.1)) = 1 := by
      have hsp : (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (((p.2 + 1 : ℕ) : ℝ) - p.1)) =
          (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2)) +
          (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * ((p.2 : ℝ) - p.1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by push_cast; ring
      rw [hsp, sum_simplex_triP m, hxy0, add_zero]
    rw [hsum1, mul_one]; push_cast; ring

noncomputable def Sord (l : ℕ) : ℝ :=
  ∑ p ∈ simplex l,
    if p.1 < p.2 ∧ p.2 < l - p.1 - p.2 then
      triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2)
    else 0

lemma myAdj_eq_four_Sord_add (l : ℕ) :
    myAdj l = 4 * Sord l + (l : ℝ) / 3 := by
  rw [myAdj_eq_simplex]
  have hpt : ∀ a b c : ℕ,
      triP a b c * |(b : ℝ) - a| * |(c : ℝ) - b| =
        triP a b c * (-(((b : ℝ) - a) * ((c : ℝ) - b))) +
        2 * (if a < b ∧ b < c then triP a b c * ((b : ℝ) - a) * ((c : ℝ) - b) else 0) +
        2 * (if c < b ∧ b < a then triP a b c * ((b : ℝ) - a) * ((c : ℝ) - b) else 0) := by
    intro a b c
    have hmul : |(b : ℝ) - a| * |(c : ℝ) - b| = |((b : ℝ) - a) * ((c : ℝ) - b)| := (abs_mul _ _).symm
    rw [mul_assoc, hmul]
    by_cases h1 : a < b ∧ b < c
    · rw [if_pos h1, if_neg (by omega)]
      have hba : (0 : ℝ) < (b : ℝ) - a := by
        have hlt : (a : ℝ) < b := by exact_mod_cast h1.1
        linarith
      have hcb : (0 : ℝ) < (c : ℝ) - b := by
        have hlt : (b : ℝ) < c := by exact_mod_cast h1.2
        linarith
      have hp : 0 < ((b : ℝ) - a) * ((c : ℝ) - b) := mul_pos hba hcb
      rw [abs_of_pos hp]; ring
    · by_cases h2 : c < b ∧ b < a
      · rw [if_neg h1, if_pos h2]
        have hba : (b : ℝ) - a < 0 := by
          have hlt : (b : ℝ) < a := by exact_mod_cast h2.2
          linarith
        have hcb : (c : ℝ) - b < 0 := by
          have hlt : (c : ℝ) < b := by exact_mod_cast h2.1
          linarith
        have hp : 0 < ((b : ℝ) - a) * ((c : ℝ) - b) := mul_pos_of_neg_of_neg hba hcb
        rw [abs_of_pos hp]; ring
      · rw [if_neg h1, if_neg h2]
        have hnp : ((b : ℝ) - a) * ((c : ℝ) - b) ≤ 0 := by
          rcases lt_trichotomy a b with hab | hab | hab
          · have hbc : c ≤ b := by omega
            have h1' : (a : ℝ) < b := by exact_mod_cast hab
            have h2' : (c : ℝ) ≤ b := by exact_mod_cast hbc
            nlinarith
          · subst hab; simp
          · have hbc : b ≤ c := by omega
            have h1' : (b : ℝ) < a := by exact_mod_cast hab
            have h2' : (b : ℝ) ≤ c := by exact_mod_cast hbc
            nlinarith
        rw [abs_of_nonpos hnp]; ring
  have hsum : (∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * |(p.2 : ℝ) - p.1| * |((l - p.1 - p.2 : ℕ) : ℝ) - p.2|) =
      (∑ p ∈ simplex l, triP p.1 p.2 (l - p.1 - p.2) * (-(((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2)))) +
      2 * Sord l +
      2 * (∑ p ∈ simplex l,
        if l - p.1 - p.2 < p.2 ∧ p.2 < p.1 then
          triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2)
        else 0) := by
    unfold Sord
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hpt p.1 p.2 (l - p.1 - p.2)
  have hrev : (∑ p ∈ simplex l,
      if l - p.1 - p.2 < p.2 ∧ p.2 < p.1 then
        triP p.1 p.2 (l - p.1 - p.2) * ((p.2 : ℝ) - p.1) * (((l - p.1 - p.2 : ℕ) : ℝ) - p.2)
      else 0) = Sord l := by
    rw [sum_simplex_swapXZ l (fun a b c => if c < b ∧ b < a then triP a b c * ((b : ℝ) - a) * ((c : ℝ) - b) else 0)]
    unfold Sord
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> try rw [triP_comm13]
    · ring
    · rfl
  rw [hsum, sum_simplex_signed_moment l, hrev]; ring

noncomputable def w2 (a b c : ℕ) : ℝ :=
  (if a < b + 1 ∧ b + 1 < c + 1 then (1 : ℝ) else 0) +
  (if a + 1 < b + 1 ∧ b + 1 < c then 1 else 0) -
  (if a + 1 < b ∧ b < c + 1 then 1 else 0) -
  (if a < b + 2 ∧ b + 2 < c then 1 else 0)

noncomputable def A2 (m : ℕ) : ℝ :=
  ∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * w2 p.1 p.2 (m - p.1 - p.2)

noncomputable def A1 (n : ℕ) : ℝ :=
  ∑ p ∈ simplex n,
    if p.1 < p.2 + 1 ∧ p.2 + 1 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0

lemma Sord_double_shift (m : ℕ) :
    Sord (m + 2) =
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) * A2 m - (((m : ℝ) + 2) / 3) * A1 (m + 1) := by
  have hyz : (∑ p ∈ simplex (m + 2),
      (p.2 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (((m + 2 - p.1 - p.2 : ℕ) : ℝ) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) =
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
        ∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 < p.2 + 1 ∧ p.2 + 1 < (m - p.1 - p.2) + 1 then (1 : ℝ) else 0) := by
    rw [sum_simplex_mul_y (m + 1) (fun a b c => (c : ℝ) * (if a < b ∧ b < c then (1 : ℝ) else 0))]
    have h1 : (∑ p ∈ simplex (m + 1), triP p.1 p.2 (m + 1 - p.1 - p.2) *
        (((m + 1 - p.1 - p.2 : ℕ) : ℝ) * (if p.1 < p.2 + 1 ∧ p.2 + 1 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0))) =
        ∑ p ∈ simplex (m + 1), ((m + 1 - p.1 - p.2 : ℕ) : ℝ) * triP p.1 p.2 (m + 1 - p.1 - p.2) *
          (if p.1 < p.2 + 1 ∧ p.2 + 1 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, sum_simplex_mul_z m (fun a b c => if a < b + 1 ∧ b + 1 < c then (1 : ℝ) else 0)]
    push_cast; ring
  have hxy : (∑ p ∈ simplex (m + 2),
      (p.1 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        ((p.2 : ℝ) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) =
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
        ∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 + 1 < p.2 + 1 ∧ p.2 + 1 < m - p.1 - p.2 then (1 : ℝ) else 0) := by
    rw [sum_simplex_mul_x (m + 1) (fun a b c => (b : ℝ) * (if a < b ∧ b < c then (1 : ℝ) else 0))]
    have h1 : (∑ p ∈ simplex (m + 1), triP p.1 p.2 (m + 1 - p.1 - p.2) *
        ((p.2 : ℝ) * (if p.1 + 1 < p.2 ∧ p.2 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0))) =
        ∑ p ∈ simplex (m + 1), (p.2 : ℝ) * triP p.1 p.2 (m + 1 - p.1 - p.2) *
          (if p.1 + 1 < p.2 ∧ p.2 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, sum_simplex_mul_y m (fun a b c => if a + 1 < b ∧ b < c then (1 : ℝ) else 0)]
    push_cast; ring
  have hxz : (∑ p ∈ simplex (m + 2),
      (p.1 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (((m + 2 - p.1 - p.2 : ℕ) : ℝ) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) =
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
        ∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 + 1 < p.2 ∧ p.2 < (m - p.1 - p.2) + 1 then (1 : ℝ) else 0) := by
    rw [sum_simplex_mul_x (m + 1) (fun a b c => (c : ℝ) * (if a < b ∧ b < c then (1 : ℝ) else 0))]
    have h1 : (∑ p ∈ simplex (m + 1), triP p.1 p.2 (m + 1 - p.1 - p.2) *
        (((m + 1 - p.1 - p.2 : ℕ) : ℝ) * (if p.1 + 1 < p.2 ∧ p.2 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0))) =
        ∑ p ∈ simplex (m + 1), ((m + 1 - p.1 - p.2 : ℕ) : ℝ) * triP p.1 p.2 (m + 1 - p.1 - p.2) *
          (if p.1 + 1 < p.2 ∧ p.2 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, sum_simplex_mul_z m (fun a b c => if a + 1 < b ∧ b < c then (1 : ℝ) else 0)]
    push_cast; ring
  have hyy : (∑ p ∈ simplex (m + 2),
      (p.2 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (((p.2 : ℝ) - 1) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) =
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
        ∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 < p.2 + 2 ∧ p.2 + 2 < m - p.1 - p.2 then (1 : ℝ) else 0) := by
    rw [sum_simplex_mul_y (m + 1) (fun a b c => ((b : ℝ) - 1) * (if a < b ∧ b < c then (1 : ℝ) else 0))]
    have h1 : (∑ p ∈ simplex (m + 1), triP p.1 p.2 (m + 1 - p.1 - p.2) *
        ((((p.2 + 1 : ℕ) : ℝ) - 1) * (if p.1 < p.2 + 1 ∧ p.2 + 1 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0))) =
        ∑ p ∈ simplex (m + 1), (p.2 : ℝ) * triP p.1 p.2 (m + 1 - p.1 - p.2) *
          (if p.1 < p.2 + 1 ∧ p.2 + 1 < m + 1 - p.1 - p.2 then (1 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun p _ => by push_cast; ring
    rw [h1, sum_simplex_mul_y m (fun a b c => if a < b + 1 ∧ b + 1 < c then (1 : ℝ) else 0)]
    push_cast; ring
  have hy1 : (∑ p ∈ simplex (m + 2),
      (p.2 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0)) =
      (((m : ℝ) + 2) / 3) * A1 (m + 1) := by
    rw [sum_simplex_mul_y (m + 1) (fun a b c => if a < b ∧ b < c then (1 : ℝ) else 0)]
    unfold A1
    push_cast
    rw [show ((m : ℝ) + 1 + 1) / 3 = ((m : ℝ) + 2) / 3 by ring]
    congr 1
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  have hSord : Sord (m + 2) =
      (∑ p ∈ simplex (m + 2), (p.2 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (((m + 2 - p.1 - p.2 : ℕ) : ℝ) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) +
      (∑ p ∈ simplex (m + 2), (p.1 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        ((p.2 : ℝ) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) -
      (∑ p ∈ simplex (m + 2), (p.1 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (((m + 2 - p.1 - p.2 : ℕ) : ℝ) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) -
      (∑ p ∈ simplex (m + 2), (p.2 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (((p.2 : ℝ) - 1) * (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0))) -
      (∑ p ∈ simplex (m + 2), (p.2 : ℝ) * triP p.1 p.2 (m + 2 - p.1 - p.2) *
        (if p.1 < p.2 ∧ p.2 < m + 2 - p.1 - p.2 then (1 : ℝ) else 0)) := by
    unfold Sord
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
  rw [hSord, hyz, hxy, hxz, hyy, hy1]
  unfold A2 w2
  have hA2 : (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) *
      ((if p.1 < p.2 + 1 ∧ p.2 + 1 < m - p.1 - p.2 + 1 then (1 : ℝ) else 0) +
       (if p.1 + 1 < p.2 + 1 ∧ p.2 + 1 < m - p.1 - p.2 then 1 else 0) -
       (if p.1 + 1 < p.2 ∧ p.2 < m - p.1 - p.2 + 1 then 1 else 0) -
       (if p.1 < p.2 + 2 ∧ p.2 + 2 < m - p.1 - p.2 then 1 else 0))) =
      (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 < p.2 + 1 ∧ p.2 + 1 < m - p.1 - p.2 + 1 then (1 : ℝ) else 0)) +
      (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 + 1 < p.2 + 1 ∧ p.2 + 1 < m - p.1 - p.2 then (1 : ℝ) else 0)) -
      (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 + 1 < p.2 ∧ p.2 < m - p.1 - p.2 + 1 then (1 : ℝ) else 0)) -
      (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * (if p.1 < p.2 + 2 ∧ p.2 + 2 < m - p.1 - p.2 then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hA2]; ring

lemma simplex_partition (n : ℕ) :
    6 * (∑ p ∈ simplex n, if p.1 < p.2 ∧ p.2 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
    3 * (∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
    3 * (∑ p ∈ simplex n, if p.1 < p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
    (∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = 1 := by
  set Slt := ∑ p ∈ simplex n, if p.1 < p.2 ∧ p.2 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0
  set Se1 := ∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0
  set Se2 := ∑ p ∈ simplex n, if p.1 < p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0
  set Se3 := ∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0
  have hlt_bac : (∑ p ∈ simplex n, if p.2 < p.1 ∧ p.1 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Slt := by
    rw [sum_simplex_swapXY n (fun a b c => if b < a ∧ a < c then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm12] | rfl
  have hlt_acb : (∑ p ∈ simplex n, if p.1 < n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Slt := by
    rw [sum_simplex_swapYZ n (fun a b c => if a < c ∧ c < b then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm23] | rfl
  have hlt_cba : (∑ p ∈ simplex n, if n - p.1 - p.2 < p.2 ∧ p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Slt := by
    rw [sum_simplex_swapXZ n (fun a b c => if c < b ∧ b < a then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm13] | rfl
  have hlt_bca : (∑ p ∈ simplex n, if p.2 < n - p.1 - p.2 ∧ n - p.1 - p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Slt := by
    rw [sum_simplex_swapXY n (fun a b c => if b < c ∧ c < a then triP a b c else 0)]
    have h1 : (∑ p ∈ simplex n, if p.1 < n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 then triP p.2 p.1 (n - p.1 - p.2) else 0) =
        ∑ p ∈ simplex n, if p.1 < n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0 := by
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm12] | rfl
    rw [h1, hlt_acb]
  have hlt_cab : (∑ p ∈ simplex n, if n - p.1 - p.2 < p.1 ∧ p.1 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Slt := by
    rw [sum_simplex_swapXY n (fun a b c => if c < a ∧ a < b then triP a b c else 0)]
    have h1 : (∑ p ∈ simplex n, if n - p.1 - p.2 < p.2 ∧ p.2 < p.1 then triP p.2 p.1 (n - p.1 - p.2) else 0) =
        ∑ p ∈ simplex n, if n - p.1 - p.2 < p.2 ∧ p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0 := by
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm12] | rfl
    rw [h1, hlt_cba]
  have he1_ac : (∑ p ∈ simplex n, if p.1 = n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Se1 := by
    rw [sum_simplex_swapYZ n (fun a b c => if a = c ∧ c < b then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm23] | rfl
  have he1_bc : (∑ p ∈ simplex n, if p.2 = n - p.1 - p.2 ∧ n - p.1 - p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Se1 := by
    rw [sum_simplex_swapXZ n (fun a b c => if b = c ∧ c < a then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by
      split_ifs with h1 h2
      · rw [triP_comm13]
      · omega
      · omega
      · rfl
  have he2_ac : (∑ p ∈ simplex n, if p.2 < p.1 ∧ p.1 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Se2 := by
    rw [sum_simplex_swapXY n (fun a b c => if b < a ∧ a = c then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> first | rw [triP_comm12] | rfl
  have he2_ab : (∑ p ∈ simplex n, if n - p.1 - p.2 < p.1 ∧ p.1 = p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) = Se2 := by
    rw [sum_simplex_swapXZ n (fun a b c => if c < a ∧ a = b then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => by
      split_ifs with h1 h2
      · rw [triP_comm13]
      · omega
      · omega
      · rfl
  have htot : (∑ p ∈ simplex n, triP p.1 p.2 (n - p.1 - p.2)) =
      Slt +
      (∑ p ∈ simplex n, if p.2 < p.1 ∧ p.1 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      (∑ p ∈ simplex n, if p.1 < n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      (∑ p ∈ simplex n, if n - p.1 - p.2 < p.2 ∧ p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      (∑ p ∈ simplex n, if p.2 < n - p.1 - p.2 ∧ n - p.1 - p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      (∑ p ∈ simplex n, if n - p.1 - p.2 < p.1 ∧ p.1 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      Se1 +
      (∑ p ∈ simplex n, if p.1 = n - p.1 - p.2 ∧ n - p.1 - p.2 < p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      (∑ p ∈ simplex n, if p.2 = n - p.1 - p.2 ∧ n - p.1 - p.2 < p.1 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      Se2 +
      (∑ p ∈ simplex n, if p.2 < p.1 ∧ p.1 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      (∑ p ∈ simplex n, if n - p.1 - p.2 < p.1 ∧ p.1 = p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) +
      Se3 := by
    simp only [Slt, Se1, Se2, Se3]
    repeat rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    set a := p.1; set b := p.2; set c := n - p.1 - p.2
    rcases lt_trichotomy a b with hab | hab | hab <;>
    rcases lt_trichotomy b c with hbc | hbc | hbc <;>
    rcases lt_trichotomy a c with hac | hac | hac <;>
    (try omega) <;>
    simp [hab, hbc, hac, ne_of_lt, ne_of_gt, not_lt_of_ge, le_of_lt]
  rw [sum_simplex_triP n] at htot
  rw [hlt_bac, hlt_acb, hlt_cba, hlt_bca, hlt_cab, he1_ac, he1_bc, he2_ac, he2_ab] at htot
  linarith

lemma Se1_sub_Se2_eq_D (n : ℕ) :
    (∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) -
    (∑ p ∈ simplex n, if p.1 < p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) =
      D n := by
  have h1 : (∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 < n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) =
      ∑ k ∈ range (n + 1), if 3 * k < n then q n k else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun k _ => (k, k)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_filter, mem_range, mem_simplex] at hk ⊢; exact ⟨by omega, trivial, by omega⟩
    · intro k1 _ k2 _ h; exact congrArg Prod.fst h
    · intro p hp; simp only [mem_filter, mem_range, mem_simplex] at hp ⊢
      exact ⟨p.1, ⟨by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
    · intro k hk; simp only [mem_filter, mem_range] at hk
      unfold q; rw [if_pos (by omega)]
      have h : n - k - k = n - 2 * k := by omega
      rw [h, triP_comm13]
  have h2 : (∑ p ∈ simplex n, if p.1 < p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) =
      ∑ k ∈ range (n + 1), if n < 3 * k then q n k else 0 := by
    have hfilt : (∑ k ∈ range (n + 1), if n < 3 * k then q n k else 0) =
        ∑ k ∈ (range (n + 1)).filter (fun k => n < 3 * k ∧ 2 * k ≤ n), q n k := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_subset (fun k hk => by simp only [mem_filter, mem_range] at hk ⊢; exact ⟨hk.1, hk.2.1⟩) ?_
      intro k hk hnot
      simp only [mem_filter, mem_range] at hk hnot
      exact q_eq_zero_of_gt (by omega)
    rw [hfilt, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun k _ => (n - 2 * k, k)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_filter, mem_range, mem_simplex] at hk ⊢; exact ⟨by omega, by omega, by omega⟩
    · intro k1 _ k2 _ h; exact congrArg Prod.snd h
    · intro p hp; simp only [mem_filter, mem_range, mem_simplex] at hp ⊢
      exact ⟨p.2, ⟨by omega, by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
    · intro k hk; simp only [mem_filter, mem_range] at hk
      unfold q; rw [if_pos hk.2.2]
      have h : n - (n - 2 * k) - k = k := by omega
      rw [h]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  unfold D
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> try omega
  · ring
  · ring
  · ring

lemma Se3_eq (n : ℕ) :
    (∑ p ∈ simplex n, if p.1 = p.2 ∧ p.2 = n - p.1 - p.2 then triP p.1 p.2 (n - p.1 - p.2) else 0) =
      if n % 3 = 0 then q0 (n / 3) else 0 := by
  by_cases h : n % 3 = 0
  · rw [if_pos h]
    have hmem : (n / 3, n / 3) ∈ simplex n := mem_simplex.mpr (by omega)
    rw [Finset.sum_eq_single (n / 3, n / 3)]
    · rw [if_pos (by omega)]
      have hsub : n - n / 3 - n / 3 = n / 3 := by omega
      rw [hsub]; rfl
    · intro p hp hne
      rw [mem_simplex] at hp
      rw [if_neg]
      intro hc
      apply hne; ext <;> dsimp <;> omega
    · intro habs; exact absurd hmem habs
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [mem_simplex] at hp
    rw [if_neg (by omega)]

lemma ray_A1_eq (m : ℕ) :
    (((m : ℝ) + 2) / 3) *
      (∑ p ∈ simplex (m + 1), if p.1 ≤ p.2 ∧ m + 1 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (m + 1 - p.1 - p.2) else 0) =
      ∑ j ∈ range (m + 3), if 2 * j ≤ m + 2 ∧ m + 3 ≤ 3 * j then (j : ℝ) * q (m + 2) j else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun p _ => p.2 + 1) ?_ ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_simplex, mem_range] at hp ⊢; omega
  · intro p1 hp1 p2 hp2 h
    simp only [mem_filter, mem_simplex] at hp1 hp2
    ext <;> omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    refine ⟨(m + 2 - 2 * j, j - 1), ?_, by dsimp; omega⟩
    simp only [mem_filter, mem_simplex]; omega
  · intro p hp
    simp only [mem_filter, mem_simplex] at hp
    unfold q
    rw [if_pos (by omega)]
    have h1 : m + 1 - p.1 - p.2 = p.2 + 1 := hp.2.2
    have h2 : m + 2 - 2 * (p.2 + 1) = p.1 := by omega
    rw [h1, h2, triP_comm12 p.1 (p.2 + 1) (p.2 + 1), triP_comm12 p.1 p.2 (p.2 + 1)]
    have hm := mul_succ_triP p.2 p.1 (p.2 + 1)
    have htot : p.2 + p.1 + (p.2 + 1) = m + 1 := by omega
    rw [htot] at hm
    push_cast at hm ⊢
    linarith

lemma ray_R1_eq (m : ℕ) :
    (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
      (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (m - p.1 - p.2) else 0) =
      ∑ j ∈ range (m + 3), if 2 * j ≤ m + 2 ∧ m + 6 ≤ 3 * j then (j : ℝ) * ((j : ℝ) - 1) * q (m + 2) j else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun p _ => p.2 + 2) ?_ ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_simplex, mem_range] at hp ⊢; omega
  · intro p1 hp1 p2 hp2 h
    simp only [mem_filter, mem_simplex] at hp1 hp2
    ext <;> omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    refine ⟨(m + 2 - 2 * j, j - 2), ?_, by dsimp; omega⟩
    simp only [mem_filter, mem_simplex]; omega
  · intro p hp
    simp only [mem_filter, mem_simplex] at hp
    unfold q
    rw [if_pos (by omega)]
    have h1 : m - p.1 - p.2 = p.2 + 2 := hp.2.2
    have h2 : m + 2 - 2 * (p.2 + 2) = p.1 := by omega
    rw [h1, h2]
    have hm1 := mul_succ_triP p.2 p.1 (p.2 + 2)
    have hm2 := mul_succ_triP (p.2 + 1) p.1 (p.2 + 2)
    have ht1 : p.2 + p.1 + (p.2 + 2) = m := by omega
    have ht2 : (p.2 + 1) + p.1 + (p.2 + 2) = m + 1 := by omega
    rw [ht1] at hm1
    rw [ht2] at hm2
    rw [triP_comm12 p.1 p.2 (p.2 + 2), triP_comm12 p.1 (p.2 + 2) (p.2 + 2)]
    push_cast at hm1 hm2 ⊢
    have hcomb : (((m : ℝ) + 2) / 3) * ((((m : ℝ) + 1) / 3) * triP p.2 p.1 (p.2 + 2)) =
        ((p.2 : ℝ) + 1) * (((p.2 : ℝ) + 2) * triP (p.2 + 2) p.1 (p.2 + 2)) := by
      calc (((m : ℝ) + 2) / 3) * ((((m : ℝ) + 1) / 3) * triP p.2 p.1 (p.2 + 2))
          = (((m : ℝ) + 2) / 3) * (((p.2 : ℝ) + 1) * triP (p.2 + 1) p.1 (p.2 + 2)) := by rw [← hm1]
        _ = ((p.2 : ℝ) + 1) * ((((m : ℝ) + 1 + 1) / 3) * triP (p.2 + 1) p.1 (p.2 + 2)) := by ring
        _ = ((p.2 : ℝ) + 1) * (((p.2 : ℝ) + 1 + 1) * triP (p.2 + 1 + 1) p.1 (p.2 + 2)) := by rw [← hm2]
        _ = ((p.2 : ℝ) + 1) * (((p.2 : ℝ) + 2) * triP (p.2 + 2) p.1 (p.2 + 2)) := by ring_nf
    linarith

lemma ray_R2_eq (m : ℕ) :
    (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
      (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) =
      ∑ j ∈ range (m + 3), if 2 * j ≤ m + 2 ∧ m + 5 ≤ 3 * j then (j : ℝ) ^ 2 * q (m + 2) j else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun p _ => p.2 + 1) ?_ ?_ ?_ ?_
  · intro p hp; simp only [mem_filter, mem_simplex, mem_range] at hp ⊢; omega
  · intro p1 hp1 p2 hp2 h
    simp only [mem_filter, mem_simplex] at hp1 hp2
    ext <;> omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    refine ⟨(m + 2 - 2 * j, j - 1), ?_, by dsimp; omega⟩
    simp only [mem_filter, mem_simplex]; omega
  · intro p hp
    simp only [mem_filter, mem_simplex] at hp
    unfold q
    rw [if_pos (by omega)]
    have h1 : m - p.1 - p.2 = p.2 := hp.2.2
    have h2 : m + 2 - 2 * (p.2 + 1) = p.1 := by omega
    rw [h1, h2]
    have hm1 := mul_succ_triP p.2 p.1 p.2
    have hm2 := mul_succ_triP p.2 p.1 (p.2 + 1)
    have ht1 : p.2 + p.1 + p.2 = m := by omega
    have ht2 : p.2 + p.1 + (p.2 + 1) = m + 1 := by omega
    rw [ht1] at hm1
    rw [ht2] at hm2
    rw [triP_comm12 p.1 p.2 p.2, triP_comm12 p.1 (p.2 + 1) (p.2 + 1)]
    have hcomm : triP (p.2 + 1) p.1 p.2 = triP p.2 p.1 (p.2 + 1) := triP_comm13 _ _ _
    push_cast at hm1 hm2 ⊢
    have hcomb : (((m : ℝ) + 2) / 3) * ((((m : ℝ) + 1) / 3) * triP p.2 p.1 p.2) =
        ((p.2 : ℝ) + 1) * (((p.2 : ℝ) + 1) * triP (p.2 + 1) p.1 (p.2 + 1)) := by
      calc (((m : ℝ) + 2) / 3) * ((((m : ℝ) + 1) / 3) * triP p.2 p.1 p.2)
          = (((m : ℝ) + 2) / 3) * (((p.2 : ℝ) + 1) * triP (p.2 + 1) p.1 p.2) := by rw [← hm1]
        _ = ((p.2 : ℝ) + 1) * ((((m : ℝ) + 1 + 1) / 3) * triP p.2 p.1 (p.2 + 1)) := by rw [hcomm]; ring
        _ = ((p.2 : ℝ) + 1) * (((p.2 : ℝ) + 1) * triP (p.2 + 1) p.1 (p.2 + 1)) := by rw [← hm2]
    linarith

noncomputable def singSum (m : ℕ) : ℝ :=
  ∑ p ∈ simplex m,
    ((if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
     (if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0) +
     (if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 1 then 1 else 0) +
     (if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (m - p.1 - p.2)

noncomputable def rayRem (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 3),
    if 2 * j ≤ m + 2 then
      ((if m + 6 ≤ 3 * j then (j : ℝ) * ((j : ℝ) - 1) else 0) -
       (if m + 5 ≤ 3 * j then (j : ℝ) ^ 2 else 0) +
       (if m + 3 ≤ 3 * j then (j : ℝ) else 0)) * q (m + 2) j
    else 0

lemma myAdj_master (m : ℕ) :
    myAdj (m + 2) =
      ((m : ℝ) + 2) / 9 - (2 * ((m : ℝ) + 2) / 3) * D (m + 1) +
      4 * ((((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) * singSum m +
           rayRem m +
           (((m : ℝ) + 2) / 18) * (if (m + 1) % 3 = 0 then q0 ((m + 1) / 3) else 0)) := by
  have hw2 : ∀ a b c : ℕ, w2 a b c =
      (if b = a + 1 ∧ b < c then (1 : ℝ) else 0) -
      (if a = b + 1 ∧ b + 2 < c then 1 else 0) +
      (if a = b ∧ c = b + 1 then 1 else 0) +
      (if a = b ∧ c = b + 2 then 1 else 0) +
      (if b = a + 1 ∧ c = b + 2 then 1 else 0) +
      (if a + 2 ≤ b ∧ c = b + 2 then 1 else 0) -
      (if a + 2 ≤ b ∧ c = b then 1 else 0) := by
    intro a b c; unfold w2
    have hab : a = b ∨ b = a + 1 ∨ a = b + 1 ∨ a + 2 ≤ b ∨ b + 2 ≤ a := by omega
    have hbc : c < b ∨ c = b ∨ c = b + 1 ∨ c = b + 2 ∨ b + 3 ≤ c := by omega
    rcases hab with rfl | rfl | rfl | hab | hab <;>
    rcases hbc with hbc | rfl | rfl | rfl | hbc <;>
    (repeat first | rw [if_pos (by omega)] | rw [if_neg (by omega)]) <;> ring
  have hcancel : (∑ p ∈ simplex m, (if p.1 = p.2 + 1 ∧ p.2 + 2 < m - p.1 - p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0)) =
      ∑ p ∈ simplex m, (if p.2 = p.1 + 1 ∧ p.2 + 1 < m - p.1 - p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) := by
    rw [sum_simplex_swapXY m (fun a b c => if a = b + 1 ∧ b + 2 < c then triP a b c else 0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h1 h2
    · rw [triP_comm12]
    · omega
    · omega
    · rfl
  have hA2 : A2 m = singSum m +
      (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (m - p.1 - p.2) else 0) -
      (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) := by
    unfold A2 singSum
    have hstep1 : (∑ p ∈ simplex m, triP p.1 p.2 (m - p.1 - p.2) * w2 p.1 p.2 (m - p.1 - p.2)) =
        (∑ p ∈ simplex m, if p.2 = p.1 + 1 ∧ p.2 < m - p.1 - p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) -
        (∑ p ∈ simplex m, if p.1 = p.2 + 1 ∧ p.2 + 2 < m - p.1 - p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) +
        (∑ p ∈ simplex m, ((if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
          (if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0) +
          (if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (m - p.1 - p.2)) +
        (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (m - p.1 - p.2) else 0) -
        (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hw2]
      simp only [mul_add, mul_sub, mul_ite, mul_one, mul_zero, add_mul, ite_mul, one_mul, zero_mul]
      ring
    rw [hstep1, hcancel]
    have hdiff : (∑ p ∈ simplex m, if p.2 = p.1 + 1 ∧ p.2 < m - p.1 - p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) -
        (∑ p ∈ simplex m, if p.2 = p.1 + 1 ∧ p.2 + 1 < m - p.1 - p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) =
        ∑ p ∈ simplex m, if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (m - p.1 - p.2) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> first | omega | ring
    have hcomb : (∑ p ∈ simplex m, if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (m - p.1 - p.2) else 0) +
        (∑ p ∈ simplex m, ((if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
          (if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0) +
          (if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (m - p.1 - p.2)) =
        ∑ p ∈ simplex m, ((if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
          (if p.1 = p.2 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0) +
          (if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 1 then 1 else 0) +
          (if p.2 = p.1 + 1 ∧ m - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (m - p.1 - p.2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    linarith
  have hA1 : A1 (m + 1) =
      (1 - (if (m + 1) % 3 = 0 then q0 ((m + 1) / 3) else 0)) / 6 + D (m + 1) / 2 -
      (∑ p ∈ simplex (m + 1), if p.1 ≤ p.2 ∧ m + 1 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (m + 1 - p.1 - p.2) else 0) := by
    have hp := simplex_partition (m + 1)
    have hd := Se1_sub_Se2_eq_D (m + 1)
    have h3 := Se3_eq (m + 1)
    have hsplit : A1 (m + 1) =
        (∑ p ∈ simplex (m + 1), if p.1 < p.2 ∧ p.2 < m + 1 - p.1 - p.2 then triP p.1 p.2 (m + 1 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (m + 1), if p.1 = p.2 ∧ p.2 < m + 1 - p.1 - p.2 then triP p.1 p.2 (m + 1 - p.1 - p.2) else 0) -
        (∑ p ∈ simplex (m + 1), if p.1 ≤ p.2 ∧ m + 1 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (m + 1 - p.1 - p.2) else 0) := by
      unfold A1
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> first | omega | ring
    linarith
  have hray : rayRem m =
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
        (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (m - p.1 - p.2) else 0) -
      (((m : ℝ) + 2) * ((m : ℝ) + 1) / 9) *
        (∑ p ∈ simplex m, if p.1 + 2 ≤ p.2 ∧ m - p.1 - p.2 = p.2 then triP p.1 p.2 (m - p.1 - p.2) else 0) +
      (((m : ℝ) + 2) / 3) *
        (∑ p ∈ simplex (m + 1), if p.1 ≤ p.2 ∧ m + 1 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (m + 1 - p.1 - p.2) else 0) := by
    rw [ray_R1_eq m, ray_R2_eq m, ray_A1_eq m]
    unfold rayRem
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> first | omega | ring
  have hmain := myAdj_eq_four_Sord_add (m + 2)
  have hs := Sord_double_shift m
  rw [hA2, hA1] at hs
  rw [hmain, hs]
  push_cast
  linarith

lemma myAdj_mod0_shift (k : ℕ) :
    myAdj (3 * (k + 2)) =
      (3 * ((k : ℝ) + 2)) / 9 - (2 * (3 * ((k : ℝ) + 2)) / 3) * D (3 * (k + 1) + 2) +
      4 * ((k : ℝ) + 2) ^ 2 * q0 (k + 2) := by
  have hm : 3 * (k + 2) = (3 * k + 4) + 2 := by omega
  have hd : 3 * k + 4 + 1 = 3 * (k + 1) + 2 := by omega
  rw [hm, myAdj_master (3 * k + 4), hd]
  have hmod : (3 * (k + 1) + 2) % 3 ≠ 0 := by omega
  rw [if_neg hmod, mul_zero, add_zero]
  have hsing : singSum (3 * k + 4) = triP (k + 1) (k + 1) (k + 2) + triP k (k + 1) (k + 3) := by
    unfold singSum
    have hsplit : (∑ p ∈ simplex (3 * k + 4),
        ((if p.1 = p.2 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
         (if p.1 = p.2 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 2 then 1 else 0) +
         (if p.2 = p.1 + 1 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 1 then 1 else 0) +
         (if p.2 = p.1 + 1 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (3 * k + 4 - p.1 - p.2)) =
        (∑ p ∈ simplex (3 * k + 4), if p.1 = p.2 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 4), if p.1 = p.2 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 4), if p.2 = p.1 + 1 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 4), if p.2 = p.1 + 1 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) := by
      repeat rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hsplit]
    have hs1 : (∑ p ∈ simplex (3 * k + 4), if p.1 = p.2 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) =
        triP (k + 1) (k + 1) (k + 2) := by
      rw [Finset.sum_eq_single (k + 1, k + 1)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro p hp hne; rw [mem_simplex] at hp; rw [if_neg]; intro hc; apply hne; ext <;> dsimp <;> omega
      · intro h; exact absurd (mem_simplex.mpr (by omega)) h
    have hs2 : (∑ p ∈ simplex (3 * k + 4), if p.1 = p.2 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    have hs3 : (∑ p ∈ simplex (3 * k + 4), if p.2 = p.1 + 1 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    have hs4 : (∑ p ∈ simplex (3 * k + 4), if p.2 = p.1 + 1 ∧ 3 * k + 4 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 4 - p.1 - p.2) else 0) =
        triP k (k + 1) (k + 3) := by
      rw [Finset.sum_eq_single (k, k + 1)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro p hp hne; rw [mem_simplex] at hp; rw [if_neg]; intro hc; apply hne; ext <;> dsimp <;> omega
      · intro h; exact absurd (mem_simplex.mpr (by omega)) h
    rw [hs1, hs2, hs3, hs4]; ring
  have hray : rayRem (3 * k + 4) = -(((k : ℝ) + 2) * ((k : ℝ) + 3)) * triP k (k + 3) (k + 3) := by
    unfold rayRem
    rw [Finset.sum_eq_single (k + 3)]
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      unfold q; rw [if_pos (by omega)]
      have hs : 3 * k + 4 + 2 - 2 * (k + 3) = k := by omega
      rw [hs]; push_cast; ring
    · intro j hj hne
      rw [Finset.mem_range] at hj
      split_ifs <;> first | omega | ring
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hsing, hray]
  have hS1 : triP (k + 1) (k + 1) (k + 2) =
      (9 * ((k : ℝ) + 2) ^ 2 / ((3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5))) * q0 (k + 2) := by
    unfold q0 triP
    have ha1 : (k + 1) + (k + 1) + (k + 2) = 3 * k + 4 := by omega
    have ha2 : (k + 2) + (k + 2) + (k + 2) = 3 * k + 6 := by omega
    rw [ha1, ha2]
    have hf3 : ((3 * k + 6).factorial : ℝ) =
        (3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5) * ((3 * k + 4).factorial : ℝ) := by
      rw [Nat.factorial_succ (3 * k + 5), Nat.factorial_succ (3 * k + 4)]; push_cast; ring
    have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1)]; push_cast; ring
    rw [hf3, hfk2, show 3 * k + 6 = (3 * k + 4) + 2 by omega, pow_succ, pow_succ]
    have h1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (3 * k + 4) ≠ 0 := by positivity
    field_simp; ring
  have hS4 : triP k (k + 1) (k + 3) =
      (9 * ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) / (((k : ℝ) + 3) * (3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5))) * q0 (k + 2) := by
    unfold q0 triP
    have ha1 : k + (k + 1) + (k + 3) = 3 * k + 4 := by omega
    have ha2 : (k + 2) + (k + 2) + (k + 2) = 3 * k + 6 := by omega
    rw [ha1, ha2]
    have hf3 : ((3 * k + 6).factorial : ℝ) =
        (3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5) * ((3 * k + 4).factorial : ℝ) := by
      rw [Nat.factorial_succ (3 * k + 5), Nat.factorial_succ (3 * k + 4)]; push_cast; ring
    have hfk3 : ((k + 3).factorial : ℝ) = ((k : ℝ) + 3) * ((k + 2).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 2)]; push_cast; ring
    have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast; ring
    have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ k]; push_cast; ring
    rw [hf3, hfk3, hfk2, hfk1, show 3 * k + 6 = (3 * k + 4) + 2 by omega, pow_succ, pow_succ]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (3 * k + 4) ≠ 0 := by positivity
    field_simp; ring
  have hR : triP k (k + 3) (k + 3) =
      (((k : ℝ) + 2) * ((k : ℝ) + 1) / ((k : ℝ) + 3) ^ 2) * q0 (k + 2) := by
    unfold q0 triP
    have ha1 : k + (k + 3) + (k + 3) = 3 * k + 6 := by omega
    have ha2 : (k + 2) + (k + 2) + (k + 2) = 3 * k + 6 := by omega
    rw [ha1, ha2]
    have hfk3 : ((k + 3).factorial : ℝ) = ((k : ℝ) + 3) * ((k + 2).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 2)]; push_cast; ring
    have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast; ring
    rw [hfk3, hfk2]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (3 * k + 6) ≠ 0 := by positivity
    field_simp
  rw [hS1, hS4, hR]
  push_cast
  field_simp; ring

lemma myAdj_mod1_shift (k : ℕ) :
    myAdj (3 * (k + 1) + 1) =
      (3 * ((k : ℝ) + 1) + 1) / 9 - (2 * (3 * ((k : ℝ) + 1) + 1) / 3) * D (3 * (k + 1)) +
      (2 * (6 * ((k : ℝ) + 1) + 1) * (((k : ℝ) + 1) + 1) / 3) * q (3 * (k + 1) + 1) (k + 1) := by
  have hm : 3 * (k + 1) + 1 = (3 * k + 2) + 2 := by omega
  have hd : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
  rw [hm, myAdj_master (3 * k + 2), hd]
  have hmod : (3 * (k + 1)) % 3 = 0 := by omega
  have hdiv : (3 * (k + 1)) / 3 = k + 1 := by omega
  rw [if_pos hmod, hdiv]
  have hsing : singSum (3 * k + 2) = triP k k (k + 2) := by
    unfold singSum
    have hsplit : (∑ p ∈ simplex (3 * k + 2),
        ((if p.1 = p.2 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
         (if p.1 = p.2 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 2 then 1 else 0) +
         (if p.2 = p.1 + 1 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 1 then 1 else 0) +
         (if p.2 = p.1 + 1 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (3 * k + 2 - p.1 - p.2)) =
        (∑ p ∈ simplex (3 * k + 2), if p.1 = p.2 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 2), if p.1 = p.2 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 2), if p.2 = p.1 + 1 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 2), if p.2 = p.1 + 1 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) := by
      repeat rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hsplit]
    have hs1 : (∑ p ∈ simplex (3 * k + 2), if p.1 = p.2 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    have hs2 : (∑ p ∈ simplex (3 * k + 2), if p.1 = p.2 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) =
        triP k k (k + 2) := by
      rw [Finset.sum_eq_single (k, k)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro p hp hne; rw [mem_simplex] at hp; rw [if_neg]; intro hc; apply hne; ext <;> dsimp <;> omega
      · intro h; exact absurd (mem_simplex.mpr (by omega)) h
    have hs3 : (∑ p ∈ simplex (3 * k + 2), if p.2 = p.1 + 1 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    have hs4 : (∑ p ∈ simplex (3 * k + 2), if p.2 = p.1 + 1 ∧ 3 * k + 2 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 2 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    rw [hs1, hs2, hs3, hs4]; ring
  have hray : rayRem (3 * k + 2) = ((k : ℝ) + 2) * triP k (k + 2) (k + 2) := by
    unfold rayRem
    rw [Finset.sum_eq_single (k + 2)]
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      unfold q; rw [if_pos (by omega)]
      have hs : 3 * k + 2 + 2 - 2 * (k + 2) = k := by omega
      rw [hs]; push_cast; ring
    · intro j hj hne
      rw [Finset.mem_range] at hj
      split_ifs <;> first | omega | ring
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hq1 : q (3 * k + 2 + 2) (k + 1) = q (3 * (k + 1) + 1) (k + 1) := by rw [← hm]
  rw [hsing, hray, hq1, q_3k1 (k + 1)]
  have hS2 : triP k k (k + 2) =
      (((k : ℝ) + 1) / ((k : ℝ) + 2)) * q0 (k + 1) := by
    unfold q0 triP
    have ha1 : k + k + (k + 2) = 3 * k + 2 := by omega
    have ha2 : (k + 1) + (k + 1) + (k + 1) = 3 * k + 3 := by omega
    rw [ha1, ha2]
    have hf3 : ((3 * k + 3).factorial : ℝ) = (3 * (k : ℝ) + 3) * ((3 * k + 2).factorial : ℝ) := by
      rw [Nat.factorial_succ (3 * k + 2)]; push_cast; ring
    have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1)]; push_cast; ring
    have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ k]; push_cast; ring
    rw [hf3, hfk2, hfk1, pow_succ]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (3 * k + 2) ≠ 0 := by positivity
    field_simp; ring
  have hR : triP k (k + 2) (k + 2) =
      ((3 * (k : ℝ) + 4) * ((k : ℝ) + 1) / (3 * ((k : ℝ) + 2) ^ 2)) * q0 (k + 1) := by
    unfold q0 triP
    have ha1 : k + (k + 2) + (k + 2) = 3 * k + 4 := by omega
    have ha2 : (k + 1) + (k + 1) + (k + 1) = 3 * k + 3 := by omega
    rw [ha1, ha2]
    have hf4 : ((3 * k + 4).factorial : ℝ) = (3 * (k : ℝ) + 4) * ((3 * k + 3).factorial : ℝ) := by
      rw [Nat.factorial_succ (3 * k + 3)]; push_cast; ring
    have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1)]; push_cast; ring
    have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ k]; push_cast; ring
    rw [hf4, hfk2, hfk1, pow_succ]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (3 * k + 3) ≠ 0 := by positivity
    field_simp
  rw [hS2, hR]
  push_cast
  field_simp; ring

lemma myAdj_mod2_shift (k : ℕ) :
    myAdj (3 * (k + 1) + 2) =
      (3 * ((k : ℝ) + 1) + 2) / 9 - (2 * (3 * ((k : ℝ) + 1) + 2) / 3) * D (3 * (k + 1) + 1) +
      4 * (((k : ℝ) + 1) + 1) ^ 2 * q0 ((k + 1) + 1) := by
  have hm : 3 * (k + 1) + 2 = (3 * k + 3) + 2 := by omega
  have hd : 3 * k + 3 + 1 = 3 * (k + 1) + 1 := by omega
  rw [hm, myAdj_master (3 * k + 3), hd]
  have hmod : (3 * (k + 1) + 1) % 3 ≠ 0 := by omega
  rw [if_neg hmod, mul_zero, add_zero]
  have hsing : singSum (3 * k + 3) = triP k (k + 1) (k + 2) := by
    unfold singSum
    have hsplit : (∑ p ∈ simplex (3 * k + 3),
        ((if p.1 = p.2 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 1 then (1 : ℝ) else 0) +
         (if p.1 = p.2 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 2 then 1 else 0) +
         (if p.2 = p.1 + 1 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 1 then 1 else 0) +
         (if p.2 = p.1 + 1 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 2 then 1 else 0)) * triP p.1 p.2 (3 * k + 3 - p.1 - p.2)) =
        (∑ p ∈ simplex (3 * k + 3), if p.1 = p.2 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 3), if p.1 = p.2 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 3), if p.2 = p.1 + 1 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) +
        (∑ p ∈ simplex (3 * k + 3), if p.2 = p.1 + 1 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) := by
      repeat rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [hsplit]
    have hs1 : (∑ p ∈ simplex (3 * k + 3), if p.1 = p.2 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    have hs2 : (∑ p ∈ simplex (3 * k + 3), if p.1 = p.2 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    have hs3 : (∑ p ∈ simplex (3 * k + 3), if p.2 = p.1 + 1 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 1 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) =
        triP k (k + 1) (k + 2) := by
      rw [Finset.sum_eq_single (k, k + 1)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro p hp hne; rw [mem_simplex] at hp; rw [if_neg]; intro hc; apply hne; ext <;> dsimp <;> omega
      · intro h; exact absurd (mem_simplex.mpr (by omega)) h
    have hs4 : (∑ p ∈ simplex (3 * k + 3), if p.2 = p.1 + 1 ∧ 3 * k + 3 - p.1 - p.2 = p.2 + 2 then triP p.1 p.2 (3 * k + 3 - p.1 - p.2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun p hp => by rw [mem_simplex] at hp; rw [if_neg (by omega)]
    rw [hs1, hs2, hs3, hs4]; ring
  have hray : rayRem (3 * k + 3) = ((k : ℝ) + 2) * triP (k + 1) (k + 2) (k + 2) := by
    unfold rayRem
    rw [Finset.sum_eq_single (k + 2)]
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      unfold q; rw [if_pos (by omega)]
      have hs : 3 * k + 3 + 2 - 2 * (k + 2) = k + 1 := by omega
      rw [hs]; push_cast; ring
    · intro j hj hne
      rw [Finset.mem_range] at hj
      split_ifs <;> first | omega | ring
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hsing, hray]
  have hS3 : triP k (k + 1) (k + 2) =
      (27 * ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) / ((3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5) * (3 * (k : ℝ) + 4))) * q0 (k + 2) := by
    unfold q0 triP
    have ha1 : k + (k + 1) + (k + 2) = 3 * k + 3 := by omega
    have ha2 : (k + 2) + (k + 2) + (k + 2) = 3 * k + 6 := by omega
    rw [ha1, ha2]
    have hf3 : ((3 * k + 6).factorial : ℝ) =
        (3 * (k : ℝ) + 6) * (3 * (k : ℝ) + 5) * (3 * (k : ℝ) + 4) * ((3 * k + 3).factorial : ℝ) := by
      rw [Nat.factorial_succ (3 * k + 5), Nat.factorial_succ (3 * k + 4), Nat.factorial_succ (3 * k + 3)]; push_cast; ring
    have hfk2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1), Nat.factorial_succ k]; push_cast; ring
    have hfk1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ k]; push_cast; ring
    rw [hf3, hfk2, hfk1, show 3 * k + 6 = (3 * k + 3) + 3 by omega, pow_succ, pow_succ, pow_succ]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (3 : ℝ) ^ (3 * k + 3) ≠ 0 := by positivity
    field_simp; ring
  have hR : triP (k + 1) (k + 2) (k + 2) =
      (3 * ((k : ℝ) + 2) / (3 * (k : ℝ) + 6)) * q0 (k + 2) := by
    unfold q0
    have hm1 := mul_succ_triP (k + 1) (k + 2) (k + 2)
    have ht1 : (k + 1) + (k + 2) + (k + 2) = 3 * k + 5 := by omega
    rw [ht1] at hm1
    push_cast at hm1
    have hpos : 3 * (k : ℝ) + 6 ≠ 0 := by positivity
    field_simp; linarith
  rw [hS3, hR]
  push_cast
  field_simp; ring

-- ============================================================================
-- Section 6: Final limit assembly for scaledRemainder mod 3
-- ============================================================================

lemma tendsto_of_abs_sub_le_div {f : ℕ → ℝ} {L C : ℝ} {N0 : ℕ}
    (_hC : 0 ≤ C) (h : ∀ k : ℕ, N0 ≤ k → |f k - L| ≤ C / (k : ℝ)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (C / ε)
  refine ⟨max N0 (max 1 K), fun k hk => ?_⟩
  rw [Real.dist_eq]
  have hkN : N0 ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkK : K ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hlt : C / ε < (k : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hkK)
  have hdiv : C / (k : ℝ) < ε := by
    rw [div_lt_iff₀ hkpos]
    have h1 := (div_lt_iff₀ hε).mp hlt
    linarith
  exact lt_of_le_of_lt (h k hkN) hdiv

lemma abs_add_sub_le (a b c : ℝ) : |a + b - c| ≤ |a| + |b| + |c| := by
  linarith [abs_sub (a + b) c, abs_add_le a b]

lemma q0_eq_gSeq_mul (k : ℕ) (hk : 1 ≤ k) :
    q0 k = gSeq k * (81 * (k : ℝ) / (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold gSeq
  field_simp; ring

lemma tendsto_mySR_mod0 :
    Tendsto (fun k : ℕ => mySR (3 * k)) atTop (𝓝 (32 * Real.sqrt 3 / (81 * Real.pi))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  obtain ⟨CU, hCUpos, hU⟩ := U_cubic_bound
  set c0 : ℝ := Real.sqrt 3 / (2 * Real.pi)
  have hc0pos : 0 < c0 := by positivity
  have hc0le : c0 ≤ 1 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    dsimp [c0]
    rw [div_le_one (by positivity)]
    linarith
  refine tendsto_of_abs_sub_le_div (C := 1 + 120 + CU) (N0 := 4) (by positivity) fun k hk => ?_
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hD : D (3 * k + 2) = A (3 * k + 2) + U (3 * k + 2) := by unfold U; ring
  have hadj := myAdj_mod0_shift (k - 1)
  have hksub : k - 1 + 2 = k + 1 := by omega
  have hksub1 : k - 1 + 1 = k := by omega
  rw [hksub, hksub1] at hadj
  have hcast1 : ((k - 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 1 := by
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
    linarith
  rw [hcast1, hD, A_mod2 k, q0_succ_ratio k] at hadj
  set e : ℝ := gSeq k - c0
  have he_lo : 0 ≤ e := (gSeq_sub_limit k hk1).1
  have he_hi : e ≤ 1 / (k : ℝ) ^ 3 := (gSeq_sub_limit k hk1).2
  have hq0 : q0 k = (c0 + e) * (81 * (k : ℝ) / (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) := by
    rw [q0_eq_gSeq_mul k hk1]; dsimp [e]; ring
  have hden_pos : (0 : ℝ) < 81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2) := by positivity
  have hdecomp : mySR (3 * (k + 1)) - 32 * Real.sqrt 3 / (81 * Real.pi) =
      c0 * ((1296 * (k : ℝ) ^ 2 - 308 * (k : ℝ) + 2556) /
        (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))) +
      e * ((3 * (k : ℝ) + 3) * (26244 * (k : ℝ) ^ 4 + 29160 * (k : ℝ) ^ 3 + 7560 * (k : ℝ) ^ 2 - 336 * (k : ℝ) + 852) /
        (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))) -
      (2 * (3 * (k : ℝ) + 3) ^ 2 / 3) * U (3 * k + 2) := by
    unfold mySR
    rw [hadj, hq0]
    dsimp [c0]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp; ring
  rw [hdecomp]
  have ht1 : |c0 * ((1296 * (k : ℝ) ^ 2 - 308 * (k : ℝ) + 2556) /
      (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)))| ≤ 1 / (k : ℝ) := by
    rw [abs_mul, abs_of_pos hc0pos, abs_div, abs_of_pos hden_pos]
    have hnum : |1296 * (k : ℝ) ^ 2 - 308 * (k : ℝ) + 2556| ≤ 4000 * (k : ℝ) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith only [hk_ge1]
    have hden_ge : 6561 * (k : ℝ) ^ 3 ≤ 81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2) := by
      nlinarith only [hkpos]
    have hf : |1296 * (k : ℝ) ^ 2 - 308 * (k : ℝ) + 2556| /
        (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hkpos]; nlinarith only [hkpos, hnum, hden_ge]
    calc c0 * (|1296 * (k : ℝ) ^ 2 - 308 * (k : ℝ) + 2556| /
          (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)))
        ≤ 1 * (1 / (k : ℝ)) := mul_le_mul hc0le hf (by positivity) (by positivity)
      _ = 1 / (k : ℝ) := one_mul _
  have ht2 : |e * ((3 * (k : ℝ) + 3) * (26244 * (k : ℝ) ^ 4 + 29160 * (k : ℝ) ^ 3 + 7560 * (k : ℝ) ^ 2 - 336 * (k : ℝ) + 852) /
      (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)))| ≤ 120 / (k : ℝ) := by
    rw [abs_mul, abs_of_nonneg he_lo, abs_div, abs_of_pos hden_pos]
    have hk12 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_ge1]
    have hk23 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith only [hk_ge1, hk12]
    have hk34 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith only [hk_ge1, hk23]
    have hpoly_pos : 0 ≤ 26244 * (k : ℝ) ^ 4 + 29160 * (k : ℝ) ^ 3 + 7560 * (k : ℝ) ^ 2 - 336 * (k : ℝ) + 852 := by
      linarith only [hk_ge1, hk12, hk23, hk34]
    have hnum_pos : 0 ≤ (3 * (k : ℝ) + 3) * (26244 * (k : ℝ) ^ 4 + 29160 * (k : ℝ) ^ 3 + 7560 * (k : ℝ) ^ 2 - 336 * (k : ℝ) + 852) := by
      positivity
    rw [abs_of_nonneg hnum_pos]
    have hM_le : (3 * (k : ℝ) + 3) * (26244 * (k : ℝ) ^ 4 + 29160 * (k : ℝ) ^ 3 + 7560 * (k : ℝ) ^ 2 - 336 * (k : ℝ) + 852) /
        (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) ≤ 120 * (k : ℝ) ^ 2 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : 3 * (k : ℝ) + 3 ≤ 6 * (k : ℝ) := by linarith only [hk_ge1]
      have h2 : 26244 * (k : ℝ) ^ 4 + 29160 * (k : ℝ) ^ 3 + 7560 * (k : ℝ) ^ 2 - 336 * (k : ℝ) + 852 ≤ 65000 * (k : ℝ) ^ 4 := by
        linarith only [hk_ge1, hk12, hk23, hk34]
      have h3 : (3 * (k : ℝ) + 3) * (26244 * (k : ℝ) ^ 4 + 29160 * (k : ℝ) ^ 3 + 7560 * (k : ℝ) ^ 2 - 336 * (k : ℝ) + 852) ≤
          (6 * (k : ℝ)) * (65000 * (k : ℝ) ^ 4) := mul_le_mul h1 h2 hpoly_pos (by positivity)
      have h4 : 6561 * (k : ℝ) ^ 3 ≤ 81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2) := by
        nlinarith only [hkpos]
      have h5 : 120 * (k : ℝ) ^ 2 * (6561 * (k : ℝ) ^ 3) ≤ 120 * (k : ℝ) ^ 2 * (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have hk5 : 0 ≤ (k : ℝ) ^ 5 := by positivity
      linarith only [h3, h5, hk5,
        show (6 * (k : ℝ)) * (65000 * (k : ℝ) ^ 4) = 390000 * (k : ℝ) ^ 5 by ring,
        show 120 * (k : ℝ) ^ 2 * (6561 * (k : ℝ) ^ 3) = 787320 * (k : ℝ) ^ 5 by ring]
    calc e * ((3 * (k : ℝ) + 3) * (26244 * (k : ℝ) ^ 4 + 29160 * (k : ℝ) ^ 3 + 7560 * (k : ℝ) ^ 2 - 336 * (k : ℝ) + 852) /
          (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)))
        ≤ (1 / (k : ℝ) ^ 3) * (120 * (k : ℝ) ^ 2) := mul_le_mul he_hi hM_le (by positivity) (by positivity)
      _ = 120 / (k : ℝ) := by field_simp
  have ht3 : |(2 * (3 * (k : ℝ) + 3) ^ 2 / 3) * U (3 * k + 2)| ≤ CU / (k : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hUk := hU (3 * k + 2) (by omega)
    have hden3 : 27 * (k : ℝ) ^ 3 ≤ ((3 * k + 2 : ℕ) : ℝ) ^ 3 := by
      have h1 : 3 * (k : ℝ) ≤ ((3 * k + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 3
      linarith
    have hU' : |U (3 * k + 2)| ≤ CU / (27 * (k : ℝ) ^ 3) :=
      hUk.trans (div_le_div_of_nonneg_left hCUpos.le (by positivity) hden3)
    have hcoeff : 2 * (3 * (k : ℝ) + 3) ^ 2 / 3 ≤ 27 * (k : ℝ) ^ 2 := by
      have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [hk4]
    calc (2 * (3 * (k : ℝ) + 3) ^ 2 / 3) * |U (3 * k + 2)|
        ≤ (27 * (k : ℝ) ^ 2) * (CU / (27 * (k : ℝ) ^ 3)) :=
          mul_le_mul hcoeff hU' (abs_nonneg _) (by positivity)
      _ = CU / (k : ℝ) := by field_simp
  have htri := abs_add_sub_le
    (c0 * ((1296 * (k : ℝ) ^ 2 - 308 * (k : ℝ) + 2556) /
      (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))))
    (e * ((3 * (k : ℝ) + 3) * (26244 * (k : ℝ) ^ 4 + 29160 * (k : ℝ) ^ 3 + 7560 * (k : ℝ) ^ 2 - 336 * (k : ℝ) + 852) /
      (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))))
    ((2 * (3 * (k : ℝ) + 3) ^ 2 / 3) * U (3 * k + 2))
  have hadd : (1 + 120 + CU) / (k : ℝ) = 1 / (k : ℝ) + 120 / (k : ℝ) + CU / (k : ℝ) := by ring
  linarith only [ht1, ht2, ht3, htri, hadd]

lemma tendsto_mySR_mod1 :
    Tendsto (fun k : ℕ => mySR (3 * k + 1)) atTop (𝓝 (-(22 * Real.sqrt 3) / (81 * Real.pi))) := by
  obtain ⟨CU, hCUpos, hU⟩ := U_cubic_bound
  set c0 : ℝ := Real.sqrt 3 / (2 * Real.pi)
  have hc0pos : 0 < c0 := by positivity
  have hc0le : c0 ≤ 1 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    dsimp [c0]; rw [div_le_one (by positivity)]; linarith
  refine tendsto_of_abs_sub_le_div (C := 1 + 120 + CU) (N0 := 4) (by positivity) fun k hk => ?_
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hD : D (3 * k) = A (3 * k) + U (3 * k) := by unfold U; ring
  have hadj := myAdj_mod1_shift (k - 1)
  have hksub1 : k - 1 + 1 = k := by omega
  rw [hksub1] at hadj
  have hcast1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
    linarith
  rw [hcast1, hD, A_mod0 k, q_3k1 k] at hadj
  set e : ℝ := gSeq k - c0
  have he_lo : 0 ≤ e := (gSeq_sub_limit k hk1).1
  have he_hi : e ≤ 1 / (k : ℝ) ^ 3 := (gSeq_sub_limit k hk1).2
  have hq0 : q0 k = (c0 + e) * (81 * (k : ℝ) / (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) := by
    rw [q0_eq_gSeq_mul k hk1]; dsimp [e]; ring
  have hden_pos : (0 : ℝ) < 81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2) := by positivity
  have hdecomp : mySR (3 * k + 1) - -(22 * Real.sqrt 3) / (81 * Real.pi) =
      c0 * ((-1620 * (k : ℝ) ^ 2 - 512 * (k : ℝ) - 64) /
        (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))) +
      e * ((3 * (k : ℝ) + 1) * (26244 * (k : ℝ) ^ 4 + 11664 * (k : ℝ) ^ 3 + 756 * (k : ℝ) ^ 2 - 264 * (k : ℝ) - 64) /
        (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))) -
      (2 * (3 * (k : ℝ) + 1) ^ 2 / 3) * U (3 * k) := by
    unfold mySR
    rw [hadj, hq0]
    dsimp [c0]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp; ring
  rw [hdecomp]
  have ht1 : |c0 * ((-1620 * (k : ℝ) ^ 2 - 512 * (k : ℝ) - 64) /
      (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)))| ≤ 1 / (k : ℝ) := by
    rw [abs_mul, abs_of_pos hc0pos, abs_div, abs_of_pos hden_pos]
    have hnum : |-1620 * (k : ℝ) ^ 2 - 512 * (k : ℝ) - 64| ≤ 3000 * (k : ℝ) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith only [hk_ge1]
    have hden_ge : 6561 * (k : ℝ) ^ 3 ≤ 81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2) := by
      nlinarith only [hkpos]
    have hf : |-1620 * (k : ℝ) ^ 2 - 512 * (k : ℝ) - 64| /
        (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hkpos]; nlinarith only [hkpos, hnum, hden_ge]
    calc c0 * (|-1620 * (k : ℝ) ^ 2 - 512 * (k : ℝ) - 64| /
          (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)))
        ≤ 1 * (1 / (k : ℝ)) := mul_le_mul hc0le hf (by positivity) (by positivity)
      _ = 1 / (k : ℝ) := one_mul _
  have ht2 : |e * ((3 * (k : ℝ) + 1) * (26244 * (k : ℝ) ^ 4 + 11664 * (k : ℝ) ^ 3 + 756 * (k : ℝ) ^ 2 - 264 * (k : ℝ) - 64) /
      (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)))| ≤ 120 / (k : ℝ) := by
    rw [abs_mul, abs_of_nonneg he_lo, abs_div, abs_of_pos hden_pos]
    have hk12 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_ge1]
    have hk23 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith only [hk_ge1, hk12]
    have hk34 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith only [hk_ge1, hk23]
    have hpoly_pos : 0 ≤ 26244 * (k : ℝ) ^ 4 + 11664 * (k : ℝ) ^ 3 + 756 * (k : ℝ) ^ 2 - 264 * (k : ℝ) - 64 := by
      linarith only [hk_ge1, hk12, hk23, hk34]
    have hnum_pos : 0 ≤ (3 * (k : ℝ) + 1) * (26244 * (k : ℝ) ^ 4 + 11664 * (k : ℝ) ^ 3 + 756 * (k : ℝ) ^ 2 - 264 * (k : ℝ) - 64) := by
      positivity
    rw [abs_of_nonneg hnum_pos]
    have hM_le : (3 * (k : ℝ) + 1) * (26244 * (k : ℝ) ^ 4 + 11664 * (k : ℝ) ^ 3 + 756 * (k : ℝ) ^ 2 - 264 * (k : ℝ) - 64) /
        (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) ≤ 120 * (k : ℝ) ^ 2 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : 3 * (k : ℝ) + 1 ≤ 6 * (k : ℝ) := by linarith only [hk_ge1]
      have h2 : 26244 * (k : ℝ) ^ 4 + 11664 * (k : ℝ) ^ 3 + 756 * (k : ℝ) ^ 2 - 264 * (k : ℝ) - 64 ≤ 65000 * (k : ℝ) ^ 4 := by
        linarith only [hk_ge1, hk12, hk23, hk34]
      have h3 : (3 * (k : ℝ) + 1) * (26244 * (k : ℝ) ^ 4 + 11664 * (k : ℝ) ^ 3 + 756 * (k : ℝ) ^ 2 - 264 * (k : ℝ) - 64) ≤
          (6 * (k : ℝ)) * (65000 * (k : ℝ) ^ 4) := mul_le_mul h1 h2 hpoly_pos (by positivity)
      have h4 : 6561 * (k : ℝ) ^ 3 ≤ 81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2) := by
        nlinarith only [hkpos]
      have h5 : 120 * (k : ℝ) ^ 2 * (6561 * (k : ℝ) ^ 3) ≤ 120 * (k : ℝ) ^ 2 * (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have hk5 : 0 ≤ (k : ℝ) ^ 5 := by positivity
      linarith only [h3, h5, hk5,
        show (6 * (k : ℝ)) * (65000 * (k : ℝ) ^ 4) = 390000 * (k : ℝ) ^ 5 by ring,
        show 120 * (k : ℝ) ^ 2 * (6561 * (k : ℝ) ^ 3) = 787320 * (k : ℝ) ^ 5 by ring]
    calc e * ((3 * (k : ℝ) + 1) * (26244 * (k : ℝ) ^ 4 + 11664 * (k : ℝ) ^ 3 + 756 * (k : ℝ) ^ 2 - 264 * (k : ℝ) - 64) /
          (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)))
        ≤ (1 / (k : ℝ) ^ 3) * (120 * (k : ℝ) ^ 2) := mul_le_mul he_hi hM_le (by positivity) (by positivity)
      _ = 120 / (k : ℝ) := by field_simp
  have ht3 : |(2 * (3 * (k : ℝ) + 1) ^ 2 / 3) * U (3 * k)| ≤ CU / (k : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hUk := hU (3 * k) (by omega)
    have hden3 : ((3 * k : ℕ) : ℝ) ^ 3 = 27 * (k : ℝ) ^ 3 := by push_cast; ring
    rw [hden3] at hUk
    have hcoeff : 2 * (3 * (k : ℝ) + 1) ^ 2 / 3 ≤ 27 * (k : ℝ) ^ 2 := by nlinarith only [hk_ge1]
    calc (2 * (3 * (k : ℝ) + 1) ^ 2 / 3) * |U (3 * k)|
        ≤ (27 * (k : ℝ) ^ 2) * (CU / (27 * (k : ℝ) ^ 3)) :=
          mul_le_mul hcoeff hUk (abs_nonneg _) (by positivity)
      _ = CU / (k : ℝ) := by field_simp
  have htri := abs_add_sub_le
    (c0 * ((-1620 * (k : ℝ) ^ 2 - 512 * (k : ℝ) - 64) /
      (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))))
    (e * ((3 * (k : ℝ) + 1) * (26244 * (k : ℝ) ^ 4 + 11664 * (k : ℝ) ^ 3 + 756 * (k : ℝ) ^ 2 - 264 * (k : ℝ) - 64) /
      (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))))
    ((2 * (3 * (k : ℝ) + 1) ^ 2 / 3) * U (3 * k))
  have hadd : (1 + 120 + CU) / (k : ℝ) = 1 / (k : ℝ) + 120 / (k : ℝ) + CU / (k : ℝ) := by ring
  linarith only [ht1, ht2, ht3, htri, hadd]

lemma tendsto_mySR_mod2 :
    Tendsto (fun k : ℕ => mySR (3 * k + 2)) atTop (𝓝 (-(22 * Real.sqrt 3) / (81 * Real.pi))) := by
  obtain ⟨CU, hCUpos, hU⟩ := U_cubic_bound
  set c0 : ℝ := Real.sqrt 3 / (2 * Real.pi)
  have hc0pos : 0 < c0 := by positivity
  have hc0le : c0 ≤ 1 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    dsimp [c0]; rw [div_le_one (by positivity)]; linarith
  refine tendsto_of_abs_sub_le_div (C := 1 + 120 + CU) (N0 := 4) (by positivity) fun k hk => ?_
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hD : D (3 * k + 1) = A (3 * k + 1) + U (3 * k + 1) := by unfold U; ring
  have hadj := myAdj_mod2_shift (k - 1)
  have hksub1 : k - 1 + 1 = k := by omega
  rw [hksub1] at hadj
  have hcast1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
    linarith
  rw [hcast1, hD, A_mod1 k, q0_succ_ratio k] at hadj
  set e : ℝ := gSeq k - c0
  have he_lo : 0 ≤ e := (gSeq_sub_limit k hk1).1
  have he_hi : e ≤ 1 / (k : ℝ) ^ 3 := (gSeq_sub_limit k hk1).2
  have hq0 : q0 k = (c0 + e) * (81 * (k : ℝ) / (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) := by
    rw [q0_eq_gSeq_mul k hk1]; dsimp [e]; ring
  have hden_pos : (0 : ℝ) < 81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2) := by positivity
  have hdecomp : mySR (3 * k + 2) - -(22 * Real.sqrt 3) / (81 * Real.pi) =
      c0 * ((-1620 * (k : ℝ) ^ 2 - 248 * (k : ℝ) - 208) /
        (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))) +
      e * ((3 * (k : ℝ) + 2) * (26244 * (k : ℝ) ^ 4 + 20412 * (k : ℝ) ^ 3 + 2700 * (k : ℝ) ^ 2 + 348 * (k : ℝ) - 104) /
        (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))) -
      (2 * (3 * (k : ℝ) + 2) ^ 2 / 3) * U (3 * k + 1) := by
    unfold mySR
    rw [hadj, hq0]
    dsimp [c0]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp; ring
  rw [hdecomp]
  have ht1 : |c0 * ((-1620 * (k : ℝ) ^ 2 - 248 * (k : ℝ) - 208) /
      (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)))| ≤ 1 / (k : ℝ) := by
    rw [abs_mul, abs_of_pos hc0pos, abs_div, abs_of_pos hden_pos]
    have hnum : |-1620 * (k : ℝ) ^ 2 - 248 * (k : ℝ) - 208| ≤ 3000 * (k : ℝ) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith only [hk_ge1]
    have hden_ge : 6561 * (k : ℝ) ^ 3 ≤ 81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2) := by
      nlinarith only [hkpos]
    have hf : |-1620 * (k : ℝ) ^ 2 - 248 * (k : ℝ) - 208| /
        (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hkpos]; nlinarith only [hkpos, hnum, hden_ge]
    calc c0 * (|-1620 * (k : ℝ) ^ 2 - 248 * (k : ℝ) - 208| /
          (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)))
        ≤ 1 * (1 / (k : ℝ)) := mul_le_mul hc0le hf (by positivity) (by positivity)
      _ = 1 / (k : ℝ) := one_mul _
  have ht2 : |e * ((3 * (k : ℝ) + 2) * (26244 * (k : ℝ) ^ 4 + 20412 * (k : ℝ) ^ 3 + 2700 * (k : ℝ) ^ 2 + 348 * (k : ℝ) - 104) /
      (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)))| ≤ 120 / (k : ℝ) := by
    rw [abs_mul, abs_of_nonneg he_lo, abs_div, abs_of_pos hden_pos]
    have hk12 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk_ge1]
    have hk23 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith only [hk_ge1, hk12]
    have hk34 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by nlinarith only [hk_ge1, hk23]
    have hpoly_pos : 0 ≤ 26244 * (k : ℝ) ^ 4 + 20412 * (k : ℝ) ^ 3 + 2700 * (k : ℝ) ^ 2 + 348 * (k : ℝ) - 104 := by
      linarith only [hk_ge1, hk12, hk23, hk34]
    have hnum_pos : 0 ≤ (3 * (k : ℝ) + 2) * (26244 * (k : ℝ) ^ 4 + 20412 * (k : ℝ) ^ 3 + 2700 * (k : ℝ) ^ 2 + 348 * (k : ℝ) - 104) := by
      positivity
    rw [abs_of_nonneg hnum_pos]
    have hM_le : (3 * (k : ℝ) + 2) * (26244 * (k : ℝ) ^ 4 + 20412 * (k : ℝ) ^ 3 + 2700 * (k : ℝ) ^ 2 + 348 * (k : ℝ) - 104) /
        (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) ≤ 120 * (k : ℝ) ^ 2 := by
      rw [div_le_iff₀ hden_pos]
      have h1 : 3 * (k : ℝ) + 2 ≤ 6 * (k : ℝ) := by linarith only [hk_ge1]
      have h2 : 26244 * (k : ℝ) ^ 4 + 20412 * (k : ℝ) ^ 3 + 2700 * (k : ℝ) ^ 2 + 348 * (k : ℝ) - 104 ≤ 65000 * (k : ℝ) ^ 4 := by
        linarith only [hk_ge1, hk12, hk23, hk34]
      have h3 : (3 * (k : ℝ) + 2) * (26244 * (k : ℝ) ^ 4 + 20412 * (k : ℝ) ^ 3 + 2700 * (k : ℝ) ^ 2 + 348 * (k : ℝ) - 104) ≤
          (6 * (k : ℝ)) * (65000 * (k : ℝ) ^ 4) := mul_le_mul h1 h2 hpoly_pos (by positivity)
      have h4 : 6561 * (k : ℝ) ^ 3 ≤ 81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2) := by
        nlinarith only [hkpos]
      have h5 : 120 * (k : ℝ) ^ 2 * (6561 * (k : ℝ) ^ 3) ≤ 120 * (k : ℝ) ^ 2 * (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have hk5 : 0 ≤ (k : ℝ) ^ 5 := by positivity
      linarith only [h3, h5, hk5,
        show (6 * (k : ℝ)) * (65000 * (k : ℝ) ^ 4) = 390000 * (k : ℝ) ^ 5 by ring,
        show 120 * (k : ℝ) ^ 2 * (6561 * (k : ℝ) ^ 3) = 787320 * (k : ℝ) ^ 5 by ring]
    calc e * ((3 * (k : ℝ) + 2) * (26244 * (k : ℝ) ^ 4 + 20412 * (k : ℝ) ^ 3 + 2700 * (k : ℝ) ^ 2 + 348 * (k : ℝ) - 104) /
          (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2)))
        ≤ (1 / (k : ℝ) ^ 3) * (120 * (k : ℝ) ^ 2) := mul_le_mul he_hi hM_le (by positivity) (by positivity)
      _ = 120 / (k : ℝ) := by field_simp
  have ht3 : |(2 * (3 * (k : ℝ) + 2) ^ 2 / 3) * U (3 * k + 1)| ≤ CU / (k : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hUk := hU (3 * k + 1) (by omega)
    have hden3 : 27 * (k : ℝ) ^ 3 ≤ ((3 * k + 1 : ℕ) : ℝ) ^ 3 := by
      have h1 : 3 * (k : ℝ) ≤ ((3 * k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 3
      linarith
    have hU' : |U (3 * k + 1)| ≤ CU / (27 * (k : ℝ) ^ 3) :=
      hUk.trans (div_le_div_of_nonneg_left hCUpos.le (by positivity) hden3)
    have hcoeff : 2 * (3 * (k : ℝ) + 2) ^ 2 / 3 ≤ 27 * (k : ℝ) ^ 2 := by
      have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith only [hk4]
    calc (2 * (3 * (k : ℝ) + 2) ^ 2 / 3) * |U (3 * k + 1)|
        ≤ (27 * (k : ℝ) ^ 2) * (CU / (27 * (k : ℝ) ^ 3)) :=
          mul_le_mul hcoeff hU' (abs_nonneg _) (by positivity)
      _ = CU / (k : ℝ) := by field_simp
  have htri := abs_add_sub_le
    (c0 * ((-1620 * (k : ℝ) ^ 2 - 248 * (k : ℝ) - 208) /
      (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))))
    (e * ((3 * (k : ℝ) + 2) * (26244 * (k : ℝ) ^ 4 + 20412 * (k : ℝ) ^ 3 + 2700 * (k : ℝ) ^ 2 + 348 * (k : ℝ) - 104) /
      (81 * (k : ℝ) * (81 * (k : ℝ) ^ 2 + 18 * (k : ℝ) + 2))))
    ((2 * (3 * (k : ℝ) + 2) ^ 2 / 3) * U (3 * k + 1))
  have hadd : (1 + 120 + CU) / (k : ℝ) = 1 / (k : ℝ) + 120 / (k : ℝ) + CU / (k : ℝ) := by ring
  linarith only [ht1, ht2, ht3, htri, hadd]

end Arxiv2610

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_17046.main :=
  ⟨Arxiv2610.tendsto_mySR_mod0, Arxiv2610.tendsto_mySR_mod1, Arxiv2610.tendsto_mySR_mod2⟩
