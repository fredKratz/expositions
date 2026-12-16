import OMAStatements.S_oeis_a102237
import Mathlib

/-!
# OEIS A102237: for n > 5, 2^n is the least product of n primes that is a sum of n distinct primes

Credit: the short-interval prime bound (Nagura: a prime in (x, 6x/5] for every x at least 25),
namely the whole namespace `OMA.A102237Nagura` below, is copied unchanged from the merged proof
proofs/OeisA110835.conjecture.R2.H1.lean by its contributor TheLittleOne1234.

The representation of 2^n as a sum of n distinct primes is built from it by a descent with a
band invariant and a finite table of base cases (n = 6).
-/

namespace OMA.A102237Nagura

open Real Finset ArithmeticFunction

namespace Nagura

/-- `T N = log N!`. -/
noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

theorem psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
  simp [Chebyshev.psi, S]

theorem S_nonneg (N : ℕ) : 0 ≤ S N :=
  Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg

theorem divisors_eq_filter (m : ℕ) (hm : m ≠ 0) :
    m.divisors = (Ioc 0 m).filter (· ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, hm⟩

/-- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 : T (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) + T N := by
      simp only [T, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : ∀ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
        = Λ n * ((N / n : ℕ) : ℝ) + (if n ∣ N + 1 then Λ n else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [h1, ih, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← divisors_eq_filter (N + 1) (Nat.succ_ne_zero N), ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring

theorem T_div (N d : ℕ) (hd : 0 < d) :
    T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / d : ℕ) : ℝ) := by
  rw [T_eq]
  have hc : ∀ n, (N / d) / n = (N / n) / d := by
    intro n; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp_rw [hc]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N d)⟩
  · intro n hn hn'
    simp only [Finset.mem_Ioc, not_and, not_le] at hn hn'
    have : N / d < n := hn' hn.1
    rw [← hc, Nat.div_eq_of_lt this]
    simp

/-- Chebyshev's weight function. -/
def fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
  + ((k / 30 : ℕ) : ℤ)

theorem fC_nonneg (k : ℕ) : 0 ≤ fC k := by unfold fC; omega
theorem fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega
theorem fC_eq_one_a (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 5) : fC k = 1 := by unfold fC; omega
theorem fC_eq_one_b (k : ℕ) (h1 : 7 ≤ k) (h2 : k ≤ 9) : fC k = 1 := by unfold fC; omega

theorem fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
    - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
  unfold fC
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Chebyshev's combination. -/
noncomputable def C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)

theorem C_eq (N : ℕ) : C N = ∑ n ∈ Ioc 0 N, Λ n * (fC (N / n) : ℝ) := by
  rw [C, T_eq N, T_div N 2 (by norm_num), T_div N 3 (by norm_num), T_div N 5 (by norm_num),
    T_div N 30 (by norm_num), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [fC_cast]
  simp only [Nat.div_div_eq_div_mul]
  ring

theorem C_le_S (N : ℕ) : C N ≤ S N := by
  rw [C_eq, S]
  apply Finset.sum_le_sum
  intro n _
  have h1 : (fC (N / n) : ℝ) ≤ 1 := by exact_mod_cast fC_le_one (N / n)
  have h2 : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

theorem sum_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc a c, f n = ∑ n ∈ Ioc a b, f n + ∑ n ∈ Ioc b c, f n :=
  (Finset.sum_Ioc_consecutive f hab hbc).symm

theorem S_sub (a b : ℕ) (hab : a ≤ b) : S b - S a = ∑ n ∈ Ioc a b, Λ n := by
  rw [S, S, sum_split 0 a b (Nat.zero_le a) hab]; ring

/-- The telescoping comparison used for the upper bounds. -/
theorem S_upper_aux (N : ℕ) : (S N - S (N / 6)) + (S (N / 7) - S (N / 10)) ≤ C N := by
  have h10_7 : N / 10 ≤ N / 7 := Nat.div_le_div_left (by norm_num) (by norm_num)
  have h7_6 : N / 7 ≤ N / 6 := Nat.div_le_div_left (by norm_num) (by norm_num)
  have h6 : N / 6 ≤ N := Nat.div_le_self N 6
  rw [S_sub _ _ h6, S_sub _ _ h10_7, C_eq, sum_split 0 (N / 10) N (Nat.zero_le _) (h10_7.trans (h7_6.trans h6)),
    sum_split (N / 10) (N / 7) N h10_7 (h7_6.trans h6), sum_split (N / 7) (N / 6) N h7_6 h6]
  have hA : 0 ≤ ∑ n ∈ Ioc 0 (N / 10), Λ n * (fC (N / n) : ℝ) :=
    Finset.sum_nonneg fun n _ => mul_nonneg vonMangoldt_nonneg (by exact_mod_cast fC_nonneg _)
  have hC : 0 ≤ ∑ n ∈ Ioc (N / 7) (N / 6), Λ n * (fC (N / n) : ℝ) :=
    Finset.sum_nonneg fun n _ => mul_nonneg vonMangoldt_nonneg (by exact_mod_cast fC_nonneg _)
  have hB : ∑ n ∈ Ioc (N / 10) (N / 7), Λ n * (fC (N / n) : ℝ) = ∑ n ∈ Ioc (N / 10) (N / 7), Λ n := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn.1
    have k1 : 7 ≤ N / n := (Nat.le_div_iff_mul_le hn0).mpr (by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 7)).mp hn.2; linarith)
    have k2 : N / n < 10 := (Nat.div_lt_iff_lt_mul hn0).mpr (by
      have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 10)).mp hn.1; linarith)
    rw [fC_eq_one_b _ k1 (by omega)]; simp
  have hD : ∑ n ∈ Ioc (N / 6) N, Λ n * (fC (N / n) : ℝ) = ∑ n ∈ Ioc (N / 6) N, Λ n := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn.1
    have k1 : 1 ≤ N / n := Nat.div_pos hn.2 hn0
    have k2 : N / n < 6 := (Nat.div_lt_iff_lt_mul hn0).mpr (by
      have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 6)).mp hn.1; linarith)
    rw [fC_eq_one_a _ k1 (by omega)]; simp
  rw [hB, hD]
  linarith

theorem S_upper_aux1 (N : ℕ) : S N - S (N / 6) ≤ C N := by
  have := S_upper_aux N
  have : 0 ≤ S (N / 7) - S (N / 10) := by
    rw [S_sub _ _ (Nat.div_le_div_left (by norm_num) (by norm_num))]
    exact Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
  linarith

end Nagura

namespace Nagura

/-- `g y = y log y - y`. -/
noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

/-- Tangent-line inequality for the convex function `g`. -/
theorem g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + Real.log a * (b - a) ≤ g b := by
  unfold g
  rcases hb.eq_or_lt with rfl | hb
  · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have h2 : b * (1 - a / b) = b - a := by field_simp
    have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
    nlinarith

theorem g_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g y := by
  have := g_tangent (a := 1) one_pos hy
  simp [g] at this ⊢; linarith

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_ge (M : ℕ) : g M ≤ T M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g, T]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g T; linarith

theorem T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g T
  push_cast at h ⊢
  linarith

theorem log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem T_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    g ((N : ℝ) / d) - Real.log N ≤ T (N / d) := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyN : y ≤ N := by
    rw [hy]; exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hMge : y - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor y
    rwa [hy, Nat.floor_div_eq_div] at this
  have ht := g_tangent hy0 (Nat.cast_nonneg (N / d))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key : -Real.log N ≤ Real.log y * (((N / d : ℕ) : ℝ) - y) := by
    rcases le_or_gt 1 y with h1 | h1
    · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have hl2 : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
      nlinarith
    · have hl : Real.log y < 0 := Real.log_neg hy0 h1
      nlinarith
  have := T_ge (N / d)
  linarith

theorem T_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    T (N / d) ≤ g ((N : ℝ) / d) + Real.log N / 2 + 1 := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
  · rw [h0, T_zero]
    have := g_ge_neg_one y hy0.le
    linarith
  · have hM : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hpos
    have ht := g_tangent hM hy0.le
    have hl : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hl2 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N d)
    have h1 := T_le (N / d) hpos
    nlinarith

/-- Chebyshev's constant `A = log(2^{1/2} 3^{1/3} 5^{1/5} / 30^{1/30}) ≈ 0.92129`. -/
noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem g_comb (N : ℝ) (hN : 0 < N) :
    g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold g A
  rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num), h30]
  ring

theorem C_ge (N : ℕ) (hN : 1 ≤ N) : A * N - 5 / 2 * Real.log N - 3 ≤ C N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_ge N
  have a2 := T_div_le N 2 hN (by norm_num)
  have a3 := T_div_le N 3 hN (by norm_num)
  have a5 := T_div_le N 5 hN (by norm_num)
  have a30 := T_div_ge N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

theorem C_le (N : ℕ) (hN : 1 ≤ N) : C N ≤ A * N + 4 * Real.log N + 2 := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_le N hN
  have a2 := T_div_ge N 2 hN (by norm_num)
  have a3 := T_div_ge N 3 hN (by norm_num)
  have a5 := T_div_ge N 5 hN (by norm_num)
  have a30 := T_div_le N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

/-- Chebyshev's lower bound, explicit: `ψ(N) ≥ A N - (5/2) log N - 3`. -/
theorem S_ge (N : ℕ) : A * N - 5 / 2 * Real.log N - 3 ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  · exact (C_ge N hN).trans (C_le_S N)

end Nagura

namespace Nagura

theorem log2_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
theorem log2_lt : Real.log 2 < (0.6932 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)

theorem log3_ge : 19 / 12 * Real.log 2 ≤ Real.log 3 := by
  have h : Real.log ((2 : ℝ) ^ 19) ≤ Real.log ((3 : ℝ) ^ 12) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

theorem log3_le : Real.log 3 ≤ 65 / 41 * Real.log 2 := by
  have h : Real.log ((3 : ℝ) ^ 41) ≤ Real.log ((2 : ℝ) ^ 65) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

theorem log5_ge : 65 / 28 * Real.log 2 ≤ Real.log 5 := by
  have h : Real.log ((2 : ℝ) ^ 65) ≤ Real.log ((5 : ℝ) ^ 28) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

theorem log5_le : Real.log 5 ≤ 7 / 3 * Real.log 2 := by
  have h : Real.log ((5 : ℝ) ^ 3) ≤ Real.log ((2 : ℝ) ^ 7) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

theorem A_ge : (0.92 : ℝ) ≤ A := by
  unfold A; nlinarith [log2_gt, log3_ge, log5_ge]

theorem A_le : A ≤ (0.93 : ℝ) := by
  unfold A; nlinarith [log2_lt, log3_le, log5_le, log2_gt]

theorem A_nonneg : 0 ≤ A := le_trans (by norm_num) A_ge

theorem sqrt_le_mul (m : ℝ) (N : ℝ) (k : ℝ) (hk : 0 ≤ k) (h : m ≤ k ^ 2 * N) :
    Real.sqrt m ≤ k * Real.sqrt N := by
  rcases le_or_gt 0 N with hN | hN
  · rw [show k * Real.sqrt N = Real.sqrt (k ^ 2 * N) by
      rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]]
    exact Real.sqrt_le_sqrt h
  · have : m ≤ 0 := by nlinarith [sq_nonneg k]
    rw [Real.sqrt_eq_zero'.mpr this]
    exact mul_nonneg hk (Real.sqrt_nonneg _)

theorem log_le_two_sqrt (N : ℕ) (hN : 1 ≤ N) : Real.log N ≤ 2 * (Real.sqrt N - 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsq : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0.le).symm
  have := Real.log_le_sub_one_of_pos hs
  calc Real.log N = Real.log (Real.sqrt N ^ 2) := by rw [← hsq]
    _ = 2 * Real.log (Real.sqrt N) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ 2 * (Real.sqrt N - 1) := by linarith

theorem cast_div_le' (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

theorem cast_div_gt (N d : ℕ) : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
  have := Nat.sub_one_lt_floor ((N : ℝ) / d)
  rwa [Nat.floor_div_eq_div] at this

/-- Chebyshev's upper bound, explicit: `ψ(N) ≤ (6/5) A N + 14 √N`. -/
theorem S_le_U1 (N : ℕ) : S N ≤ 6 / 5 * A * N + 14 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
  have hc := C_le N hN
  have hs := S_upper_aux1 N
  have hm : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := cast_div_le' N 6; push_cast at this; exact this
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ 41 / 100 * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlog := log_le_two_sqrt N hN
  have hA := mul_le_mul_of_nonneg_left hm A_nonneg
  nlinarith [Real.sqrt_nonneg (N : ℝ)]

/-- Bootstrapped upper bound: `ψ(N) ≤ (1026/875) A N + 30 √N`, and `1026/875 < 6/5`. -/
theorem S_le_U2 (N : ℕ) : S N ≤ 1026 / 875 * A * N + 30 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
  have hl7 := S_ge (N / 7)
  have hu10 := S_le_U1 (N / 10)
  have hc := C_le N hN
  have hs := S_upper_aux N
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := cast_div_le' N 6; push_cast at this; exact this
  have m7 : (N : ℝ) / 7 - 1 < ((N / 7 : ℕ) : ℝ) := by
    have := cast_div_gt N 7; push_cast at this; exact this
  have m10 : ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) / 10 := by
    have := cast_div_le' N 10; push_cast at this; exact this
  have sq6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ 41 / 100 * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have sq10 : Real.sqrt ((N / 10 : ℕ) : ℝ) ≤ 317 / 1000 * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have l7 : Real.log ((N / 7 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 7)
  have hlog := log_le_two_sqrt N hN
  have a6 := mul_le_mul_of_nonneg_left m6 A_nonneg
  have a7 := mul_le_mul_of_nonneg_left m7.le A_nonneg
  have a10 := mul_le_mul_of_nonneg_left m10 A_nonneg
  have hAle := A_le
  nlinarith [Real.sqrt_nonneg (N : ℝ)]

theorem theta_eq_of_no_prime (N M : ℕ) (hNM : N ≤ M) (h : ∀ p, p.Prime → N < p → M < p) :
    Chebyshev.theta M = Chebyshev.theta N := by
  unfold Chebyshev.theta
  simp only [Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hpM⟩, hp⟩
    refine ⟨⟨h0, ?_⟩, hp⟩
    by_contra hc
    push_neg at hc
    exact absurd hpM (not_le.mpr (h p hp hc))
  · rintro ⟨⟨h0, hpN⟩, hp⟩
    exact ⟨⟨h0, hpN.trans hNM⟩, hp⟩

/-- Nagura's theorem for large `N` (`N ≥ 9 · 10^6`). -/
theorem nagura_large (N : ℕ) (hN : 9000000 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 5 * p ≤ 6 * N := by
  by_contra hcon
  push_neg at hcon
  set M := 6 * N / 5 with hMdef
  have hNM : N ≤ M := by omega
  have hth : Chebyshev.theta M = Chebyshev.theta N :=
    theta_eq_of_no_prime N M hNM (fun p hp hlt => by have := hcon p hp hlt; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h1 := Chebyshev.psi_sub_theta_le hM1
  have h2 := Chebyshev.theta_le_psi (N : ℝ)
  rw [psi_nat] at h1 h2
  have hL := S_ge M
  have hU := S_le_U2 N
  -- real-number bookkeeping
  have hN0 : (9000000 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Real.sqrt (N : ℝ) with hs
  have hsN : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hs3 : (3000 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hMle : (M : ℝ) ≤ 6 / 5 * N := by
    have : 5 * M ≤ 6 * N := by omega
    have : (5 : ℝ) * M ≤ 6 * N := by exact_mod_cast this
    linarith
  have hMge : (6 * N - 4 : ℝ) / 5 ≤ M := by
    have : 6 * N ≤ 5 * M + 4 := by omega
    have : (6 : ℝ) * N ≤ 5 * M + 4 := by exact_mod_cast this
    linarith
  have hsqM : Real.sqrt (M : ℝ) ≤ 10955 / 10000 * s :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  -- log M ≤ log 2 + 2 log s ≤ 0.7 + 2 (log 3000 + s/3000 - 1)
  have hlogM2 : Real.log M ≤ Real.log 2 + Real.log N := by
    have : M ≤ 2 * N := by omega
    have h := log_nat_mono this
    push_cast at h
    rwa [Real.log_mul (by norm_num) (by positivity)] at h
  have hspos : 0 < s := by linarith
  have hlogN : Real.log N = 2 * Real.log s := by
    rw [hsN, Real.log_pow]; push_cast; ring
  have hlog3000 : Real.log 3000 ≤ 12 * Real.log 2 := by
    have h : Real.log (3000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 12) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at h
  have hlogs : Real.log s ≤ Real.log 3000 + (s / 3000 - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 3000 by positivity)
    rw [Real.log_div hspos.ne' (by norm_num)] at h
    linarith
  have hlogMb : Real.log M ≤ 1534 / 100 + s / 1500 := by
    have := log2_lt
    nlinarith
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hprod : Real.sqrt (M : ℝ) * Real.log M ≤ (10955 / 10000 * s) * (1534 / 100 + s / 1500) :=
    mul_le_mul hsqM hlogMb hlogM0 (by positivity)
  have hAM := mul_le_mul_of_nonneg_left hMge A_nonneg
  have hA := A_ge
  have hAN : 0.92 * (N : ℝ) ≤ A * N := mul_le_mul_of_nonneg_right hA (by linarith)
  have hss : 3000 * s ≤ s * s := by nlinarith
  rw [hsN] at hAN hAM hU
  nlinarith

end Nagura

namespace Nagura

/-- `Good x`: there is a prime `p` with `x < p ≤ 6x/5`. -/
def Good (x : ℕ) : Prop := ∃ p, p.Prime ∧ x < p ∧ 5 * p ≤ 6 * x

/-- `chainOK a l`: each element of `l` is at most `6/5` of its predecessor (starting from `a`). -/
def chainOK : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (5 * b ≤ 6 * a) && chainOK b t

theorem chain_cover (l : List ℕ) : ∀ a : ℕ, (∀ p ∈ l, p.Prime) → chainOK a l = true →
    ∀ x, a ≤ x → (∃ p ∈ l, x < p) → Good x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, by omega⟩
    · push_neg at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

/-- The chain of primes `29, 31, 37, …, 10485721`, each at most `6/5` of the previous. -/
def primeChain : List ℕ := [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409, 487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981, 7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051, 63659, 76387, 91639, 109961, 131947, 158329, 189989, 227977, 273569, 328277, 393931, 472711, 567209, 680633, 816743, 980081, 1176089, 1411297, 1693553, 2032253, 2438693, 2926421, 3511693, 4214009, 5056781, 6068137, 7281751, 8738101, 10485721]

theorem primeChain_prime : ∀ p ∈ primeChain, p.Prime := by
  simp only [primeChain, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem primeChain_chain : chainOK 25 primeChain = true := by decide

theorem nagura_small (x : ℕ) (h1 : 25 ≤ x) (h2 : x < 9000000) : Good x :=
  chain_cover primeChain 25 primeChain_prime primeChain_chain x h1
    ⟨10485721, by simp [primeChain], by omega⟩

/-- **Nagura (1952).** For every natural number `x ≥ 25` there is a prime `p`
with `x < p` and `5 p ≤ 6 x`, i.e. `x < p ≤ 6x/5`. -/
theorem nagura (x : ℕ) (hx : 25 ≤ x) : ∃ p, p.Prime ∧ x < p ∧ 5 * p ≤ 6 * x := by
  rcases lt_or_ge x 9000000 with h | h
  · exact nagura_small x hx h
  · exact nagura_large x h

end Nagura

end OMA.A102237Nagura

namespace OMA.A102237Aux

/-- Every nonzero `m` satisfies `2 ^ Ω m ≤ m`. -/
theorem two_pow_cardFactors_le {m : ℕ} (hm : m ≠ 0) :
    2 ^ ArithmeticFunction.cardFactors m ≤ m := by
  rw [ArithmeticFunction.cardFactors_apply]
  have key : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.prod_cons, pow_succ]
      have h1 : 2 ≤ a := hl a (by simp)
      have h2 := ih (fun p hp => hl p (by simp [hp]))
      calc 2 ^ t.length * 2 ≤ t.prod * a := Nat.mul_le_mul h2 h1
        _ = a * t.prod := by ring
  have := key m.primeFactorsList (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rwa [Nat.prod_primeFactorsList hm] at this

/-- Base table: for `64 ≤ R ≤ 108`, six distinct primes, each at most `2R/3`, summing to `R`. -/
def tab : ℕ → List ℕ
  | 64 => [3, 5, 7, 13, 17, 19]
  | 65 => [2, 3, 5, 7, 11, 37]
  | 66 => [3, 5, 7, 11, 17, 23]
  | 67 => [2, 3, 5, 7, 13, 37]
  | 68 => [3, 5, 7, 11, 13, 29]
  | 69 => [2, 3, 5, 7, 11, 41]
  | 70 => [3, 5, 7, 11, 13, 31]
  | 71 => [2, 3, 5, 7, 11, 43]
  | 72 => [3, 5, 7, 11, 17, 29]
  | 73 => [2, 3, 5, 7, 13, 43]
  | 74 => [3, 5, 7, 11, 17, 31]
  | 75 => [2, 3, 5, 7, 11, 47]
  | 76 => [3, 5, 7, 11, 13, 37]
  | 77 => [2, 3, 5, 7, 13, 47]
  | 78 => [3, 5, 7, 11, 23, 29]
  | 79 => [2, 3, 5, 7, 19, 43]
  | 80 => [3, 5, 7, 11, 13, 41]
  | 81 => [2, 3, 5, 7, 11, 53]
  | 82 => [3, 5, 7, 11, 13, 43]
  | 83 => [2, 3, 5, 7, 13, 53]
  | 84 => [3, 5, 7, 11, 17, 41]
  | 85 => [2, 3, 5, 7, 31, 37]
  | 86 => [3, 5, 7, 11, 13, 47]
  | 87 => [2, 3, 5, 7, 17, 53]
  | 88 => [3, 5, 7, 11, 19, 43]
  | 89 => [2, 3, 5, 7, 13, 59]
  | 90 => [3, 5, 7, 11, 17, 47]
  | 91 => [2, 3, 5, 7, 31, 43]
  | 92 => [3, 5, 7, 11, 13, 53]
  | 93 => [2, 3, 5, 7, 17, 59]
  | 94 => [3, 5, 7, 11, 31, 37]
  | 95 => [2, 3, 5, 7, 17, 61]
  | 96 => [3, 5, 7, 11, 17, 53]
  | 97 => [2, 3, 5, 7, 19, 61]
  | 98 => [3, 5, 7, 11, 13, 59]
  | 99 => [2, 3, 5, 7, 23, 59]
  | 100 => [3, 5, 7, 11, 13, 61]
  | 101 => [2, 3, 5, 7, 17, 67]
  | 102 => [3, 5, 7, 11, 17, 59]
  | 103 => [2, 3, 5, 7, 19, 67]
  | 104 => [3, 5, 7, 11, 17, 61]
  | 105 => [2, 3, 5, 7, 29, 59]
  | 106 => [3, 5, 7, 11, 13, 67]
  | 107 => [2, 3, 5, 7, 19, 71]
  | 108 => [3, 5, 7, 11, 23, 59]
  | _ => []

/-- The primes used in the table. -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  simp only [smallPrimes, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

/-- The table row for `R` is valid. -/
def rowOK (R : ℕ) : Bool :=
  decide ((tab R).length = 6) && decide (tab R).Nodup && decide ((tab R).sum = R) &&
    (tab R).all (fun p => decide (p ∈ smallPrimes) && decide (3 * p ≤ 2 * R))

theorem tab_all : (List.range' 64 45).all rowOK = true := by decide

theorem base (R B : ℕ) (h1 : 64 ≤ R) (h2 : R ≤ 108) (h3 : 2 * R < 3 * B) :
    ∃ S : Finset ℕ, S.card = 6 ∧ (∀ p ∈ S, p.Prime ∧ p < B) ∧ ∑ p ∈ S, p = R := by
  have hok : rowOK R = true :=
    List.all_eq_true.mp tab_all R (List.mem_range'_1.mpr ⟨h1, by omega⟩)
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨hlen, hnd⟩, hsum⟩, hall⟩ := hok
  refine ⟨(tab R).toFinset, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnd, hlen]
  · intro p hp
    rw [List.mem_toFinset] at hp
    have h := hall p hp
    exact ⟨smallPrimes_prime p h.1, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hsum

/-- The descent: every `R` in the band `[2^j, 1.7 * 2^j)` is a sum of `j` distinct primes below
any `B` with `2R < 3B`. -/
theorem desc (j : ℕ) (hj : 6 ≤ j) : ∀ R B : ℕ, 10 * 2 ^ j ≤ 10 * R → 10 * R < 17 * 2 ^ j →
    2 * R < 3 * B →
    ∃ S : Finset ℕ, S.card = j ∧ (∀ p ∈ S, p.Prime ∧ p < B) ∧ ∑ p ∈ S, p = R := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro R B h1 h2 h3
    norm_num at h1 h2
    exact base R B (by omega) (by omega) h3
  | succ j hj ih =>
    intro R B h1 h2 h3
    have ht : 64 ≤ 2 ^ j := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    rw [pow_succ] at h1 h2
    generalize 2 ^ j = t at ht h1 h2 ih
    obtain ⟨p, hp, hpR, hpB, h1', h2', h3'⟩ : ∃ p, p.Prime ∧ p < R ∧ 3 * p < 2 * R ∧
        10 * t ≤ 10 * (R - p) ∧ 10 * (R - p) < 17 * t ∧ 2 * (R - p) < 3 * p := by
      rcases lt_or_ge (10 * R) (28 * t) with hU | hD
      · obtain ⟨p, hp, hx, h5⟩ := OMA.A102237Nagura.Nagura.nagura ((2 * R + 4) / 5) (by omega)
        exact ⟨p, hp, by omega, by omega, by omega, by omega, by omega⟩
      · obtain ⟨p, hp, hx, h5⟩ := OMA.A102237Nagura.Nagura.nagura ((13 * R + 24) / 25) (by omega)
        exact ⟨p, hp, by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨S', hcard, hmem, hsum⟩ := ih (R - p) p h1' h2' h3'
    have hpS : p ∉ S' := fun h => lt_irrefl p (hmem p h).2
    refine ⟨insert p S', ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hpS, hcard]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨hp, by omega⟩
      · exact ⟨(hmem q hq).1, by have := (hmem q hq).2; omega⟩
    · rw [Finset.sum_insert hpS, hsum]
      omega

/-- `2 ^ n` is a sum of `n` distinct primes for every `n > 5`. -/
theorem rep (n : ℕ) (hn : 5 < n) :
    ∃ S : Finset ℕ, S.card = n ∧ (∀ p ∈ S, p.Prime) ∧ ∑ p ∈ S, p = 2 ^ n := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  obtain ⟨S, h1, h2, h3⟩ := desc n (by omega) (2 ^ n) (2 ^ n) le_rfl (by omega) (by omega)
  exact ⟨S, h1, fun p hp => (h2 p hp).1, h3⟩

end OMA.A102237Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a102237.main := by
  intro n hn
  refine ⟨⟨ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two,
    OMA.A102237Aux.rep n hn⟩, ?_⟩
  rintro m ⟨hΩ, -⟩
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hΩ
    omega
  have := OMA.A102237Aux.two_pow_cardFactors_le hm
  rwa [hΩ] at this
