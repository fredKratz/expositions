import OMAStatements.S_mse_997604

/-!
An alternative elementary proof of the rational-square classification.

Mapika's original mathematical proof and Lean reduction
(`reductions/mse-997604.R1.lean`, commit 7402f1c90c) supply the local
obstruction and the finite coverage. That proof uses Theorem 1.2 of
Bennett, Martin, O'Bryant and Rechnitzer, *Explicit bounds for primes in
arithmetic progressions* (https://arxiv.org/abs/1802.00085).
Original proof:
https://github.com/Mapika/open-math-agents/blob/935e2b69c3b7c9069b67019243a383c4534f7d93/research/square-reciprocal-sums/proof.md

This proof uses Neon's exact period-360 kernel with the ordinary Chebyshev
functions and a bound on the contribution from proper prime powers.
ChatGPT developed the initial local-obstruction and Chebyshev-kernel approach
and consolidated and checked the finite data. Neon developed the period-360
kernel and a unified local obstruction in the earlier argument. Gemini
supplied the inductive divisor-sum reindexing. Claude contributed the
extension at p = 5 and a normalized p-adic formulation to the earlier
argument. The prime-only proof below uses Mapika's local obstruction
extended to both residues. Codex implemented, assembled and locally verified
the unconditional Lean formalisation.
-/

namespace HarmonicStage1

open Finset
open scoped ArithmeticFunction

-- Gemini's induction on the upper endpoint, using the increment in Nat.succ_div.
theorem sum_Ioc_sum_divisors_eq {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (m : ℕ) :
    ∑ i ∈ Ioc 0 m, ∑ d ∈ i.divisors, f d (i / d) =
      ∑ d ∈ Ioc 0 m, ∑ r ∈ Ioc 0 (m / d), f d r := by
  induction m with
  | zero => simp
  | succ m ih =>
    have increment (d : ℕ) :
        (∑ r ∈ Ioc 0 ((m + 1) / d), f d r) =
          (∑ r ∈ Ioc 0 (m / d), f d r) +
            if d ∣ m + 1 then f d ((m + 1) / d) else 0 := by
      by_cases hd : d ∣ m + 1
      · have hdiv : (m + 1) / d = m / d + 1 := by
          rw [Nat.succ_div, if_pos hd]
        rw [if_pos hd, hdiv, sum_Ioc_succ_top (Nat.zero_le _)]
      · simp [Nat.succ_div, hd]
    have divisors_eq : (Ioc 0 (m + 1)).filter (fun d => d ∣ m + 1) =
        (m + 1).divisors := by
      ext d
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, Nat.succ_ne_zero m⟩,
        fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.succ_pos m),
          Nat.le_of_dvd (Nat.succ_pos m) h.1⟩, h.1⟩⟩
    rw [sum_Ioc_succ_top (Nat.zero_le m), ih]
    simp_rw [increment]
    rw [sum_add_distrib, ← sum_filter, divisors_eq]
    rw [sum_Ioc_succ_top (Nat.zero_le m)]
    simp [Nat.div_eq_of_lt (Nat.lt_succ_self m)]

theorem vonMangoldt_weighted_convolution (g : ℕ → ℝ)
    (hmul : ∀ a b, g (a * b) = g a * g b) (m : ℕ) :
    ∑ i ∈ Ioc 0 m, g i * Real.log i =
      ∑ d ∈ Ioc 0 m, (Λ d * g d) * (∑ r ∈ Ioc 0 (m / d), g r) := by
  calc
    _ = ∑ i ∈ Ioc 0 m, ∑ d ∈ i.divisors, (Λ d * g d) * g (i / d) := by
      apply sum_congr rfl
      intro i _
      rw [← ArithmeticFunction.vonMangoldt_sum, mul_sum]
      apply sum_congr rfl
      intro d hd
      have hg : g i = g d * g (i / d) := by
        rw [← hmul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
      rw [hg]
      ring
    _ = ∑ d ∈ Ioc 0 m, ∑ r ∈ Ioc 0 (m / d), (Λ d * g d) * g r :=
      sum_Ioc_sum_divisors_eq (fun d r => (Λ d * g d) * g r) m
    _ = _ := by simp_rw [mul_sum]

theorem vonMangoldt_log_convolution (m : ℕ) :
    ∑ i ∈ Ioc 0 m, Real.log i =
      ∑ d ∈ Ioc 0 m, Λ d * (↑(m / d) : ℝ) := by
  simpa using vonMangoldt_weighted_convolution (fun _ => 1) (by simp) m

theorem sum_Ioc_linear_combo (s : Finset ℕ) (c w h : ℕ → ℝ)
    (hh0 : h 0 = 0) (n : ℕ) :
    ∑ d ∈ Ioc 0 n, w d * (∑ j ∈ s, c j * h (n / d / j)) =
      ∑ j ∈ s, c j * (∑ d ∈ Ioc 0 (n / j), w d * h ((n / j) / d)) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ d ∈ Ioc 0 n, c j * (w d * h ((n / j) / d)) := by
      apply sum_congr rfl
      intro d _
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm d j]
      ring
    _ = _ := by
      symm
      apply sum_subset
      · intro d hd
        rw [mem_Ioc] at hd ⊢
        exact ⟨hd.1, hd.2.trans (Nat.div_le_self n j)⟩
      · intro d hd hsmall
        rw [mem_Ioc] at hd hsmall
        have hlt : n / j < d := by omega
        simp [Nat.div_eq_of_lt hlt, hh0]

end HarmonicStage1

namespace HarmonicSquareKernel

open Finset

def chi (n : ℕ) : ℤ :=
  match n % 5 with
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 4 => 1
  | _ => 0

def C (n : ℕ) : ℤ :=
  match n % 5 with
  | 1 => 1
  | 3 => -1
  | _ => 0

theorem chi_mod (n : ℕ) : chi (n % 5) = chi n := by
  simp [chi]

theorem C_mod (n : ℕ) : C (n % 5) = C n := by
  simp [C]

theorem chi_mul (m n : ℕ) : chi (m * n) = chi m * chi n := by
  have table : ∀ x y : Fin 5, chi (x.val * y.val) = chi x.val * chi y.val := by decide
  have h := table ⟨m % 5, Nat.mod_lt _ (by decide)⟩ ⟨n % 5, Nat.mod_lt _ (by decide)⟩
  change chi (m % 5 * (n % 5)) = chi (m % 5) * chi (n % 5) at h
  rw [chi_mod, chi_mod] at h
  exact (by unfold chi; rw [Nat.mul_mod m n 5] : chi (m * n) = chi (m % 5 * (n % 5))).trans h

theorem C_zero : C 0 = 0 := by decide

theorem C_succ (n : ℕ) : C (n + 1) = C n + chi (n + 1) := by
  have table : ∀ x : Fin 5, C (x.val + 1) = C x.val + chi (x.val + 1) := by decide
  have step : (n % 5 + 1) % 5 = (n + 1) % 5 := Nat.mod_add_mod n 5 1
  have h := table ⟨n % 5, Nat.mod_lt _ (by decide)⟩
  change C (n % 5 + 1) = C (n % 5) + chi (n % 5 + 1) at h
  have hC : C (n % 5 + 1) = C (n + 1) := by simp only [C, step]
  have hchi : chi (n % 5 + 1) = chi (n + 1) := by simp only [chi, step]
  simpa only [hC, hchi, C_mod] using h

theorem C_eq_sum (n : ℕ) : C n = ∑ i ∈ Ioc 0 n, chi i := by
  induction n with
  | zero => simp [C_zero]
  | succ n ih => rw [C_succ, sum_Ioc_succ_top (Nat.zero_le n), ih]

theorem chi_values (n : ℕ) : chi n = -1 ∨ chi n = 0 ∨ chi n = 1 := by
  have table : ∀ x : Fin 5, chi x.val = -1 ∨ chi x.val = 0 ∨ chi x.val = 1 := by decide
  simpa only [chi_mod] using table ⟨n % 5, Nat.mod_lt _ (by decide)⟩

theorem C_abs_le_one (n : ℕ) : |C n| ≤ 1 := by
  have table : ∀ x : Fin 5, |C x.val| ≤ 1 := by decide
  simpa only [C_mod] using table ⟨n % 5, Nat.mod_lt _ (by decide)⟩

-- Neon's exact period-360 coefficients.
def aSupport : Finset ℕ := {2, 3, 4, 9, 10, 15, 18, 20, 24, 36, 40, 72, 120, 180, 360}
def bSupport : Finset ℕ := {2, 3, 4, 9, 12, 18, 24, 36}

def a : ℕ → ℤ
  | 2 | 9 | 15 | 24 | 36 | 40 | 180 => 1
  | 3 | 4 | 10 | 18 | 20 | 72 => -1
  | 120 => 2
  | 360 => 3
  | _ => 0

def b : ℕ → ℤ
  | 3 | 9 | 18 => 1
  | 2 | 4 | 24 | 36 => -1
  | 12 => -2
  | _ => 0

def A (t : ℕ) : ℤ := ∑ j ∈ aSupport, a j * (↑(t / j) : ℤ)
def B (t : ℕ) : ℤ := ∑ j ∈ bSupport, b j * C (t / j)

theorem balance : (∑ j ∈ aSupport, a j * (↑(360 / j) : ℤ)) = 0 := by decide

theorem a_support_arithmetic (j : ℕ) (hj : j ∈ aSupport) : 0 < j ∧ j ∣ 360 := by
  have table : ∀ j ∈ aSupport, 0 < j ∧ j ∣ 360 := by decide
  exact table j hj

theorem b_support_arithmetic (j : ℕ) (hj : j ∈ bSupport) :
    0 < j ∧ j ∣ 360 ∧ 5 ∣ 360 / j := by
  have table : ∀ j ∈ bSupport, 0 < j ∧ j ∣ 360 ∧ 5 ∣ 360 / j := by decide
  exact table j hj

private theorem div_shift (t k j : ℕ) (hj : 0 < j) (hd : j ∣ 360) :
    (t + 360 * k) / j = t / j + (360 / j) * k := by
  calc
    _ = (t + j * ((360 / j) * k)) / j := by rw [← Nat.mul_assoc, Nat.mul_div_cancel' hd]
    _ = _ := Nat.add_mul_div_left _ _ hj

theorem A_add_periods (t k : ℕ) : A (t + 360 * k) = A t := by
  unfold A
  calc
    _ = ∑ j ∈ aSupport, (a j * (↑(t / j) : ℤ) + (a j * (↑(360 / j) : ℤ)) * (k : ℤ)) := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨hpos, hdvd⟩ := a_support_arithmetic j hj
      rw [div_shift t k j hpos hdvd, Nat.cast_add, Nat.cast_mul]
      ring
    _ = _ := by rw [sum_add_distrib, ← sum_mul, balance, zero_mul, add_zero]

theorem B_add_periods (t k : ℕ) : B (t + 360 * k) = B t := by
  unfold B
  apply sum_congr rfl
  intro j hj
  obtain ⟨hpos, hdvd, r, hr⟩ := b_support_arithmetic j hj
  rw [div_shift t k j hpos hdvd, hr, Nat.mul_assoc]
  simp only [C, Nat.add_mul_mod_self_left]

theorem A_periodic (t : ℕ) : A (t + 360) = A t := by simpa using A_add_periods t 1
theorem B_periodic (t : ℕ) : B (t + 360) = B t := by simpa using B_add_periods t 1

theorem A_mod (t : ℕ) : A t = A (t % 360) := by
  simpa only [Nat.mod_add_div] using A_add_periods (t % 360) (t / 360)

theorem B_mod (t : ℕ) : B t = B (t % 360) := by
  simpa only [Nat.mod_add_div] using B_add_periods (t % 360) (t / 360)

private def KernelCertificate (t : ℕ) : Prop :=
  if t = 2 then A t = 1 ∧ B t = -1 else A t + B t ≤ 0 ∧ A t - B t ≤ 0

private instance kernelCertificateDecidable (t : ℕ) : Decidable (KernelCertificate t) := by
  unfold KernelCertificate
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem certificate_blocks (block : Fin 6) :
    ∀ i : Fin 60, KernelCertificate (60 * block.val + i.val) := by
  fin_cases block <;> decide +kernel

theorem kernel_finite (t : ℕ) (ht : t < 360) :
    if t = 2 then A t = 1 ∧ B t = -1 else A t + B t ≤ 0 ∧ A t - B t ≤ 0 := by
  have hb : t / 60 < 6 := by omega
  have hi : t % 60 < 60 := Nat.mod_lt _ (by decide)
  have h := certificate_blocks ⟨t / 60, hb⟩ ⟨t % 60, hi⟩
  change KernelCertificate (60 * (t / 60) + t % 60) at h
  rwa [Nat.div_add_mod] at h

theorem kernel_mod (t : ℕ) :
    if t % 360 = 2 then A t = 1 ∧ B t = -1 else A t + B t ≤ 0 ∧ A t - B t ≤ 0 := by
  rw [A_mod t, B_mod t]
  exact kernel_finite _ (Nat.mod_lt _ (by decide))

theorem kernel_at_two : A 2 = 1 ∧ B 2 = -1 := by decide

theorem kernel_nonpos (t : ℕ) (ht : t % 360 ≠ 2) (e : ℤ) (he : -1 ≤ e ∧ e ≤ 1) :
    A t + e * B t ≤ 0 := by
  have h : A t + B t ≤ 0 ∧ A t - B t ≤ 0 := by simpa only [if_neg ht] using kernel_mod t
  have cases : e = -1 ∨ e = 0 ∨ e = 1 := by omega
  rcases cases with rfl | rfl | rfl <;> simp <;> omega

theorem kernel_le_two (t : ℕ) (e : ℤ) (he : -1 ≤ e ∧ e ≤ 1) : A t + e * B t ≤ 2 := by
  by_cases ht : t % 360 = 2
  · obtain ⟨ha, hb⟩ : A t = 1 ∧ B t = -1 := by simpa only [if_pos ht] using kernel_mod t
    rw [ha, hb]
    omega
  · exact (kernel_nonpos t ht e he).trans (by decide)

theorem a_norm : (∑ j ∈ aSupport, |a j|) = 18 := by decide
theorem b_norm : (∑ j ∈ bSupport, |b j|) = 9 := by decide

theorem a_factorization (j : ℕ) (hj : j ∈ aSupport) :
    j = 2 ^ (j.factorization 2) * 3 ^ (j.factorization 3) * 5 ^ (j.factorization 5) := by
  have table : ∀ j ∈ aSupport,
      j = 2 ^ (j.factorization 2) * 3 ^ (j.factorization 3) * 5 ^ (j.factorization 5) := by decide +kernel
  exact table j hj

def logExponent (p : ℕ) : ℤ :=
  ∑ j ∈ aSupport, -a j * (↑(360 / j) : ℤ) * (↑(j.factorization p) : ℤ)

theorem log_exponents : logExponent 2 = -16 ∧ logExponent 3 = 15 ∧ logExponent 5 = 10 := by decide +kernel

theorem log_certificate : (2 : ℕ)^46 < 3^15 * 5^10 := by decide


end HarmonicSquareKernel

namespace HarmonicPrimeCover

open Finset HarmonicSquareKernel

noncomputable def F (m : ℕ) : ℝ := ∑ i ∈ Ioc 0 m, Real.log i
noncomputable def G (m : ℕ) : ℝ := ∑ i ∈ Ioc 0 m, (chi i : ℝ) * Real.log i
noncomputable def h (x : ℝ) : ℝ := x * Real.log x - x
noncomputable def H (m : ℕ) : ℝ := G m - (C m : ℝ) * Real.log m

private theorem h_increment {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) * Real.log x ≤ h y - h x ∧ h y - h x ≤ (y - x) * Real.log y := by
  have hy := hx.trans_le hxy
  have hq := div_pos hy hx
  have hinv : (y / x)⁻¹ = x / y := inv_div y x
  have hlo := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hq) hy.le
  have hup := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) hx.le
  rw [hinv, Real.log_div hy.ne' hx.ne'] at hlo
  rw [Real.log_div hy.ne' hx.ne'] at hup
  have hxdiv : y * (x / y) = x := by field_simp
  have hydiv : x * (y / x) = y := by field_simp
  rw [mul_sub, mul_one, hxdiv] at hlo
  rw [mul_sub x (y / x) 1, hydiv, mul_one] at hup
  unfold h
  constructor <;> linarith only [hlo, hup]

private theorem F_succ (m : ℕ) : F (m + 1) = F m + Real.log (m + 1 : ℕ) := by
  exact sum_Ioc_succ_top (Nat.zero_le m) _

theorem F_nat_estimate (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ F m - h m ∧ F m - h m ≤ 1 + Real.log m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst m
      norm_num [F_succ, F, h]
    · have hm1 : 1 ≤ m := by omega
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
      obtain ⟨hlo, hup⟩ := h_increment hmpos (by linarith : (m : ℝ) ≤ m + 1)
      obtain ⟨hF₁, hF₂⟩ := ih hm1
      rw [F_succ, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith only [hlo, hup, hF₁, hF₂]

theorem F_estimate_of_bounds {x : ℝ} {m : ℕ} (hm : 1 ≤ m) (hmx : (m : ℝ) ≤ x)
    (hxm : x < (m : ℝ) + 1) : |F m - h x| ≤ 1 + Real.log x := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hxpos := hmpos.trans_le hmx
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog := Real.log_le_log hmpos hmx
  obtain ⟨hlo, hup⟩ := h_increment hmpos hmx
  obtain ⟨hF₁, hF₂⟩ := F_nat_estimate m hm
  have hlo' : 0 ≤ h x - h m :=
    (mul_nonneg (sub_nonneg.mpr hmx) (Real.log_nonneg hmone)).trans hlo
  have hup' : h x - h m ≤ Real.log x := hup.trans
    (mul_le_of_le_one_left (Real.log_nonneg (hmone.trans hmx)) (by linarith))
  rw [abs_le]
  constructor <;> linarith only [hlo', hup', hF₁, hF₂, hlog]

theorem F_floor_estimate {x : ℝ} (hx : 1 ≤ x) : |F ⌊x⌋₊ - h x| ≤ 1 + Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  exact F_estimate_of_bounds (Nat.le_floor (n := 1) (by simpa using hx)) (Nat.floor_le hx0) (Nat.lt_floor_add_one x)

private theorem G_succ (m : ℕ) :
    G (m + 1) = G m + (chi (m + 1) : ℝ) * Real.log (m + 1 : ℕ) := by
  exact sum_Ioc_succ_top (Nat.zero_le m) _

theorem H_succ (m : ℕ) (hm : 1 ≤ m) :
    H (m + 1) = H m - (C m : ℝ) * Real.log ((m + 1 : ℕ) / (m : ℝ)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hspos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [H, H, G_succ, C_succ, Int.cast_add, Real.log_div hspos.ne' hmpos.ne']
  ring

theorem H_estimate (m : ℕ) (hm : 1 ≤ m) : |H m| ≤ Real.log m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst m
      norm_num [H, G_succ, G]
    · have hm1 : 1 ≤ m := by omega
      have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
      have hspos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hms : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hlog := Real.log_le_log hmpos hms
      have hC : |(C m : ℝ)| ≤ 1 := by exact_mod_cast C_abs_le_one m
      rw [H_succ m hm1, Real.log_div hspos.ne' hmpos.ne']
      calc
        _ ≤ |H m| + |(C m : ℝ) * (Real.log (m + 1 : ℕ) - Real.log m)| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hlog)]
          have hprod := mul_le_of_le_one_left (sub_nonneg.mpr hlog) hC
          linarith only [ih hm1, hprod]

theorem G_estimate (m : ℕ) (hm : 1 ≤ m) : |G m| ≤ 2 * Real.log m := by
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog := Real.log_nonneg hmreal
  have hC : |(C m : ℝ)| ≤ 1 := by exact_mod_cast C_abs_le_one m
  have heq : G m = H m + (C m : ℝ) * Real.log m := by unfold H; ring
  rw [heq]
  calc
    _ ≤ |H m| + |(C m : ℝ) * Real.log m| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg hlog]
      linarith only [H_estimate m hm, mul_le_of_le_one_left hlog hC]

end HarmonicPrimeCover

namespace HarmonicPrimeCover

open Finset HarmonicSquareKernel HarmonicStage1
open scoped ArithmeticFunction

noncomputable def W (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, Λ d * ((A (n / d) : ℝ) + (chi d : ℝ) * (B (n / d) : ℝ))

theorem W_eq_sums (n : ℕ) :
    W n = (∑ j ∈ aSupport, (a j : ℝ) * F (n / j)) +
          (∑ j ∈ bSupport, (b j : ℝ) * G (n / j)) := by
  have hG (m : ℕ) :
      G m = ∑ d ∈ Ioc 0 m, (Λ d * (chi d : ℝ)) * (C (m / d) : ℝ) := by
    unfold G
    rw [vonMangoldt_weighted_convolution (fun i => (chi i : ℝ))
      (fun i j => by exact_mod_cast chi_mul i j)]
    simp_rw [C_eq_sum, Int.cast_sum]
  unfold W A B
  simp_rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_add, ← mul_assoc]
  rw [sum_add_distrib, sum_Ioc_linear_combo aSupport (fun j => (a j : ℝ)) Λ
      (fun m => (m : ℝ)) (by simp),
    sum_Ioc_linear_combo bSupport (fun j => (b j : ℝ)) (fun d => Λ d * (chi d : ℝ))
      (fun t => (C t : ℝ)) (by simp [C_zero])]
  simp_rw [← vonMangoldt_log_convolution, ← hG]
  rfl

private noncomputable def weight (j : ℕ) : ℝ := (a j : ℝ) / j

noncomputable def c : ℝ := ∑ j ∈ aSupport, -weight j * Real.log j

private theorem scaled_weight (j : ℕ) (hj : j ∈ aSupport) :
    360 * weight j = (a j : ℝ) * ((360 / j : ℕ) : ℝ) := by
  obtain ⟨hpos, hdvd⟩ := a_support_arithmetic j hj
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hdiv : (j : ℝ) * ((360 / j : ℕ) : ℝ) = 360 := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  unfold weight
  field_simp
  linear_combination -(a j : ℝ) * hdiv

private theorem weight_sum : (∑ j ∈ aSupport, weight j) = 0 := by
  have hscaled : (360 : ℝ) * (∑ j ∈ aSupport, weight j) = 0 := by
    rw [mul_sum]
    calc
      _ = ∑ j ∈ aSupport, (a j : ℝ) * ((360 / j : ℕ) : ℝ) :=
        sum_congr rfl scaled_weight
      _ = 0 := by
        have hb := congrArg (fun z : ℤ => (z : ℝ)) balance
        simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] using hb
  linarith

private theorem log_factorization (j : ℕ) (hj : j ∈ aSupport) :
    Real.log j = j.factorization 2 * Real.log 2 +
      j.factorization 3 * Real.log 3 + j.factorization 5 * Real.log 5 := by
  have hcast : (j : ℝ) = (2 : ℝ) ^ (j.factorization 2) *
      3 ^ (j.factorization 3) * 5 ^ (j.factorization 5) := by exact_mod_cast a_factorization j hj
  calc
    _ = Real.log ((2 : ℝ) ^ (j.factorization 2) *
        3 ^ (j.factorization 3) * 5 ^ (j.factorization 5)) := congrArg Real.log hcast
    _ = _ := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
      simp only [Real.log_pow]

theorem c_log : 360 * c = -16 * Real.log 2 + 15 * Real.log 3 + 10 * Real.log 5 := by
  have h2 : (logExponent 2 : ℝ) = -16 := by exact_mod_cast log_exponents.1
  have h3 : (logExponent 3 : ℝ) = 15 := by exact_mod_cast log_exponents.2.1
  have h5 : (logExponent 5 : ℝ) = 10 := by exact_mod_cast log_exponents.2.2
  rw [← h2, ← h3, ← h5]
  simp only [c, logExponent, mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_neg, Int.cast_natCast,
    sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [log_factorization j hj]
  linear_combination -(j.factorization 2 * Real.log 2 +
    j.factorization 3 * Real.log 3 + j.factorization 5 * Real.log 5) * scaled_weight j hj

theorem c_gt_log_two : Real.log 2 / 12 < c := by
  have hpow : (2 : ℝ)^46 < 3^15 * 5^10 := by exact_mod_cast log_certificate
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity)] at hlog
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [c_log, hlog]

theorem c_gt : (1 : ℝ) / 18 < c := by
  linarith only [c_gt_log_two, Real.log_two_gt_d9]

private theorem main_sum (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ aSupport, (a j : ℝ) * h ((n : ℝ) / j)) = c * n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have ht (j : ℕ) (hj : j ∈ aSupport) :
      (a j : ℝ) * h ((n : ℝ) / j) =
        weight j * ((n : ℝ) * Real.log n - n) + (-weight j * Real.log j) * n := by
    have hjpos := (a_support_arithmetic j hj).1
    have hj0 : (j : ℝ) ≠ 0 := by positivity
    rw [h, Real.log_div hn0 hj0, weight]
    ring
  rw [sum_congr rfl ht, sum_add_distrib, ← sum_mul, ← sum_mul, weight_sum, zero_mul, zero_add, c]

private theorem weighted_error_lower (s : Finset ℕ) (k : ℕ → ℤ) (f : ℕ → ℝ) (R : ℝ)
    (hf : ∀ j ∈ s, |f j| ≤ R) :
    -(∑ j ∈ s, (|k j| : ℤ) * R) ≤ ∑ j ∈ s, (k j : ℝ) * f j := by
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro j hj
  have he := mul_le_mul_of_nonneg_left (hf j hj) (abs_nonneg (k j : ℝ))
  rw [← abs_mul] at he
  push_cast
  exact (neg_le_neg he).trans (neg_abs_le _)

theorem W_lower (n : ℕ) (hn : 360 ≤ n) :
    (n : ℝ) / 18 - 18 - 36 * Real.log n < W n := by
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have div_bounds (j : ℕ) (hj : 0 < j) (hd : j ∣ 360) :
      (1 : ℝ) ≤ (n : ℝ) / j ∧ (n : ℝ) / j ≤ n := by
    have hjn : j ≤ n := (Nat.le_of_dvd (by decide) hd).trans hn
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    have hjR' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact ⟨(le_div_iff₀ hjR).2 (by simpa using (show (j : ℝ) ≤ n by exact_mod_cast hjn)),
      div_le_self hnR.le hjR'⟩
  have herrF (j : ℕ) (hj : j ∈ aSupport) :
      |F (n / j) - h ((n : ℝ) / j)| ≤ 1 + Real.log n := by
    obtain ⟨hp, hd⟩ := a_support_arithmetic j hj
    obtain ⟨hl, hu⟩ := div_bounds j hp hd
    have hf := F_floor_estimate hl
    rw [Nat.floor_div_eq_div] at hf
    have hlog := Real.log_le_log (show 0 < (n : ℝ) / j by positivity) hu
    linarith only [hf, hlog]
  have herrG (j : ℕ) (hj : j ∈ bSupport) : |G (n / j)| ≤ 2 * Real.log n := by
    obtain ⟨hp, hd, _⟩ := b_support_arithmetic j hj
    obtain ⟨hl, _⟩ := div_bounds j hp hd
    have hm := Nat.le_floor (n := 1) (by simpa using hl)
    rw [Nat.floor_div_eq_div] at hm
    have hmpos : (0 : ℝ) < (n / j : ℕ) := by exact_mod_cast hm
    have hmn : ((n / j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n j
    linarith only [G_estimate (n / j) hm, Real.log_le_log hmpos hmn]
  have ha : (∑ j ∈ aSupport, (|a j| : ℤ) : ℤ) = 18 := a_norm
  have hb : (∑ j ∈ bSupport, (|b j| : ℤ) : ℤ) = 9 := b_norm
  have haR : (∑ j ∈ aSupport, ((|a j| : ℤ) : ℝ)) = 18 := by exact_mod_cast ha
  have hbR : (∑ j ∈ bSupport, ((|b j| : ℤ) : ℝ)) = 9 := by exact_mod_cast hb
  have hF := weighted_error_lower aSupport a (fun j => F (n / j) - h ((n : ℝ) / j))
    (1 + Real.log n) herrF
  have hG := weighted_error_lower bSupport b (fun j => G (n / j)) (2 * Real.log n) herrG
  simp only [← sum_mul, haR, hbR] at hF hG
  simp only [mul_sub, sum_sub_distrib, main_sum n hnpos] at hF
  rw [W_eq_sums]
  have hc := mul_lt_mul_of_pos_right c_gt hnR
  linarith only [hF, hG, hc]

end HarmonicPrimeCover

namespace HarmonicPrimeCover

open Finset HarmonicSquareKernel
open scoped ArithmeticFunction

def HasPrimeWitness (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 5 < p ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧ 2 * p ≤ n ∧ n < 3 * p

private theorem chi_prime_at_two {n d : ℕ} (hn : 2^30 ≤ n)
    (hmissing : ¬ HasPrimeWitness n) (hd : d.Prime) (ht : n / d = 2) :
    chi d = 1 := by
  have hlo : 2 * d ≤ n := (Nat.le_div_iff_mul_le hd.pos).mp ht.ge
  have hup : n < 3 * d := (Nat.div_lt_iff_lt_mul hd.pos).mp (by omega)
  have hd5 : 5 < d := by omega
  have hres : ¬ (d % 5 = 2 ∨ d % 5 = 3) :=
    fun hc => hmissing ⟨d, hd, hd5, hc, hlo, hup⟩
  have hzero : d % 5 ≠ 0 := by
    intro hz
    have he := (Nat.dvd_prime hd).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hcases : d % 5 = 1 ∨ d % 5 = 4 := by omega
  rcases hcases with hc | hc <;> rw [← chi_mod d, hc] <;> decide

private theorem kernel_indicator {n d : ℕ} (hn : 2^30 ≤ n)
    (hmissing : ¬ HasPrimeWitness n) (hd : 0 < d) :
    A (n / d) + chi d * B (n / d) ≤
      (if d ≤ n / 362 then 2 else 0) + (if ¬ d.Prime then 2 else 0) := by
  have hchi : -1 ≤ chi d ∧ chi d ≤ 1 := by have := chi_values d; omega
  have hbound := kernel_le_two (n / d) (chi d) hchi
  by_cases ht : n / d % 360 = 2
  · by_cases htwo : n / d = 2
    · by_cases hp : d.Prime
      · have hc := chi_prime_at_two hn hmissing hp htwo
        rw [htwo, kernel_at_two.1, kernel_at_two.2, hc]
        split_ifs <;> omega
      · simp only [if_pos hp]
        split_ifs <;> omega
    · have hquot : 362 ≤ n / d := by
        generalize n / d = t at ht htwo ⊢
        omega
      have hsmall : d ≤ n / 362 := by
        apply (Nat.le_div_iff_mul_le (by decide : 0 < 362)).2
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hd).1 hquot
      simp only [if_pos hsmall]
      split_ifs <;> omega
  · have hnonpos := kernel_nonpos (n / d) ht (chi d) hchi
    split_ifs <;> omega

theorem W_upper_chebyshev (n : ℕ) (hn : 2^30 ≤ n) (hmissing : ¬ HasPrimeWitness n) :
    W n ≤ 2 * Chebyshev.psi ((n : ℝ) / 362) +
      2 * (Chebyshev.psi n - Chebyshev.theta n) := by
  have hfilter : (Ioc 0 n).filter (fun d => d ≤ n / 362) = Ioc 0 (n / 362) := by
    have hdiv := Nat.div_le_self n 362
    ext d
    simp only [mem_filter, mem_Ioc]
    omega
  calc
    W n ≤ ∑ d ∈ Ioc 0 n, Λ d *
        ((if d ≤ n / 362 then 2 else 0) + (if ¬ d.Prime then 2 else 0)) := by
      apply sum_le_sum
      intro d hd
      have hpoint := kernel_indicator hn hmissing (mem_Ioc.mp hd).1
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpoint)
        ArithmeticFunction.vonMangoldt_nonneg
    _ = _ := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
      unfold Chebyshev.psi
      rw [Nat.floor_natCast,
        show ⌊(n : ℝ) / 362⌋₊ = n / 362 from Nat.floor_div_eq_div n 362]
      simp_rw [mul_add, mul_ite, mul_zero, sum_add_distrib, ← sum_filter, hfilter, ← sum_mul]
      ring

theorem W_upper (n : ℕ) (hn : 2^30 ≤ n) (hmissing : ¬ HasPrimeWitness n) :
    W n ≤ 6 * (n : ℝ) / 181 + 4 * Real.sqrt n * Real.log n := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_two_lt_d9]
  have hpsi := Chebyshev.psi_le_const_mul_self (show (0 : ℝ) ≤ n / 362 by positivity)
  have hconst := mul_le_mul_of_nonneg_right (show Real.log 4 + 4 ≤ 6 by linarith)
    (show (0 : ℝ) ≤ n / 362 by positivity)
  have htheta := Chebyshev.psi_sub_theta_le hx
  linarith only [W_upper_chebyshev n hn hmissing, hpsi.trans hconst, htheta]

end HarmonicPrimeCover

namespace HarmonicPrimeCover

theorem large_log_bounds {x : ℝ} (hx : (2 : ℝ)^30 ≤ x) :
    4 * Real.sqrt x * Real.log x ≤ 120 * x / 32768 ∧
      36 * Real.log x ≤ 1080 * x / (2 : ℝ)^30 := by
  let u := Real.sqrt x / 32768
  have hx0 : 0 ≤ x := (by positivity : (0 : ℝ) ≤ 2^30).trans hx
  have hsq := Real.sq_sqrt hx0
  have hsqrt : 32768 ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num) hx0).2 (by norm_num at hx ⊢; exact hx)
  have hu : 1 ≤ u := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 32768)).2
    simpa using hsqrt
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hxeq : x = (2 : ℝ)^30 * u^2 := by
    dsimp [u]
    nlinarith only [hsq]
  have hlogeq : Real.log x = 30 * Real.log 2 + 2 * Real.log u := by
    calc
      _ = Real.log ((2 : ℝ)^30 * u^2) := congrArg Real.log hxeq
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        norm_num
  have hlog : Real.log x ≤ 30 * u := by
    linarith only [hlogeq, Real.log_le_sub_one_of_pos hu0, Real.log_two_lt_d9, hu]
  have husq : u ≤ u^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hu hu0.le]
  constructor
  · calc
      _ ≤ (4 * Real.sqrt x) * (30 * u) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by
        dsimp [u]
        nlinarith only [hsq]
  · calc
      36 * Real.log x ≤ 36 * (30 * u) := by linarith only [hlog]
      _ ≤ 36 * (30 * u^2) := by linarith only [husq]
      _ = _ := by linarith only [hxeq]

theorem prime_exists_large (n : ℕ) (hn : 2^30 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 5 < p ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧ 2 * p ≤ n ∧ n < 3 * p := by
  change HasPrimeWitness n
  by_contra hmissing
  have hnR : (2 : ℝ)^30 ≤ (n : ℝ) := by exact_mod_cast hn
  have hlo := W_lower n (by omega)
  have hup := W_upper n hn hmissing
  obtain ⟨hsqrt, hlog⟩ := large_log_bounds hnR
  let gap : ℝ := 1/18 - 6/181 - 120/32768 - 1080/2^30
  have hgap : 0 ≤ gap := by norm_num [gap]
  have hbase : 0 < gap * (2 : ℝ)^30 - 18 := by norm_num [gap]
  have hmono := mul_le_mul_of_nonneg_left hnR hgap
  dsimp [gap] at hbase hmono
  linarith only [hlo, hup, hsqrt, hlog, hbase, hmono]

end HarmonicPrimeCover

-- Adapted from Mapika's ReciprocalSquares.local_obstruction in
-- reductions/mse-997604.R1.lean (lefttosolve2/open-math-agents, 7402f1c90c).
namespace ReciprocalSquares
open Finset

/-- A single prime seeing precisely the two multiples p and 2p detects a nonsquare. -/
theorem local_obstruction_general {n p : ℕ} (hp : p.Prime) (hres : p % 5 = 2 ∨ p % 5 = 3) (hlarge : 5<p)
    (hl : 2*p≤n) (hu : n<3*p) :
    ¬ IsSquare (∑ k ∈ Finset.Icc 1 n, (1:ℚ)/(k:ℚ)^2) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let I := Icc 1 n
  let S := (I.erase p).erase (2*p)
  let M := ∏ k ∈ S, k
  have memS {k : ℕ} (hk : k∈S) : 1≤k ∧ k≤n ∧ k≠p ∧ k≠2*p := by
    simpa only [S,I,mem_erase,mem_Icc,and_comm,and_left_comm,and_assoc] using hk
  have Mmod : (M:ZMod p)≠0 := by
    simp only [M,Nat.cast_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro k hk
    have ⟨hk1,hk2,hn1,hn2⟩ := memS hk
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨j,rfl⟩
    have hj : j < 3 := by
      exact (Nat.mul_lt_mul_left hp.pos).mp (by omega : p*j<p*3)
    interval_cases j <;> omega
  have mp : p∈I := mem_Icc.mpr ⟨by omega,by omega⟩
  have mpp : 2*p∈I.erase p := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,hl⟩⟩
  let N := 5*M^2 + ∑ k ∈ S, (2*p*(M/k))^2
  have aux (k : ℕ) (hk : k∈S) : (((2*p*M:ℕ):ℚ)^2)*(1/(k:ℚ)^2) =
      (((2*p*(M/k))^2:ℕ):ℚ) := by
    have hd : k∣M := Finset.dvd_prod_of_mem id hk
    have mul : ((M/k:ℕ):ℚ)*k = (M:ℚ) := by exact_mod_cast Nat.div_mul_cancel hd
    have hk0 : (k:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (memS hk).1)
    push_cast
    field_simp
    linear_combination ((M:ℚ)+((M/k:ℕ):ℚ)*k)*-mul
  have he : (((2*p*M:ℕ):ℚ)^2)*(∑ k ∈ I, (1:ℚ)/(k:ℚ)^2) = (N:ℚ) := by
    rw [← sum_erase_add _ _ mp,←sum_erase_add _ _ mpp]
    change (((2*p*M:ℕ):ℚ)^2)*((∑ k ∈ S, (1:ℚ)/(k:ℚ)^2)+1/((2*p:ℕ):ℚ)^2+1/(p:ℚ)^2) = _
    rw [mul_add,mul_add,Finset.mul_sum,Finset.sum_congr rfl aux]
    dsimp [N]
    push_cast
    have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    field_simp
    ring
  intro hs
  obtain ⟨r,hr⟩ := hs
  have ns : IsSquare (N:ℚ) := by
    refine ⟨((2*p*M:ℕ):ℚ)*r,?_⟩
    rw [←he]
    change _* (∑ k ∈ Icc 1 n, (1:ℚ)/(k:ℚ)^2) = _
    rw [hr]; ring
  obtain ⟨v,hv⟩ := Rat.isSquare_natCast_iff.mp ns
  have eqmod : (N:ZMod p) = (v:ZMod p)*(v:ZMod p) := by rw [hv,Nat.cast_mul]
  have he5 : (5:ZMod p)*(M:ZMod p)^2 = (v:ZMod p)^2 := by
    simpa [N,pow_two] using eqmod
  have square5 : IsSquare (5:ZMod p) := by
    refine ⟨(v:ZMod p)/M,?_⟩
    field_simp [Mmod]
    linear_combination he5
  have hp5 : IsSquare (p:ZMod 5) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (q:=p) (by decide)
      (by omega)).mpr (by exact_mod_cast square5)
  rcases hres with hres | hres
  · have hcast : (p : ZMod 5) = 2 := by
      rw [← ZMod.natCast_mod p 5, hres]
      rfl
    rw [hcast] at hp5
    exact (by decide : ¬ IsSquare (2 : ZMod 5)) hp5
  · have hcast : (p : ZMod 5) = 3 := by
      rw [← ZMod.natCast_mod p 5, hres]
      rfl
    rw [hcast] at hp5
    exact (by decide : ¬ IsSquare (3 : ZMod 5)) hp5

end ReciprocalSquares

-- Mapika's finite verification and interval coverage from the merged reduction.
namespace HarmonicCover
private def partialSum : ℕ → ℚ
  | 0 => 0
  | n+1 => partialSum n + 1/((n+1:ℕ):ℚ)^2

private theorem partial_eq (n : ℕ) :
    partialSum n = ∑ k ∈ Finset.Icc 1 n, (1:ℚ)/(k:ℚ)^2 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1≤n+1),←ih]
    rfl

theorem small {n : ℕ} (hl : 1≤n) (hu : n≤100) :
    IsSquare (∑ k ∈ Finset.Icc 1 n, (1:ℚ)/(k:ℚ)^2) ↔ n=1 ∨ n=3 := by
  rw [←partial_eq,Rat.isSquare_iff]
  have table : ∀ i : Fin 101, 0 < i.val →
      ((IsSquare (partialSum i.val).num ∧ IsSquare (partialSum i.val).den) ↔
        i.val=1 ∨ i.val=3) := by
    set_option maxRecDepth 16000 in
      decide +kernel
  exact table ⟨n,by omega⟩ hl

set_option maxRecDepth 100000 in
theorem medium {n : ℕ} (lo : 101 ≤ n) (hi : n < 24000000000) :
    ∃ p : ℕ, p.Prime ∧ p%5=2 ∧ 5<p ∧ 2*p≤n ∧ n<3*p := by
  by_cases h0 : n < 141
  · exact ⟨47, by norm_num, by decide, by decide, by omega, h0⟩
  by_cases h1 : n < 201
  · exact ⟨67, by norm_num, by decide, by decide, by omega, h1⟩
  by_cases h2 : n < 291
  · exact ⟨97, by norm_num, by decide, by decide, by omega, h2⟩
  by_cases h3 : n < 411
  · exact ⟨137, by norm_num, by decide, by decide, by omega, h3⟩
  by_cases h4 : n < 591
  · exact ⟨197, by norm_num, by decide, by decide, by omega, h4⟩
  by_cases h5 : n < 831
  · exact ⟨277, by norm_num, by decide, by decide, by omega, h5⟩
  by_cases h6 : n < 1191
  · exact ⟨397, by norm_num, by decide, by decide, by omega, h6⟩
  by_cases h7 : n < 1761
  · exact ⟨587, by norm_num, by decide, by decide, by omega, h7⟩
  by_cases h8 : n < 2631
  · exact ⟨877, by norm_num, by decide, by decide, by omega, h8⟩
  by_cases h9 : n < 3921
  · exact ⟨1307, by norm_num, by decide, by decide, by omega, h9⟩
  by_cases h10 : n < 5721
  · exact ⟨1907, by norm_num, by decide, by decide, by omega, h10⟩
  by_cases h11 : n < 8571
  · exact ⟨2857, by norm_num, by decide, by decide, by omega, h11⟩
  by_cases h12 : n < 12651
  · exact ⟨4217, by norm_num, by decide, by decide, by omega, h12⟩
  by_cases h13 : n < 18951
  · exact ⟨6317, by norm_num, by decide, by decide, by omega, h13⟩
  by_cases h14 : n < 28401
  · exact ⟨9467, by norm_num, by decide, by decide, by omega, h14⟩
  by_cases h15 : n < 42591
  · exact ⟨14197, by norm_num, by decide, by decide, by omega, h15⟩
  by_cases h16 : n < 63831
  · exact ⟨21277, by norm_num, by decide, by decide, by omega, h16⟩
  by_cases h17 : n < 95721
  · exact ⟨31907, by norm_num, by decide, by decide, by omega, h17⟩
  by_cases h18 : n < 143571
  · exact ⟨47857, by norm_num, by decide, by decide, by omega, h18⟩
  by_cases h19 : n < 215331
  · exact ⟨71777, by norm_num, by decide, by decide, by omega, h19⟩
  by_cases h20 : n < 322941
  · exact ⟨107647, by norm_num, by decide, by decide, by omega, h20⟩
  by_cases h21 : n < 484221
  · exact ⟨161407, by norm_num, by decide, by decide, by omega, h21⟩
  by_cases h22 : n < 726171
  · exact ⟨242057, by norm_num, by decide, by decide, by omega, h22⟩
  by_cases h23 : n < 1089201
  · exact ⟨363067, by norm_num, by decide, by decide, by omega, h23⟩
  by_cases h24 : n < 1633551
  · exact ⟨544517, by norm_num, by decide, by decide, by omega, h24⟩
  by_cases h25 : n < 2450001
  · exact ⟨816667, by norm_num, by decide, by decide, by omega, h25⟩
  by_cases h26 : n < 3674901
  · exact ⟨1224967, by norm_num, by decide, by decide, by omega, h26⟩
  by_cases h27 : n < 5512281
  · exact ⟨1837427, by norm_num, by decide, by decide, by omega, h27⟩
  by_cases h28 : n < 8268321
  · exact ⟨2756107, by norm_num, by decide, by decide, by omega, h28⟩
  by_cases h29 : n < 12402321
  · exact ⟨4134107, by norm_num, by decide, by decide, by omega, h29⟩
  by_cases h30 : n < 18603201
  · exact ⟨6201067, by norm_num, by decide, by decide, by omega, h30⟩
  by_cases h31 : n < 27904731
  · exact ⟨9301577, by norm_num, by decide, by decide, by omega, h31⟩
  by_cases h32 : n < 41857071
  · exact ⟨13952357, by norm_num, by decide, by decide, by omega, h32⟩
  by_cases h33 : n < 62785581
  · exact ⟨20928527, by norm_num, by decide, by decide, by omega, h33⟩
  by_cases h34 : n < 94178001
  · exact ⟨31392667, by norm_num, by decide, by decide, by omega, h34⟩
  by_cases h35 : n < 141266841
  · exact ⟨47088947, by norm_num, by decide, by decide, by omega, h35⟩
  by_cases h36 : n < 211900191
  · exact ⟨70633397, by norm_num, by decide, by decide, by omega, h36⟩
  by_cases h37 : n < 317850261
  · exact ⟨105950087, by norm_num, by decide, by decide, by omega, h37⟩
  by_cases h38 : n < 476775141
  · exact ⟨158925047, by norm_num, by decide, by decide, by omega, h38⟩
  by_cases h39 : n < 715162521
  · exact ⟨238387507, by norm_num, by decide, by decide, by omega, h39⟩
  by_cases h40 : n < 1072743501
  · exact ⟨357581167, by norm_num, by decide, by decide, by omega, h40⟩
  by_cases h41 : n < 1609115241
  · exact ⟨536371747, by norm_num, by decide, by decide, by omega, h41⟩
  by_cases h42 : n < 2413672671
  · exact ⟨804557557, by norm_num, by decide, by decide, by omega, h42⟩
  by_cases h43 : n < 3620508951
  · exact ⟨1206836317, by norm_num, by decide, by decide, by omega, h43⟩
  by_cases h44 : n < 5430762681
  · exact ⟨1810254227, by norm_num, by decide, by decide, by omega, h44⟩
  by_cases h45 : n < 8146143501
  · exact ⟨2715381167, by norm_num, by decide, by decide, by omega, h45⟩
  by_cases h46 : n < 12219214911
  · exact ⟨4073071637, by norm_num, by decide, by decide, by omega, h46⟩
  by_cases h47 : n < 18328822341
  · exact ⟨6109607447, by norm_num, by decide, by decide, by omega, h47⟩
  exact ⟨9164411117, by norm_num, by decide, by decide, by omega, by omega⟩

end HarmonicCover

theorem OMA.solution : type_of% @OMA.S_mse_997604.main := by
  ext n
  change (1 ≤ n ∧ IsSquare (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ) ^ 2)) ↔
    n = 1 ∨ n = 3
  constructor
  · rintro ⟨hpos, hsquare⟩
    by_cases hsmall : n ≤ 100
    · exact (HarmonicCover.small hpos hsmall).mp hsquare
    · exfalso
      by_cases hmedium : n < 2^30
      · obtain ⟨p, hp, hres, hp5, hlo, hup⟩ :=
          HarmonicCover.medium (by omega : 101 ≤ n) (by omega : n < 24000000000)
        exact ReciprocalSquares.local_obstruction_general hp (Or.inl hres) hp5 hlo hup hsquare
      · obtain ⟨p, hp, hp5, hres, hlo, hup⟩ :=
          HarmonicPrimeCover.prime_exists_large n (by omega)
        exact ReciprocalSquares.local_obstruction_general hp hres hp5 hlo hup hsquare
  · rintro (rfl | rfl)
    · refine ⟨by decide, ?_⟩
      have hsum : (∑ k ∈ Finset.Icc (1 : ℕ) 1, (1 : ℚ) / (k : ℚ) ^ 2) = 1 := by
        decide +kernel
      rw [hsum]
      exact ⟨1, by norm_num⟩
    · refine ⟨by decide, ?_⟩
      have hsum : (∑ k ∈ Finset.Icc (1 : ℕ) 3, (1 : ℚ) / (k : ℚ) ^ 2) = 49 / 36 := by
        decide +kernel
      rw [hsum]
      exact ⟨7 / 6, by norm_num⟩
