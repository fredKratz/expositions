import OMAStatements.S_oeis_a304322
import Mathlib

/-!
# A304322: the o.g.f. with [x^n] exp(n^2 x) / A(x) = 0 has integer coefficients

Write B(x) = 1 / A(x) = sum b(m) x^m and N = n^2. Multiplied by n!, the condition at n reads
  n^(2 n) = sum over i = 1..n of n (n-1) ... (n-i+1) * c(i) * n^(2 (n-i))
once b(0) = 1 and b(i) = -c(i) for i ≥ 1. Such natural numbers c(i) exist: read a word of
2 n letters over n symbols in blocks of 2, and stop at the first block t after which at most t
distinct symbols have appeared; exactly t have then appeared, the stopped prefix is an
injective labelling of t symbols (n (n-1) ... (n-t+1) ways) times a word in first-appearance
form (c(t) of them, independent of n), and the rest of the word is free (n^(2 (n-t)) ways).
The proof does not use words: the numbers of first-appearance words are given by recursions
(`F` for one block, `W` for the words not yet stopped, `cc` for the stopped ones), and the
identity is proved by induction over the blocks from
  n (n-1) ... (n-d+1) * n = d * n (n-1) ... (n-d+1) + n (n-1) ... (n-d).
So 1 - sum c(i) x^i solves the condition, the solution is unique (the condition at n fixes
b(n) from the lower coefficients), and A(x) is the inverse of a series with integer
coefficients and constant term 1, so its coefficients are integers.
-/

namespace OMA.P304322

open OMA.S_oeis_a304322

/-- Words of k letters that take a word with d distinct letters (read in order of first
appearance) to one with e distinct letters: each letter is an old one or the next new one. -/
def F : ℕ → ℕ → ℕ → ℕ
  | 0, d, e => if e = d then 1 else 0
  | _ + 1, _, 0 => 0
  | k + 1, d, e + 1 => (e + 1) * F k d (e + 1) + F k d e

lemma F_lt (k d e : ℕ) (h : e < d) : F k d e = 0 := by
  induction k generalizing e with
  | zero => simp [F, show e ≠ d by omega]
  | succ k ih =>
    cases e with
    | zero => rfl
    | succ e => simp only [F, ih (e + 1) h, ih e (by omega), mul_zero, add_zero]

lemma desc_mul (n e : ℕ) :
    n.descFactorial e * n = e * n.descFactorial e + n.descFactorial (e + 1) := by
  rcases le_or_gt e n with h | h
  · rw [Nat.descFactorial_succ, ← add_mul, Nat.add_sub_cancel' h, mul_comm]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < e + 1)]
    simp

lemma F_desc (n d k : ℕ) :
    n.descFactorial d * n ^ k =
      ∑ e ∈ Finset.range (n + 1), F k d e * n.descFactorial e := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_one, F, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · simp only [Finset.mem_range, not_lt] at h
      exact Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, Finset.sum_mul]
    simp_rw [mul_assoc, desc_mul, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n,
      Finset.sum_range_succ' (fun e => F (k + 1) d e * n.descFactorial e) n]
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self n)]
    simp only [F, mul_zero, zero_mul, add_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring

section
variable (K : ℕ)

/-- W t d: canonical words of K t letters with d distinct letters, all of whose blocks of
K letters end with more distinct letters than blocks read so far. -/
def W : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | t + 1, e => if t + 2 ≤ e then ∑ d ∈ Finset.range (e + 1), W t d * F K d e else 0

/-- One more block, before the stopping test. -/
def Vf (t e : ℕ) : ℕ := ∑ d ∈ Finset.range (e + 1), W K t d * F K d e

/-- cc t: the words that stop exactly after block t + 1. -/
def cc (t : ℕ) : ℕ := Vf K t (t + 1)

lemma W_succ (t e : ℕ) : W K (t + 1) e = if t + 2 ≤ e then Vf K t e else 0 := rfl

lemma Vf_ext (t e n : ℕ) (he : e ≤ n) :
    Vf K t e = ∑ d ∈ Finset.range (n + 1), W K t d * F K d e := by
  apply Finset.sum_subset
  · intro d hd
    simp only [Finset.mem_range] at hd ⊢
    omega
  · intro d _ hd
    simp only [Finset.mem_range, not_lt] at hd
    rw [F_lt K d e (by omega), mul_zero]

lemma Vf_zero (hK : 1 ≤ K) (t e : ℕ) (he : e ≤ t) : Vf K t e = 0 := by
  unfold Vf
  apply Finset.sum_eq_zero
  intro d hd
  simp only [Finset.mem_range] at hd
  cases t with
  | zero =>
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have h1 : e = 0 := by omega
    have h2 : d = 0 := by omega
    subst h1 h2
    rfl
  | succ s =>
    rw [W_succ, if_neg (by omega), zero_mul]

lemma swap (t n : ℕ) :
    ∑ d ∈ Finset.range (n + 1), n.descFactorial d * W K t d * n ^ K =
      ∑ e ∈ Finset.range (n + 1), n.descFactorial e * Vf K t e := by
  have : ∀ d, n.descFactorial d * W K t d * n ^ K =
      ∑ e ∈ Finset.range (n + 1), W K t d * F K d e * n.descFactorial e := by
    intro d
    rw [mul_comm (n.descFactorial d), mul_assoc, F_desc, Finset.mul_sum]
    simp_rw [mul_assoc]
  simp_rw [this]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  rw [Vf_ext K t e n (by simpa [Nat.lt_succ_iff] using he), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

lemma split (hK : 1 ≤ K) (t n : ℕ) :
    ∑ e ∈ Finset.range (n + 1), n.descFactorial e * Vf K t e =
      n.descFactorial (t + 1) * cc K t +
        ∑ e ∈ Finset.range (n + 1), n.descFactorial e * W K (t + 1) e := by
  have hpt : ∀ e, n.descFactorial e * Vf K t e =
      (if e = t + 1 then n.descFactorial (t + 1) * cc K t else 0) +
        n.descFactorial e * W K (t + 1) e := by
    intro e
    rw [W_succ]
    by_cases h1 : e = t + 1
    · subst h1
      simp [cc]
    · rw [if_neg h1, zero_add]
      by_cases h2 : t + 2 ≤ e
      · rw [if_pos h2]
      · rw [if_neg h2, Vf_zero K hK t e (by omega)]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  congr 1
  split_ifs with h
  · rfl
  · simp only [Finset.mem_range, not_lt] at h
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), zero_mul]

lemma inv (hK : 1 ≤ K) (n t : ℕ) :
    n ^ (K * t) =
      ∑ i ∈ Finset.range t, n.descFactorial (i + 1) * cc K i * n ^ (K * (t - 1 - i)) +
        ∑ d ∈ Finset.range (n + 1), n.descFactorial d * W K t d := by
  induction t with
  | zero =>
    simp only [mul_zero, pow_zero, Finset.range_zero, Finset.sum_empty, zero_add, W]
    simp
  | succ t ih =>
    have hsum : ∑ i ∈ Finset.range t, n.descFactorial (i + 1) * cc K i * n ^ (K * (t - 1 - i)) *
        n ^ K = ∑ i ∈ Finset.range t,
          n.descFactorial (i + 1) * cc K i * n ^ (K * (t + 1 - 1 - i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [mul_assoc, ← pow_add, ← mul_add_one]
      congr 3
      omega
    rw [mul_add, mul_one, pow_add, ih, add_mul, Finset.sum_mul, Finset.sum_mul, swap,
      split K hK, hsum, Finset.sum_range_succ
        (fun i => n.descFactorial (i + 1) * cc K i * n ^ (K * (t + 1 - 1 - i))) t]
    simp only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, pow_zero, mul_one]
    ring

lemma key (hK : 1 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    n ^ (K * n) =
      ∑ i ∈ Finset.range n, n.descFactorial (i + 1) * cc K i * n ^ (K * (n - 1 - i)) := by
  rw [inv K hK n n]
  have : ∑ d ∈ Finset.range (n + 1), n.descFactorial d * W K n d = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    simp only [Finset.mem_range] at hd
    obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
    rw [W_succ, if_neg (by omega), mul_zero]
  rw [this, add_zero]

end

/-- 1 / A(x) in integer form: 1 - sum over t of cc t x^(t+1). -/
def BZ (K : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 1 else -((cc K (m - 1) : ℕ) : ℤ)

/-- The same series over ℚ. -/
noncomputable def BQ (K : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 1 else -((cc K (m - 1) : ℕ) : ℚ)

lemma map_BZ (K : ℕ) : PowerSeries.map (Int.castRingHom ℚ) (BZ K) = BQ K := by
  ext m
  simp only [BZ, BQ, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> simp

lemma constantCoeff_BQ (K : ℕ) : PowerSeries.constantCoeff (BQ K) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, BQ, PowerSeries.coeff_mk, if_pos rfl]

lemma coeff_exp_mul (c : ℚ) (B : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (expSeries c * B) =
      ∑ j ∈ Finset.range (n + 1), c ^ j / (j.factorial : ℚ) * PowerSeries.coeff (n - j) B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a (expSeries c) * PowerSeries.coeff b B)]
  simp [expSeries, PowerSeries.coeff_mk]

lemma BQ_sol (K : ℕ) (hK : 1 ≤ K) (n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n (expSeries ((n : ℚ) ^ K) * BQ K) = 0 := by
  rw [coeff_exp_mul, Finset.sum_range_succ]
  simp only [BQ, PowerSeries.coeff_mk, Nat.sub_self, if_true, mul_one]
  have h1 : ∑ j ∈ Finset.range n, ((n : ℚ) ^ K) ^ j / (j.factorial : ℚ) *
      (if n - j = 0 then (1 : ℚ) else -((cc K (n - j - 1) : ℕ) : ℚ)) =
      -∑ i ∈ Finset.range n, ((n : ℚ) ^ K) ^ (n - 1 - i) / ((n - 1 - i).factorial : ℚ) *
        ((cc K i : ℕ) : ℚ) := by
    rw [← Finset.sum_range_reflect, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [if_neg (by omega), show n - (n - 1 - j) - 1 = j by omega]
    ring
  have h2 : ((n : ℚ) ^ K) ^ n / (n.factorial : ℚ) =
      ∑ i ∈ Finset.range n, ((n : ℚ) ^ K) ^ (n - 1 - i) / ((n - 1 - i).factorial : ℚ) *
        ((cc K i : ℕ) : ℚ) := by
    have hkq : (n : ℚ) ^ (K * n) = ∑ i ∈ Finset.range n,
        (n.descFactorial (i + 1) : ℚ) * (cc K i : ℚ) * (n : ℚ) ^ (K * (n - 1 - i)) := by
      exact_mod_cast key K hK n hn
    rw [div_eq_iff (by positivity), ← pow_mul, hkq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    have hf : ((n - 1 - i).factorial : ℚ) * (n.descFactorial (i + 1) : ℚ) = n.factorial := by
      have := Nat.factorial_mul_descFactorial (show i + 1 ≤ n by omega)
      rw [show n - (i + 1) = n - 1 - i by omega] at this
      exact_mod_cast this
    rw [← hf, ← pow_mul]
    have : ((n - 1 - i).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [h1, h2]
  ring

lemma uniq (c : ℕ → ℚ) (B B' : PowerSeries ℚ) (h0 : PowerSeries.coeff 0 B = 1)
    (h0' : PowerSeries.coeff 0 B' = 1)
    (h : ∀ n : ℕ, 0 < n → PowerSeries.coeff n (expSeries (c n) * B) = 0)
    (h' : ∀ n : ℕ, 0 < n → PowerSeries.coeff n (expSeries (c n) * B') = 0) : B = B' := by
  ext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [h0, h0']
    · have e1 := h m hm
      have e2 := h' m hm
      rw [coeff_exp_mul, Finset.sum_range_succ'] at e1 e2
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        Nat.sub_zero] at e1 e2
      have : ∑ j ∈ Finset.range m, c m ^ (j + 1) / ((j + 1).factorial : ℚ) *
          PowerSeries.coeff (m - (j + 1)) B = ∑ j ∈ Finset.range m,
            c m ^ (j + 1) / ((j + 1).factorial : ℚ) * PowerSeries.coeff (m - (j + 1)) B' := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_range] at hj
        rw [ih (m - (j + 1)) (by omega)]
      linarith

theorem gen (K : ℕ) (hK : 1 ≤ K) :
    (∃ A : PowerSeries ℚ, PowerSeries.constantCoeff A = 1 ∧
        ∀ n : ℕ, 0 < n → PowerSeries.coeff n (expSeries ((n : ℚ) ^ K) * A⁻¹) = 0) ∧
      ∀ A : PowerSeries ℚ, (PowerSeries.constantCoeff A = 1 ∧
        ∀ n : ℕ, 0 < n → PowerSeries.coeff n (expSeries ((n : ℚ) ^ K) * A⁻¹) = 0) →
        ∀ m : ℕ, ∃ z : ℤ, PowerSeries.coeff m A = (z : ℚ) := by
  have hc := constantCoeff_BQ K
  have hinv : ((BQ K)⁻¹)⁻¹ = BQ K := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by rw [PowerSeries.constantCoeff_inv, hc]; simp)]
    exact PowerSeries.mul_inv_cancel _ (by rw [hc]; exact one_ne_zero)
  refine ⟨⟨(BQ K)⁻¹, by rw [PowerSeries.constantCoeff_inv, hc, inv_one], ?_⟩, ?_⟩
  · intro n hn
    rw [hinv]
    exact BQ_sol K hK n hn
  · rintro A ⟨hA0, hA⟩ m
    have hAi : A⁻¹ = BQ K := by
      apply uniq (fun n => (n : ℚ) ^ K) _ _ _ _ hA (BQ_sol K hK)
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hA0,
          inv_one]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
    have hAB : A * BQ K = 1 := by
      rw [← hAi]
      exact PowerSeries.mul_inv_cancel _ (by rw [hA0]; exact one_ne_zero)
    have hZ : BZ K * (BZ K).invOfUnit 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, BZ, PowerSeries.coeff_mk,
          if_pos rfl, Units.val_one])
    have hM : BQ K * PowerSeries.map (Int.castRingHom ℚ) ((BZ K).invOfUnit 1) = 1 := by
      rw [← map_BZ, ← map_mul, hZ, map_one]
    have hAM : A = PowerSeries.map (Int.castRingHom ℚ) ((BZ K).invOfUnit 1) := by
      calc A = A * (BQ K * PowerSeries.map (Int.castRingHom ℚ) ((BZ K).invOfUnit 1)) := by
            rw [hM, mul_one]
        _ = _ := by rw [← mul_assoc, hAB, one_mul]
    refine ⟨PowerSeries.coeff m ((BZ K).invOfUnit 1), ?_⟩
    rw [hAM, PowerSeries.coeff_map]
    rfl

theorem sol : type_of% @OMA.S_oeis_a304322.main := gen 2 (by norm_num)

end OMA.P304322

theorem OMA.solution : type_of% @OMA.S_oeis_a304322.main := OMA.P304322.sol
