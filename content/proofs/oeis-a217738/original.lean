import OMAStatements.S_oeis_a217738
-- Credit: @LordMike. Shortened from the proof by @julianibarz.
open Nat


-- Problem: A217738: Numbers k such that Fibonacci(k) is divisible by k*(k+1).
-- Upstream: formal-conjectures statements/oeis-a217738.lean:0 (declaration OMA.S_oeis_a217738.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A217738

private lemma fib_dvd {a b : ℕ} (h : a ∣ b) : fib a ∣ fib b :=
  isDvdSequence_fib a b h

private lemma fib_3 : fib 3 = 2 := by simp [fib_add_two]
private lemma fib_4 : fib 4 = 3 := by simp [fib_add_two]
private lemma fib_5 : fib 5 = 5 := by simp [fib_add_two]
private lemma fib_12 : fib 12 = 144 := by simp [fib_add_two]

private lemma rank_dvd_3 {k : ℕ} (h : 2 ∣ fib k) : 3 ∣ k := by
  have h1 := Nat.gcd_dvd_left 3 k
  have h2 : 2 ∣ fib (Nat.gcd 3 k) := by
    rw [fib_gcd, fib_3]
    exact Nat.dvd_gcd (dvd_refl 2) h
  have h3 : Nat.gcd 3 k ≤ 3 := gcd_le_left k (by omega)
  have e : Nat.gcd 3 k = 3 := by
    have hcases : Nat.gcd 3 k = 0 ∨ Nat.gcd 3 k = 1 ∨ Nat.gcd 3 k = 2 ∨ Nat.gcd 3 k = 3 := by omega
    rcases hcases with hc | hc | hc | hc
    · rw [hc] at h1; norm_num at h1
    · rw [hc] at h2; norm_num at h2
    · rw [hc] at h1; norm_num at h1
    · exact hc
  rw [← e]
  exact Nat.gcd_dvd_right 3 k

private lemma rank_dvd_4 {k : ℕ} (h : 3 ∣ fib k) : 4 ∣ k := by
  have h1 := Nat.gcd_dvd_left 4 k
  have h2 : 3 ∣ fib (Nat.gcd 4 k) := by
    rw [fib_gcd, fib_4]
    exact Nat.dvd_gcd (dvd_refl 3) h
  have h3 : Nat.gcd 4 k ≤ 4 := gcd_le_left k (by omega)
  have e : Nat.gcd 4 k = 4 := by
    have hcases : Nat.gcd 4 k = 0 ∨ Nat.gcd 4 k = 1 ∨ Nat.gcd 4 k = 2 ∨
        Nat.gcd 4 k = 3 ∨ Nat.gcd 4 k = 4 := by omega
    rcases hcases with hc | hc | hc | hc | hc
    · rw [hc] at h1; norm_num at h1
    · rw [hc] at h2; norm_num at h2
    · rw [hc] at h2; norm_num at h2
    · rw [hc] at h1; norm_num at h1
    · exact hc
  rw [← e]
  exact Nat.gcd_dvd_right 4 k

private lemma rank_dvd_5 {k : ℕ} (h : 5 ∣ fib k) : 5 ∣ k := by
  have h1 := Nat.gcd_dvd_left 5 k
  have h2 : 5 ∣ fib (Nat.gcd 5 k) := by
    rw [fib_gcd, fib_5]
    exact Nat.dvd_gcd (dvd_refl 5) h
  have h3 : Nat.gcd 5 k ≤ 5 := gcd_le_left k (by omega)
  have e : Nat.gcd 5 k = 5 := by
    have hcases : Nat.gcd 5 k = 0 ∨ Nat.gcd 5 k = 1 ∨ Nat.gcd 5 k = 2 ∨
        Nat.gcd 5 k = 3 ∨ Nat.gcd 5 k = 4 ∨ Nat.gcd 5 k = 5 := by omega
    rcases hcases with hc | hc | hc | hc | hc | hc
    · rw [hc] at h1; norm_num at h1
    · rw [hc] at h2; norm_num at h2
    · rw [hc] at h1; norm_num at h1
    · rw [hc] at h1; norm_num at h1
    · rw [hc] at h1; norm_num at h1
    · exact hc
  rw [← e]
  exact Nat.gcd_dvd_right 5 k

private lemma twelve_dvd_of_isTerm (k : ℕ) (hk : OMA.S_oeis_a217738.IsTerm k) : 12 ∣ k := by
  rcases hk with ⟨_, hdvd⟩
  have h2mul : 2 ∣ k * (k + 1) := by
    rcases even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (m + m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  have h3 : 3 ∣ k := rank_dvd_3 (h2mul.trans hdvd)
  have h3fib : 3 ∣ fib k := (h3.trans (dvd_mul_right k (k + 1))).trans hdvd
  have h4 : 4 ∣ k := rank_dvd_4 h3fib
  omega

private lemma cassini_int (n : ℕ) :
    (fib (n + 1) : ℤ) ^ 2 - (fib (n + 1) : ℤ) * (fib n : ℤ) - (fib n : ℤ) ^ 2 =
      (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fib_add_two]
    push_cast
    rw [pow_succ (-1 : ℤ) n]
    linear_combination -ih

private lemma fib_two_mul_add_one_sub (m : ℕ) (hm : Even m) :
    2 * fib (2 * m + 1) - fib (2 * m) = 5 * fib m ^ 2 + 2 := by
  have hle : fib m ≤ 2 * fib (m + 1) := by
    have := fib_le_fib_succ (n := m)
    omega
  have hle2 : fib (2 * m) ≤ 2 * fib (2 * m + 1) := by
    have := fib_le_fib_succ (n := 2 * m)
    omega
  zify [hle2]
  rw [fib_two_mul_add_one, fib_two_mul]
  zify [hle]
  have hc := cassini_int m
  rcases hm with ⟨r, rfl⟩
  have hpow : (-1 : ℤ) ^ (r + r) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hpow] at hc
  linarith

private lemma two_mul_dvd_fib_seq (t : ℕ) :
    2 * (12 * 2 ^ t) ∣ fib (12 * 2 ^ t) := by
  induction t with
  | zero =>
    norm_num [fib_12]
  | succ t ih =>
    set n := 12 * 2 ^ t
    have hEq : 12 * 2 ^ (t + 1) = 2 * n := by ring
    rw [hEq, fib_two_mul]
    have h3n : 3 ∣ n := ⟨4 * 2 ^ t, by ring⟩
    have h2fib : 2 ∣ fib n := by
      have := fib_dvd h3n
      rwa [fib_3] at this
    have hle : fib n ≤ 2 * fib (n + 1) := by
      have := fib_le_fib_succ (n := n)
      omega
    have h2luc : 2 ∣ 2 * fib (n + 1) - fib n := by omega
    have hmul : (2 * n) * 2 ∣ fib n * (2 * fib (n + 1) - fib n) :=
      mul_dvd_mul ih h2luc
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul

private lemma fib_mul_add_one_modEq (n m : ℕ) :
    fib (m * n + 1) ≡ fib (n + 1) ^ m [MOD fib n] := by
  induction m with
  | zero => simp [ModEq]
  | succ m ih =>
    have hadd : (m + 1) * n + 1 = m * n + n + 1 := by ring
    rw [hadd, fib_add, pow_succ]
    have h0 : fib (m * n) * fib n ≡ 0 [MOD fib n] := by
      rw [modEq_zero_iff_dvd]
      exact dvd_mul_left (fib n) (fib (m * n))
    have h1 : fib (m * n + 1) * fib (n + 1) ≡
        fib (n + 1) ^ m * fib (n + 1) [MOD fib n] :=
      ih.mul_right (fib (n + 1))
    simpa using h0.add h1

private lemma fib_succ_mul_modEq (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    fib ((m + 1) * n) ≡ (m + 1) * fib (n + 1) ^ m * fib n [MOD fib n ^ 2] := by
  induction m with
  | zero => simp [ModEq]
  | succ m ih =>
    have hstep : (m + 2) * n = (m + 1) * n + (n - 1) + 1 := by
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      nlinarith
    rw [hstep, fib_add]
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hn1]
    have hfn_dvd : fib n ∣ fib ((m + 1) * n) :=
      fib_dvd (dvd_mul_left n (m + 1))
    have hfib_sum : fib (n - 1) + fib n = fib (n + 1) := by
      have := fib_add_one (n := n) (by omega)
      omega
    have hterm1a : fib ((m + 1) * n) * fib (n - 1) ≡
        fib ((m + 1) * n) * fib (n + 1) [MOD fib n ^ 2] := by
      rw [← hfib_sum, mul_add]
      have h0 : fib ((m + 1) * n) * fib n ≡ 0 [MOD fib n ^ 2] := by
        rw [modEq_zero_iff_dvd, sq]
        exact mul_dvd_mul_right hfn_dvd (fib n)
      simpa using (ModEq.refl (fib ((m + 1) * n) * fib (n - 1))).add h0.symm
    have hterm1 : fib ((m + 1) * n) * fib (n - 1) ≡
        (m + 1) * fib (n + 1) ^ (m + 1) * fib n [MOD fib n ^ 2] := by
      have h1 := ih.mul_right (fib (n + 1))
      have h2 : (m + 1) * fib (n + 1) ^ m * fib n * fib (n + 1) =
          (m + 1) * fib (n + 1) ^ (m + 1) * fib n := by ring
      rw [h2] at h1
      exact hterm1a.trans h1
    have hterm2 : fib ((m + 1) * n + 1) * fib n ≡
        fib (n + 1) ^ (m + 1) * fib n [MOD fib n ^ 2] := by
      have h1 := (fib_mul_add_one_modEq n (m + 1)).mul_right' (fib n)
      simpa [sq] using h1
    have hsum := hterm1.add hterm2
    have hrhs : (m + 1) * fib (n + 1) ^ (m + 1) * fib n +
        fib (n + 1) ^ (m + 1) * fib n =
        (m + 1 + 1) * fib (n + 1) ^ (m + 1) * fib n := by ring
    rw [hrhs] at hsum
    exact hsum

private lemma fib_sq_dvd_fib_mul (n m : ℕ) (hn : 1 ≤ n) (h : fib n ∣ m) :
    fib n ^ 2 ∣ fib (m * n) := by
  cases m with
  | zero => simp
  | succ m =>
    have hmod := fib_succ_mul_modEq n hn m
    rw [← modEq_zero_iff_dvd]
    refine hmod.trans ?_
    rw [modEq_zero_iff_dvd, sq]
    have h1 : fib n * fib n ∣ (m + 1) * fib n :=
      mul_dvd_mul_right h (fib n)
    have h2 : (m + 1) * fib n ∣ (m + 1) * fib (n + 1) ^ m * fib n :=
      ⟨fib (n + 1) ^ m, by ring⟩
    exact h1.trans h2

private lemma isTerm_family (t : ℕ) :
    let n := 12 * 2 ^ t
    let k := 5 * (fib n ^ 2 / 2)
    OMA.S_oeis_a217738.IsTerm k ∧ t < k := by
  intro n k
  have hn_pos : 0 < n := by positivity
  have hn1 : 1 ≤ n := hn_pos
  have h2n_dvd : 2 * n ∣ fib n := two_mul_dvd_fib_seq t
  have h12_dvd : 12 ∣ n := ⟨2 ^ t, by ring⟩
  have h144_dvd : 144 ∣ fib n := by
    have := fib_dvd h12_dvd
    rwa [fib_12] at this
  have h4_dvd : 4 ∣ fib n := (show 4 ∣ 144 by norm_num).trans h144_dvd
  have h2_dvd : 2 ∣ fib n := (show 2 ∣ 4 by norm_num).trans h4_dvd
  have h2_sq : 2 ∣ fib n ^ 2 := by
    rw [sq]
    exact dvd_mul_of_dvd_left h2_dvd _
  have h2k : 2 * k = 5 * fib n ^ 2 := by
    dsimp [k]
    have := Nat.mul_div_cancel' h2_sq
    linarith
  have hfib_pos : 0 < fib n := fib_pos.mpr hn_pos
  have h2n_le : 2 * n ≤ fib n := le_of_dvd hfib_pos h2n_dvd
  have ht_lt_n : t < n := by
    have : t < 2 ^ t := Nat.lt_two_pow_self
    dsimp [n]
    omega
  have hn_lt_k : n < k := by
    have h1 : 2 * n ≤ fib n ^ 2 := by nlinarith
    omega
  have hk_pos : 0 < k := by omega
  have ht_lt_k : t < k := lt_trans ht_lt_n hn_lt_k
  -- Step 1: k ∣ fib k
  obtain ⟨q, hq⟩ := h2n_dvd
  have hk_mul : k = (5 * q * fib n) * n := by
    have h2 : 2 * k = 2 * ((5 * q * fib n) * n) := by
      rw [h2k, sq]
      calc 5 * (fib n * fib n) = 5 * (2 * n * q * fib n) := by nth_rw 1 [hq]
      _ = 2 * ((5 * q * fib n) * n) := by ring
    omega
  have hfn_sq_dvd : fib n ^ 2 ∣ fib k := by
    rw [hk_mul]
    exact fib_sq_dvd_fib_mul n (5 * q * fib n) hn1 ⟨5 * q, by ring⟩
  have hhalf_dvd : fib n ^ 2 / 2 ∣ fib k :=
    (div_dvd_of_dvd h2_sq).trans hfn_sq_dvd
  have h5_dvd_k : 5 ∣ k := dvd_mul_right 5 _
  have h5_dvd_fibk : 5 ∣ fib k := by
    have := fib_dvd h5_dvd_k
    rwa [fib_5] at this
  have h5_ndvd_n : ¬ (5 ∣ n) := by
    intro h5
    rcases prime_five.dvd_mul.mp h5 with h12 | hpow
    · norm_num at h12
    · have h52 : 5 ∣ 2 := prime_five.dvd_of_dvd_pow hpow
      norm_num at h52
  have h5_ndvd_fibn : ¬ (5 ∣ fib n) := by
    intro h5
    exact h5_ndvd_n (rank_dvd_5 h5)
  have hcop5 : Coprime 5 (fib n ^ 2 / 2) := by
    refine prime_five.coprime_iff_not_dvd.mpr ?_
    intro h5
    have h5sq : 5 ∣ fib n ^ 2 := h5.trans (div_dvd_of_dvd h2_sq)
    exact h5_ndvd_fibn (prime_five.dvd_of_dvd_pow h5sq)
  have hk_dvd_fibk : k ∣ fib k := hcop5.mul_dvd_of_dvd_of_dvd h5_dvd_fibk hhalf_dvd
  -- Step 2: (k + 1) ∣ fib k
  have hn_even : Even n := ⟨6 * 2 ^ t, by dsimp [n]; ring⟩
  have hluc : 2 * fib (2 * n + 1) - fib (2 * n) = 2 * (k + 1) := by
    rw [fib_two_mul_add_one_sub n hn_even]
    omega
  have hk1_dvd_fib4n : k + 1 ∣ fib (4 * n) := by
    have h4n : 4 * n = 2 * (2 * n) := by ring
    rw [h4n, fib_two_mul, hluc]
    exact ⟨fib (2 * n) * 2, by ring⟩
  have h4n_dvd_k : 4 * n ∣ k := by
    have h8n : (2 * n) * 4 ∣ fib n * fib n := mul_dvd_mul ⟨q, hq⟩ h4_dvd
    rw [← sq] at h8n
    have h2_4n : 2 * (4 * n) ∣ 2 * k := by
      rw [h2k]
      have : 2 * (4 * n) = (2 * n) * 4 := by ring
      rw [this]
      exact h8n.trans (dvd_mul_left _ 5)
    exact (mul_dvd_mul_iff_left (by omega)).mp h2_4n
  have hk1_dvd_fibk : k + 1 ∣ fib k :=
    hk1_dvd_fib4n.trans (fib_dvd h4n_dvd_k)
  -- Step 3: combine
  have hcopk : Coprime k (k + 1) := coprime_self_add_right.mpr (coprime_one_right k)
  exact ⟨⟨hk_pos, hcopk.mul_dvd_of_dvd_of_dvd hk_dvd_fibk hk1_dvd_fibk⟩, ht_lt_k⟩

end A217738

theorem OMA.solution : type_of% @OMA.S_oeis_a217738.main := by
  refine ⟨?_, A217738.twelve_dvd_of_isTerm⟩
  refine Set.infinite_of_forall_exists_gt ?_
  intro t
  obtain ⟨hterm, hgt⟩ := A217738.isTerm_family t
  exact ⟨5 * (fib (12 * 2 ^ t) ^ 2 / 2), hterm, hgt⟩
