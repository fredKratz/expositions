/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @gblacher2 (upstream commit f3353e0881782fdaef50cc77101d7599922eb9a0).
Proof from @shubhamphal (PR #227160, commit 853cd043bc906d9ce8c752e1254089021d2fc714).
Source: https://github.com/shubhamphal/open-math-agents/blob/853cd043bc906d9ce8c752e1254089021d2fc714/proofs/oeis-a396081.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_oeis_a396081

/-!
# Proof of OEIS A396081 conjecture

We prove unconditionally that there are infinitely many primes `p` satisfying
`a381466 (2 * p) < 2 * p`, where `a381466` is the recurrence of OEIS A381466.

The proof combines five ingredients:
1. Exact reset dynamics (`s in {2, 3, 4}`), the universal divisor bound `dVal m ^ 2 <= 32 * m`
   for all resets `m >= 4`, and a doubly-exponential backward descent yielding a consecutive
   reset pair `(m_1, m_1 + s)` with `dVal m_1 <= dVal (m_1 + s) ^ 2` whenever `dVal m > D`.
2. Universal 16-case finite-automaton synchronization across the residue class
   `2 * p = k * D! - 2` (`D >= 3000`): if any reset in `[K - 30, K - 27]` (`K = 2 * p + 2`) has
   divisor `<= D`, the trajectory deterministically funnels to a reset at `K - 2 = 2 * p` with
   divisor `2`, forcing `a381466 (2 * p) = p < 2 * p`.
3. A self-contained elementary Selberg upper-bound sieve (Brun-Titchmarsh inequality) for primes
   in arithmetic progressions.
4. Elementary multiplicative upper bounds on the divisor count and reciprocal Euler totient,
   giving a convergent tail over bad consecutive reset pairs for sufficiently large `D`.
5. Dyadic counting of bad primes `p = -1 (mod D! / 2)` (Selberg sieve for small `d_1` and direct
   congruence counting for medium `d_1`) yielding at most one quarter of Dirichlet density, and
   comparison with the simple pole of the Dirichlet-weighted von Mangoldt L-series at `s = 1`.
-/

namespace OEISA396081

open OMA.S_oeis_a396081 Finset Filter

/-! ### Part 1: Reset dynamics and universal square-root divisor bound for `A381466` -/

def dVal (m : ℕ) : ℕ := Nat.gcd (a381466 (m - 1)) m

def IsReset (m : ℕ) : Prop := 1 ≤ m ∧ 1 < dVal m

lemma a381466_succ (n : ℕ) :
    a381466 (n + 1) =
      if Nat.gcd (a381466 n) (n + 1) = 1 then a381466 n + (n + 1)
      else (n + 1) / Nat.gcd (a381466 n) (n + 1) := rfl

lemma dVal_succ (n : ℕ) : dVal (n + 1) = Nat.gcd (a381466 n) (n + 1) := rfl

lemma dVal_pos {m : ℕ} (hm : 1 ≤ m) : 0 < dVal m :=
  Nat.gcd_pos_of_pos_right _ (by omega)

lemma dVal_dvd (m : ℕ) : dVal m ∣ m := Nat.gcd_dvd_right _ _

lemma a381466_of_reset {m : ℕ} (hr : IsReset m) : a381466 m = m / dVal m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr.1
  have hne : Nat.gcd (a381466 k) (k + 1) ≠ 1 := Nat.ne_of_gt hr.2
  rw [a381466_succ, if_neg hne]; rfl

lemma mul_a381466_of_reset {m : ℕ} (hr : IsReset m) : dVal m * a381466 m = m := by
  rw [a381466_of_reset hr]
  exact Nat.mul_div_cancel' (dVal_dvd m)

lemma a381466_lt_of_reset {m : ℕ} (hr : IsReset m) : a381466 m < m := by
  rw [a381466_of_reset hr]
  exact Nat.div_lt_self hr.1 hr.2

lemma a381466_of_not_reset {m : ℕ} (hm : 1 ≤ m) (hnr : ¬IsReset m) :
    a381466 m = a381466 (m - 1) + m := by
  have hd1 : dVal m = 1 := by
    have hp := dVal_pos hm
    by_contra hne
    exact hnr ⟨hm, by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hg1 : Nat.gcd (a381466 k) (k + 1) = 1 := hd1
  rw [a381466_succ, if_pos hg1]; rfl

lemma a381466_pos (n : ℕ) : 0 < a381466 n := by
  cases n with
  | zero => norm_num [a381466]
  | succ k =>
    rw [a381466_succ]
    split_ifs
    · omega
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _))
        (Nat.gcd_pos_of_pos_right _ (by omega))

lemma isReset_of_two_dvd {m : ℕ} (hm : 1 ≤ m) (h1 : 2 ∣ a381466 (m - 1)) (h2 : 2 ∣ m) :
    IsReset m :=
  ⟨hm, lt_of_lt_of_le one_lt_two (Nat.le_of_dvd (dVal_pos hm) (Nat.dvd_gcd h1 h2))⟩

lemma not_reset_succ {m : ℕ} (hr : IsReset m) : ¬IsReset (m + 1) := by
  rintro ⟨_, hgt⟩
  have hmul := mul_a381466_of_reset hr
  have hdvd1 : dVal (m + 1) ∣ a381466 m := Nat.gcd_dvd_left _ _
  have hdvd2 : dVal (m + 1) ∣ m + 1 := Nat.gcd_dvd_right _ _
  have hdvd_m : dVal (m + 1) ∣ m := by
    conv_rhs => rw [← hmul]
    exact dvd_mul_of_dvd_right hdvd1 (dVal m)
  have hd1 : dVal (m + 1) ∣ 1 := (Nat.dvd_add_right hdvd_m).mp hdvd2
  exact absurd (Nat.le_of_dvd one_pos hd1) (by omega)

lemma a381466_step1 {m : ℕ} (hr : IsReset m) :
    a381466 (m + 1) = (dVal m + 1) * a381466 m + 1 := by
  rw [a381466_of_not_reset (by omega) (not_reset_succ hr), Nat.add_sub_cancel]
  linarith [mul_a381466_of_reset hr]

lemma a381466_step2 {m : ℕ} (hr : IsReset m) (h2 : ¬IsReset (m + 2)) :
    a381466 (m + 2) = (2 * dVal m + 1) * a381466 m + 3 := by
  rw [a381466_of_not_reset (by omega) h2, show m + 2 - 1 = m + 1 by omega, a381466_step1 hr]
  linarith [mul_a381466_of_reset hr]

lemma a381466_step3 {m : ℕ} (hr : IsReset m) (h2 : ¬IsReset (m + 2)) (h3 : ¬IsReset (m + 3)) :
    a381466 (m + 3) = (3 * dVal m + 1) * a381466 m + 6 := by
  rw [a381466_of_not_reset (by omega) h3, show m + 3 - 1 = m + 2 by omega, a381466_step2 hr h2]
  linarith [mul_a381466_of_reset hr]

lemma reset_in_two_three_of_odd {m : ℕ} (hr : IsReset m) (hodd : m % 2 = 1) :
    IsReset (m + 2) ∨ IsReset (m + 3) := by
  by_cases h2 : IsReset (m + 2)
  · exact Or.inl h2
  · refine Or.inr (isReset_of_two_dvd (by omega) ?_ (by omega))
    have hmul := mul_a381466_of_reset hr
    have hq_odd : a381466 m % 2 = 1 := by
      by_contra hq0
      have : (dVal m * a381466 m) % 2 = 0 := by
        rw [Nat.mul_mod, show a381466 m % 2 = 0 by omega]; simp
      omega
    rw [show m + 3 - 1 = m + 2 by omega, a381466_step2 hr h2]
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [Nat.add_mod, Nat.mul_mod, hq_odd, show (2 * dVal m + 1) % 2 = 1 by omega]

lemma exists_reset_in_four {m : ℕ} (hr : IsReset m) :
    IsReset (m + 2) ∨ IsReset (m + 3) ∨ IsReset (m + 4) := by
  by_cases hodd : m % 2 = 1
  · rcases reset_in_two_three_of_odd hr hodd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · by_cases h2 : IsReset (m + 2)
    · exact Or.inl h2
    · by_cases h3 : IsReset (m + 3)
      · exact Or.inr (Or.inl h3)
      · have hq_even : a381466 m % 2 = 0 := by
          by_contra hq1
          apply h2
          refine isReset_of_two_dvd (by omega) ?_ (by omega)
          rw [show m + 2 - 1 = m + 1 by omega,
            a381466_of_not_reset (by omega) (not_reset_succ hr), Nat.add_sub_cancel]
          omega
        refine Or.inr (Or.inr (isReset_of_two_dvd (by omega) ?_ (by omega)))
        rw [show m + 4 - 1 = m + 3 by omega,
          a381466_of_not_reset (by omega) h3, show m + 3 - 1 = m + 2 by omega,
          a381466_of_not_reset (by omega) h2, show m + 2 - 1 = m + 1 by omega,
          a381466_of_not_reset (by omega) (not_reset_succ hr), Nat.add_sub_cancel]
        omega

def alphaC : ℕ → ℕ
  | 2 => 1
  | 3 => 3
  | _ => 6

def betaC : ℕ → ℕ
  | 2 => 2
  | 3 => 3
  | _ => 4

def IsConsecReset (m s : ℕ) : Prop :=
  IsReset m ∧ (s = 2 ∨ s = 3 ∨ s = 4) ∧ IsReset (m + s) ∧
    ∀ j, 1 ≤ j → j < s → ¬IsReset (m + j)

lemma dVal_dvd_linear_of_step {m : ℕ} (hr : IsReset m) :
    dVal (m + 2) ∣ dVal m + 2 ∧
    (¬IsReset (m + 2) → dVal (m + 3) ∣ 3 * dVal m + 3) ∧
    (¬IsReset (m + 2) → ¬IsReset (m + 3) → dVal (m + 4) ∣ 6 * dVal m + 4) := by
  set d := dVal m
  set q := a381466 m
  have hm : d * q = m := mul_a381466_of_reset hr
  refine ⟨?_, fun h2 => ?_, fun h2 h3 => ?_⟩
  · have ha : dVal (m + 2) ∣ (d + 1) * q + 1 := by
      rw [← a381466_step1 hr]; exact Nat.gcd_dvd_left _ _
    have hb : dVal (m + 2) ∣ d * q + 2 := by rw [hm]; exact Nat.gcd_dvd_right _ _
    have hid : d * ((d + 1) * q + 1) + (d + 2) = (d + 1) * (d * q + 2) := by ring
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right ha d)).mp (hid ▸ dvd_mul_of_dvd_right hb (d + 1))
  · have ha : dVal (m + 3) ∣ (2 * d + 1) * q + 3 := by
      rw [← a381466_step2 hr h2]; exact Nat.gcd_dvd_left _ _
    have hb : dVal (m + 3) ∣ d * q + 3 := by rw [hm]; exact Nat.gcd_dvd_right _ _
    have hid : d * ((2 * d + 1) * q + 3) + (3 * d + 3) = (2 * d + 1) * (d * q + 3) := by ring
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right ha d)).mp
      (hid ▸ dvd_mul_of_dvd_right hb (2 * d + 1))
  · have ha : dVal (m + 4) ∣ (3 * d + 1) * q + 6 := by
      rw [← a381466_step3 hr h2 h3]; exact Nat.gcd_dvd_left _ _
    have hb : dVal (m + 4) ∣ d * q + 4 := by rw [hm]; exact Nat.gcd_dvd_right _ _
    have hid : d * ((3 * d + 1) * q + 6) + (6 * d + 4) = (3 * d + 1) * (d * q + 4) := by ring
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right ha d)).mp
      (hid ▸ dvd_mul_of_dvd_right hb (3 * d + 1))

lemma consec_dvd_linear {m s : ℕ} (hc : IsConsecReset m s) :
    dVal (m + s) ∣ alphaC s * dVal m + betaC s := by
  obtain ⟨h1, h2, h3⟩ := dVal_dvd_linear_of_step hc.1
  rcases hc.2.1 with rfl | rfl | rfl
  · simpa [alphaC, betaC] using h1
  · exact h2 (hc.2.2.2 2 (by omega) (by omega))
  · exact h3 (hc.2.2.2 2 (by omega) (by omega)) (hc.2.2.2 3 (by omega) (by omega))

lemma consec_mul_le_four_lcm {m s : ℕ} (hc : IsConsecReset m s) :
    dVal m * dVal (m + s) ≤ 4 * Nat.lcm (dVal m) (dVal (m + s)) := by
  have hg_dvd : Nat.gcd (dVal m) (dVal (m + s)) ∣ s := by
    have h1 : Nat.gcd (dVal m) (dVal (m + s)) ∣ m := dvd_trans (Nat.gcd_dvd_left _ _) (dVal_dvd m)
    have h2 : Nat.gcd (dVal m) (dVal (m + s)) ∣ m + s :=
      dvd_trans (Nat.gcd_dvd_right _ _) (dVal_dvd (m + s))
    exact (Nat.dvd_add_right h1).mp h2
  have hs_pos : 0 < s := by rcases hc.2.1 with rfl | rfl | rfl <;> omega
  have hg_le : Nat.gcd (dVal m) (dVal (m + s)) ≤ 4 :=
    (Nat.le_of_dvd hs_pos hg_dvd).trans (by rcases hc.2.1 with rfl | rfl | rfl <;> omega)
  rw [← Nat.gcd_mul_lcm (dVal m) (dVal (m + s))]
  exact Nat.mul_le_mul_right _ hg_le

lemma init_vals :
    a381466 0 = 4 ∧ a381466 1 = 5 ∧ a381466 2 = 7 ∧ a381466 3 = 10 ∧
    a381466 4 = 2 ∧ IsReset 4 ∧ dVal 4 = 2 ∧
    ¬IsReset 1 ∧ ¬IsReset 2 ∧ ¬IsReset 3 := by
  have a0 : a381466 0 = 4 := rfl
  have a1 : a381466 1 = 5 := by rw [a381466_succ, a0]; rfl
  have a2 : a381466 2 = 7 := by rw [a381466_succ, a1]; rfl
  have a3 : a381466 3 = 10 := by rw [a381466_succ, a2]; rfl
  have a4 : a381466 4 = 2 := by rw [a381466_succ, a3]; rfl
  have d1 : dVal 1 = 1 := by rw [dVal_succ, a0]; rfl
  have d2 : dVal 2 = 1 := by rw [dVal_succ, a1]; rfl
  have d3 : dVal 3 = 1 := by rw [dVal_succ, a2]; rfl
  have d4 : dVal 4 = 2 := by rw [dVal_succ, a3]; rfl
  refine ⟨a0, a1, a2, a3, a4, ⟨by omega, by omega⟩, d4, ?_, ?_, ?_⟩ <;>
    (intro h; have := h.2; omega)

lemma a381466_6_7_24 : a381466 6 = 13 ∧ a381466 7 = 20 ∧ a381466 24 = 6 := by
  have a4 : a381466 4 = 2 := init_vals.2.2.2.2.1
  have a5 : a381466 5 = 7 := by rw [a381466_succ, a4]; rfl
  have a6 : a381466 6 = 13 := by rw [a381466_succ, a5]; rfl
  have a7 : a381466 7 = 20 := by rw [a381466_succ, a6]; rfl
  have a8 : a381466 8 = 2 := by rw [a381466_succ, a7]; rfl
  have a9 : a381466 9 = 11 := by rw [a381466_succ, a8]; rfl
  have a10 : a381466 10 = 21 := by rw [a381466_succ, a9]; rfl
  have a11 : a381466 11 = 32 := by rw [a381466_succ, a10]; rfl
  have a12 : a381466 12 = 3 := by rw [a381466_succ, a11]; rfl
  have a13 : a381466 13 = 16 := by rw [a381466_succ, a12]; rfl
  have a14 : a381466 14 = 7 := by rw [a381466_succ, a13]; rfl
  have a15 : a381466 15 = 22 := by rw [a381466_succ, a14]; rfl
  have a16 : a381466 16 = 8 := by rw [a381466_succ, a15]; rfl
  have a17 : a381466 17 = 25 := by rw [a381466_succ, a16]; rfl
  have a18 : a381466 18 = 43 := by rw [a381466_succ, a17]; rfl
  have a19 : a381466 19 = 62 := by rw [a381466_succ, a18]; rfl
  have a20 : a381466 20 = 10 := by rw [a381466_succ, a19]; rfl
  have a21 : a381466 21 = 31 := by rw [a381466_succ, a20]; rfl
  have a22 : a381466 22 = 53 := by rw [a381466_succ, a21]; rfl
  have a23 : a381466 23 = 76 := by rw [a381466_succ, a22]; rfl
  exact ⟨a6, a7, by rw [a381466_succ, a23]; rfl⟩

lemma exists_reset_in_window (n : ℕ) (hn : 4 ≤ n) :
    IsReset n ∨ IsReset (n - 1) ∨ IsReset (n - 2) ∨ IsReset (n - 3) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn4 : n = 4
    · subst hn4; exact Or.inl init_vals.2.2.2.2.2.1
    · rcases ih (n - 1) (by omega) (by omega) with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (by rwa [show n - 2 = n - 1 - 1 by omega])))
      · exact Or.inr (Or.inr (Or.inr (by rwa [show n - 3 = n - 1 - 2 by omega])))
      · have h4 : IsReset (n - 4) := by rwa [show n - 4 = n - 1 - 3 by omega]
        rcases exists_reset_in_four h4 with h2 | h3 | h4'
        · exact Or.inr (Or.inr (Or.inl (by rwa [show n - 2 = n - 4 + 2 by omega])))
        · exact Or.inr (Or.inl (by rwa [show n - 1 = n - 4 + 3 by omega]))
        · exact Or.inl (by rwa [show n = n - 4 + 4 by omega])

lemma exists_prev_consec {m : ℕ} (hr : IsReset m) (hm : 4 < m) :
    ∃ m' s, m' + s = m ∧ 4 ≤ m' ∧ IsConsecReset m' s := by
  have hno1 : ¬IsReset (m - 1) := fun h1 =>
    not_reset_succ h1 (by rwa [show m - 1 + 1 = m by omega])
  have hge4 : ∀ k, IsReset k → 4 ≤ k := by
    intro k hk
    by_contra hlt
    have hcs : k = 1 ∨ k = 2 ∨ k = 3 := by have := hk.1; omega
    rcases hcs with rfl | rfl | rfl
    · exact init_vals.2.2.2.2.2.2.2.1 hk
    · exact init_vals.2.2.2.2.2.2.2.2.1 hk
    · exact init_vals.2.2.2.2.2.2.2.2.2 hk
  by_cases h2 : IsReset (m - 2)
  · refine ⟨m - 2, 2, by omega, hge4 _ h2, h2, Or.inl rfl, by rwa [show m - 2 + 2 = m by omega],
      fun j hj1 hj2 => ?_⟩
    have hj : j = 1 := by omega
    subst hj; rwa [show m - 2 + 1 = m - 1 by omega]
  · by_cases h3 : IsReset (m - 3)
    · refine ⟨m - 3, 3, by omega, hge4 _ h3, h3, Or.inr (Or.inl rfl),
        by rwa [show m - 3 + 3 = m by omega], fun j hj1 hj2 => ?_⟩
      rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · rwa [show m - 3 + 1 = m - 1 - 1 by omega]
      · rwa [show m - 3 + 2 = m - 1 by omega]
    · rcases exists_reset_in_window (m - 1) (by omega) with ha | hb | hc | hd
      · exact absurd ha hno1
      · exact absurd (by rwa [show m - 2 = m - 1 - 1 by omega]) h2
      · exact absurd (by rwa [show m - 3 = m - 1 - 2 by omega]) h3
      · have h4 : IsReset (m - 4) := by rwa [show m - 4 = m - 1 - 3 by omega]
        refine ⟨m - 4, 4, by omega, hge4 _ h4, h4, Or.inr (Or.inr rfl),
          by rwa [show m - 4 + 4 = m by omega], fun j hj1 hj2 => ?_⟩
        rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
        · exact not_reset_succ h4
        · rwa [show m - 4 + 2 = m - 2 by omega]
        · rwa [show m - 4 + 3 = m - 1 by omega]

lemma no_odd_three_reset {m' : ℕ} (hr' : IsReset m') (ha' : a381466 m' = 3)
    (hodd : m' % 2 = 1) (hprev_ge2 : ∀ k, 4 ≤ k → k < m' → IsReset k → 2 ≤ a381466 k) :
    False := by
  have hd_def : dVal m' = dVal m' := rfl
  generalize hd_eq : dVal m' = d
  have hm' : m' = 3 * d := by
    have := mul_a381466_of_reset hr'; rw [ha', hd_eq] at this; omega
  have hd_ge3 : 3 ≤ d := by have := hr'.2; omega
  have hd_odd : d % 2 = 1 := by omega
  obtain ⟨m'', s', hms', hm''4, hc'⟩ := exists_prev_consec hr' (by omega)
  have hs'_pos : 0 < s' := by rcases hc'.2.1 with rfl | rfl | rfl <;> omega
  have hq2_raw : 2 ≤ a381466 m'' := hprev_ge2 m'' hm''4 (by omega) hc'.1
  have hd2_raw : 2 ≤ dVal m'' := hc'.1.2
  have hm''_raw : dVal m'' * a381466 m'' = m'' := mul_a381466_of_reset hc'.1
  have hd_lin_raw : d ∣ alphaC s' * dVal m'' + betaC s' := by
    have h := consec_dvd_linear hc'; rwa [hms', hd_eq] at h
  generalize hd2_eq : dVal m'' = d2 at hd2_raw hm''_raw hd_lin_raw
  generalize hq2_eq : a381466 m'' = q2 at hq2_raw hm''_raw
  have hgcd3 : s' = 3 → d = Nat.gcd ((2 * d2 + 1) * q2 + 3) (m'' + 3) := fun hs3 => by
    subst hs3
    rw [← hd_eq, ← hms', dVal, show m'' + 3 - 1 = m'' + 2 by omega,
      a381466_step2 hc'.1 (hc'.2.2.2 2 (by omega) (by omega)), hd2_eq, hq2_eq]
  rcases hc'.2.1 with rfl | rfl | rfl
  · -- `s' = 2`: `d ∣ d2 + 2` and `d2 * q2 = 3 * d - 2` (odd, so `q2 ≥ 3` odd).
    change d ∣ 1 * d2 + 2 at hd_lin_raw
    rw [one_mul] at hd_lin_raw
    have hd_le : d ≤ d2 + 2 := Nat.le_of_dvd (by omega) hd_lin_raw
    have hprod : d2 * q2 + 2 = 3 * d := by omega
    have hq2_odd : q2 % 2 = 1 := by
      by_contra hq0
      have : (d2 * q2) % 2 = 0 := by rw [Nat.mul_mod, show q2 % 2 = 0 by omega]; simp
      omega
    rcases (show q2 = 3 ∨ 5 ≤ q2 by omega) with hq3 | hq5
    · subst hq3; omega
    · have : 5 * d2 ≤ d2 * q2 := by nlinarith
      omega
  · -- `s' = 3`: `d ∣ 3 * d2 + 3` and `d2 * q2 + 3 = 3 * d`.
    change d ∣ 3 * d2 + 3 at hd_lin_raw
    have hprod : d2 * q2 + 3 = 3 * d := by omega
    have hd_le : d ≤ 3 * d2 + 3 := Nat.le_of_dvd (by omega) hd_lin_raw
    have hm'_dvd : d ∣ d2 * q2 + 3 := ⟨3, by linarith⟩
    by_cases hq23 : q2 ≤ 3
    · rcases (show q2 = 2 ∨ q2 = 3 by omega) with rfl | rfl
      · have hd3_dvd : d ∣ 3 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hd_lin_raw 2)).mp
          (by rw [show 2 * (3 * d2 + 3) + 3 = 3 * (d2 * 2 + 3) by omega]
              exact dvd_mul_of_dvd_right hm'_dvd 3)
        have hd3 : d = 3 := by have := Nat.le_of_dvd (by omega) hd3_dvd; omega
        have hd2_3 : d2 = 3 := by omega
        have hm''6 : m'' = 6 := by omega
        have hg := hgcd3 rfl
        rw [hd3, hd2_3, hm''6] at hg
        exact absurd hg (by norm_num [Nat.gcd_rec])
      · have hd2_d : d2 + 1 = d := by omega
        have hg := hgcd3 rfl
        have h6d : (2 * d2 + 1) * 3 + 3 = 2 * (3 * d) := by linarith
        have h3d : m'' + 3 = 3 * d := by omega
        rw [h6d, h3d, Nat.gcd_eq_right (dvd_mul_left (3 * d) 2)] at hg
        omega
    · have hq4 : 4 ≤ q2 := by omega
      have hd_q : d ∣ 3 * q2 - 9 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hm'_dvd 3)).mp
        (by rw [show 3 * (d2 * q2 + 3) + (3 * q2 - 9) = q2 * (3 * d2 + 3) by
              have : 9 + 3 * (d2 * q2 + 3) = 9 + 3 * d2 * q2 + 9 := by ring
              have : q2 * (3 * d2 + 3) = 3 * d2 * q2 + 3 * q2 := by ring
              omega]
            exact dvd_mul_of_dvd_right hd_lin_raw q2)
      have hd_le2 : d + 9 ≤ 3 * q2 := by
        have := Nat.le_of_dvd (by omega) hd_q; omega
      have hbound : d ≤ 21 := by
        have hmul : (d - 3) * (d + 9) ≤ (3 * d2) * (3 * q2) :=
          Nat.mul_le_mul (by omega) hd_le2
        have h9 : (3 * d2) * (3 * q2) = 27 * d - 27 := by
          have : (3 * d2) * (3 * q2) = 9 * (d2 * q2) := by ring
          omega
        by_contra hgt
        have hd22 : 22 ≤ d := by omega
        have : 19 * (d + 9) ≤ (d - 3) * (d + 9) := Nat.mul_le_mul_right _ (by omega)
        have : 28 * d ≤ (d - 3) * (d + 9) := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd22
          have : (22 + t - 3) * (22 + t + 9) = (19 + t) * (31 + t) := by
            congr 1 <;> omega
          nlinarith
        omega
      -- Finite check of `(d, d2, q2)` with `3 ≤ d ≤ 21` odd, `d2 * q2 = 3 * d - 3`, `d ∣ 3 * d2 + 3`, `d + 9 ≤ 3 * q2`!
      have hd2_le7 : d2 ≤ 6 := by
        by_contra h7
        have h7' : 7 ≤ d2 := by omega
        have : 7 * 4 ≤ d2 * q2 := Nat.mul_le_mul h7' hq4
        have : 11 ≤ d := by omega
        have : 7 ≤ q2 := by omega
        have : 7 * 7 ≤ d2 * q2 := Nat.mul_le_mul h7' (by omega)
        have : 19 ≤ d := by omega
        have : 10 ≤ q2 := by omega
        have : 7 * 10 ≤ d2 * q2 := Nat.mul_le_mul h7' (by omega)
        omega
      have hd9_or_21 : (d = 9 ∧ d2 = 2 ∧ q2 = 12) ∨ (d = 21 ∧ d2 = 6 ∧ q2 = 10) := by
        rcases (show d2 = 2 ∨ d2 = 3 ∨ d2 = 4 ∨ d2 = 5 ∨ d2 = 6 by omega) with
          rfl | rfl | rfl | rfl | rfl <;>
        rcases (show d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 ∨ d = 11 ∨ d = 13 ∨ d = 15 ∨
            d = 17 ∨ d = 19 ∨ d = 21 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      rcases hd9_or_21 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hm''24 : m'' = 24 := by omega
        rw [hm''24, a381466_6_7_24.2.2] at hq2_eq; omega
      · have hm''60 : m'' = 60 := by omega
        have hg := hgcd3 rfl
        rw [hm''60] at hg
        have : Nat.gcd ((2 * 6 + 1) * 10 + 3) (60 + 3) = 7 := rfl
        omega
  · -- `s' = 4`: `m'' = 3 * d - 4` is odd, impossible since odd resets within `+2` or `+3`!
    rcases reset_in_two_three_of_odd hc'.1 (by omega) with h2 | h3
    · exact hc'.2.2.2 2 (by omega) (by omega) h2
    · exact hc'.2.2.2 3 (by omega) (by omega) h3

lemma dVal_sq_le_and_two_le (m : ℕ) (hm : 4 ≤ m) (hr : IsReset m) :
    2 ≤ a381466 m ∧ dVal m ^ 2 ≤ 32 * m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm4 : m = 4
    · subst hm4
      rw [init_vals.2.2.2.2.1, init_vals.2.2.2.2.2.2.1]; omega
    · obtain ⟨m', s, hms, hm'4, hc⟩ := exists_prev_consec hr (by omega)
      have hs_pos : 0 < s := by rcases hc.2.1 with rfl | rfl | rfl <;> omega
      obtain ⟨hq, _⟩ := ih m' (by omega) hm'4 hc.1
      have hd : 2 ≤ dVal m' := hc.1.2
      have hg : 2 ≤ dVal m := hr.2
      have hm' : dVal m' * a381466 m' = m' := mul_a381466_of_reset hc.1
      have hgm : dVal m ∣ m := dVal_dvd m
      have hglin : dVal m ∣ alphaC s * dVal m' + betaC s := by
        rw [← hms]; exact consec_dvd_linear hc
      have hproper : dVal m < m → 2 ≤ a381466 m := fun hlt => by
        obtain ⟨k, hk⟩ := hgm
        have hk2 : 2 ≤ k := by rcases k with _ | _ | k <;> omega
        rw [a381466_of_reset hr]
        have hdiv : m / dVal m = k :=
          Nat.div_eq_of_eq_mul_right (dVal_pos (by omega)) hk
        omega
      have hm8_d : m = 8 → dVal m = 4 := fun h8 => by
        subst h8; rw [dVal_succ, a381466_6_7_24.2.1]; rfl
      have hno_q3 : s = 3 → a381466 m' ≠ 3 := fun hs3 hq3 => by
        subst hs3
        by_cases hde : dVal m' % 2 = 0
        · apply hc.2.2.2 2 (by omega) (by omega)
          refine isReset_of_two_dvd (by omega) ?_ (by
            have : (dVal m' * a381466 m') % 2 = 0 := by rw [Nat.mul_mod, hde]; simp
            omega)
          rw [show m' + 2 - 1 = m' + 1 by omega, a381466_step1 hc.1, hq3]
          omega
        · exact no_odd_three_reset hc.1 hq3 (by
            rw [← hm', hq3]; omega) (fun k hk4 hkl hkr => (ih k (by omega) hk4 hkr).1)
      have hno_q6 : s = 4 → a381466 m' ≠ 6 := fun hs4 h6 => by
        subst hs4
        apply hc.2.2.2 3 (by omega) (by omega)
        refine ⟨by omega, lt_of_lt_of_le (by omega : 1 < 3)
          (Nat.le_of_dvd (dVal_pos (by omega)) (Nat.dvd_gcd ?_ ?_))⟩
        · rw [show m' + 3 - 1 = m' + 2 by omega,
            a381466_step2 hc.1 (hc.2.2.2 2 (by omega) (by omega)), h6]
          omega
        · rw [← hm', h6]; omega
      generalize dVal m' = d at hd hm' hglin
      generalize a381466 m' = q at hq hm' hno_q3 hno_q6
      generalize dVal m = g at hg hgm hglin hproper hm8_d ⊢
      rcases hc.2.1 with rfl | rfl | rfl
      · -- `s = 2`: `g ∣ d + 2` and `g ∣ 2 * q - 2`.
        have h1 : g ∣ d + 2 := by simpa [alphaC, betaC] using hglin
        have hb : g ∣ d * q + 2 := by rwa [hm', hms]
        have h2 : g ∣ 2 * q - 2 := (Nat.dvd_add_right hb).mp (by
          have hid : d * q + 2 + (2 * q - 2) = q * (d + 2) := by
            have : q * (d + 2) = d * q + 2 * q := by ring
            omega
          rw [hid]; exact dvd_mul_of_dvd_right h1 q)
        have hle1 : g ≤ d + 2 := Nat.le_of_dvd (by omega) h1
        have hle2 : g + 2 ≤ 2 * q := by have := Nat.le_of_dvd (by omega) h2; omega
        refine ⟨hproper (by nlinarith), by nlinarith⟩
      · -- `s = 3`: `g ∣ 3 * d + 3` and `g ∣ |3 * q - 9|`, `q ≠ 3`.
        have h1 : g ∣ 3 * d + 3 := hglin
        have hle1 : g ≤ 3 * d + 3 := Nat.le_of_dvd (by omega) h1
        have hb : g ∣ d * q + 3 := by rwa [hm', hms]
        by_cases hq2 : q = 2
        · subst hq2
          have hg3 : g ∣ 3 := (Nat.dvd_add_right (dvd_mul_of_dvd_right h1 2)).mp (by
            rw [show 2 * (3 * d + 3) + 3 = 3 * (d * 2 + 3) by omega]
            exact dvd_mul_of_dvd_right hb 3)
          have hle2 : g ≤ 3 := Nat.le_of_dvd (by omega) hg3
          exact ⟨hproper (by omega), by nlinarith⟩
        · have hq3 := hno_q3 rfl
          have hq4 : 4 ≤ q := by omega
          have h2 : g ∣ 3 * q - 9 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hb 3)).mp (by
            have hid : 3 * (d * q + 3) + (3 * q - 9) = q * (3 * d + 3) := by
              have : q * (3 * d + 3) = 3 * (d * q) + 3 * q := by ring
              omega
            rw [hid]; exact dvd_mul_of_dvd_right h1 q)
          have hle2 : g + 9 ≤ 3 * q := by have := Nat.le_of_dvd (by omega) h2; omega
          exact ⟨hproper (by nlinarith), by nlinarith⟩
      · -- `s = 4`: `g ∣ 6 * d + 4` and `g ∣ |4 * q - 24|`, with `q ≠ 6`.
        have h1 : g ∣ 6 * d + 4 := hglin
        have hle1 : g ≤ 6 * d + 4 := Nat.le_of_dvd (by omega) h1
        have hb : g ∣ d * q + 4 := by rwa [hm', hms]
        have hq_ne6 := hno_q6 rfl
        by_cases hq5 : q ≤ 5
        · have h2 : g ∣ 24 - 4 * q := (Nat.dvd_add_right (dvd_mul_of_dvd_right h1 q)).mp (by
            have hid : q * (6 * d + 4) + (24 - 4 * q) = 6 * (d * q + 4) := by
              have : q * (6 * d + 4) = 6 * (d * q) + 4 * q := by ring
              omega
            rw [hid]; exact dvd_mul_of_dvd_right hb 6)
          have hle2 : g + 4 * q ≤ 24 := by have := Nat.le_of_dvd (by omega) h2; omega
          refine ⟨hproper ?_, ?_⟩
          · by_contra hge
            have hgm_eq : g = d * q + 4 := by
              have := Nat.le_of_dvd (by omega) hgm; omega
            rw [hgm_eq] at h1 h2 hle2
            rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 by omega) with rfl | rfl | rfl | rfl
            · rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 by omega) with
                rfl | rfl | rfl | rfl | rfl
              · have := hm8_d (by omega); omega
              · exact absurd h2 (by norm_num)
              · exact absurd h2 (by norm_num)
              · exact absurd h2 (by norm_num)
              · exact absurd h1 (by norm_num)
            · have hd2 : d = 2 := by omega
              subst hd2; exact absurd h2 (by norm_num)
            · omega
            · omega
          · nlinarith
        · have hq7 : 7 ≤ q := by omega
          have h2 : g ∣ 4 * q - 24 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hb 6)).mp (by
            have hid : 6 * (d * q + 4) + (4 * q - 24) = q * (6 * d + 4) := by
              have : q * (6 * d + 4) = 6 * (d * q) + 4 * q := by ring
              omega
            rw [hid]; exact dvd_mul_of_dvd_right h1 q)
          have hle2 : g + 24 ≤ 4 * q := by have := Nat.le_of_dvd (by omega) h2; omega
          refine ⟨hproper ?_, by nlinarith⟩
          rcases (show d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl | rfl | hdv <;> nlinarith

lemma exists_bad_consec_pair {m B : ℕ} (hm : 4 ≤ m) (hB : 10 ≤ B)
    (hr : IsReset m) (hgt : B < dVal m) :
    ∃ t m₁ s, IsConsecReset m₁ s ∧ 4 ≤ m₁ ∧ m₁ + s ≤ m ∧ m ≤ m₁ + 4 * (t + 1) ∧
      B ^ (2 ^ t) < 10 * dVal m₁ ∧ dVal m₁ ≤ dVal (m₁ + s) ^ 2 := by
  induction m using Nat.strong_induction_on generalizing B with
  | h m ih =>
    have hm4 : 4 < m := by
      by_contra hle
      have heq : m = 4 := by omega
      subst heq; rw [init_vals.2.2.2.2.2.2.1] at hgt; omega
    obtain ⟨m', s, hms, hm'4, hc⟩ := exists_prev_consec hr hm4
    have hlin : dVal m ≤ alphaC s * dVal m' + betaC s := by
      have hdvd := consec_dvd_linear hc; rw [hms] at hdvd
      exact Nat.le_of_dvd (by rcases hc.2.1 with rfl | rfl | rfl <;> simp [alphaC, betaC])
        hdvd
    have h10 : dVal m ≤ 10 * dVal m' := by
      have := hc.1.2
      rcases hc.2.1 with rfl | rfl | rfl <;> simp [alphaC, betaC] at hlin <;> omega
    by_cases hsq : dVal m' ≤ dVal m ^ 2
    · refine ⟨0, m', s, hc, hm'4, by omega, ?_, by simpa using lt_of_lt_of_le hgt h10,
        by rwa [hms]⟩
      rcases hc.2.1 with rfl | rfl | rfl <;> omega
    · have hgt' : B ^ 2 < dVal m' := by nlinarith
      have hs_pos : 0 < s := by rcases hc.2.1 with rfl | rfl | rfl <;> omega
      obtain ⟨t, m₁, s₁, hc₁, hm₁4, hle₁, hle₂, hpow, hsq₁⟩ :=
        ih m' (by omega) hm'4 (by nlinarith : 10 ≤ B ^ 2) hc.1 hgt'
      have hpow' : B ^ (2 ^ (t + 1)) < 10 * dVal m₁ := by
        rwa [pow_succ', pow_mul]
      refine ⟨t + 1, m₁, s₁, hc₁, hm₁4, by omega, ?_, hpow', hsq₁⟩
      rcases hc.2.1 with rfl | rfl | rfl <;> omega

/-! ### Part 2: Universal 16-case synchronization at `2p = k · D! - 2` -/

lemma gcd_eq_mod_triple {a b M : ℕ} (hdvd : Nat.gcd a b ∣ M) :
    Nat.gcd a b = Nat.gcd (Nat.gcd (a % M) M) (b % M) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.dvd_gcd ((Nat.dvd_mod_iff hdvd).mpr (Nat.gcd_dvd_left a b)) hdvd)
      ((Nat.dvd_mod_iff hdvd).mpr (Nat.gcd_dvd_right a b))
  · have hM : Nat.gcd (Nat.gcd (a % M) M) (b % M) ∣ M :=
      dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have ha : Nat.gcd (Nat.gcd (a % M) M) (b % M) ∣ a :=
      (Nat.dvd_mod_iff hM).mp (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    have hb : Nat.gcd (Nat.gcd (a % M) M) (b % M) ∣ b :=
      (Nat.dvd_mod_iff hM).mp (Nat.gcd_dvd_right _ _)
    exact Nat.dvd_gcd ha hb

def SyncAt (K u d : ℕ) : Prop := IsReset (K - u) ∧ dVal (K - u) = d

def gMod' (u d A c s M : ℕ) : ℕ :=
  let r := (u / d) % M
  Nat.gcd (Nat.gcd ((A * (M - r) + c) % M) M) ((d * (M - r) + s) % M)

lemma lin_mod_gen {K u d A c M : ℕ} (hK : u < K) (hd : 0 < d) (hM : 0 < M)
    (hu : d ∣ u) (hKM : d * M ∣ K) :
    (A * ((K - u) / d) + c) % M = (A * (M - (u / d) % M) + c) % M := by
  obtain ⟨k, hk⟩ := hKM
  set q0 := u / d
  have hu_eq : d * q0 = u := Nat.mul_div_cancel' hu
  have hqm : M * (q0 / M) + q0 % M = q0 := Nat.div_add_mod q0 M
  have hlt : q0 % M < M := Nat.mod_lt q0 hM
  have hkle : q0 / M + 1 ≤ k := by
    by_contra hgt
    have hk1 : k ≤ q0 / M := by omega
    have h1 : k * M ≤ q0 :=
      (Nat.mul_le_mul_right M hk1).trans (Nat.div_mul_le_self q0 M)
    have h2 : d * (k * M) ≤ d * q0 := Nat.mul_le_mul_left d h1
    have h3 : K = d * (k * M) := by rw [hk]; ring
    omega
  have hdiv : (K - u) / d = (k - (q0 / M + 1)) * M + (M - q0 % M) := by
    have hsub : k * M - q0 = (k - (q0 / M + 1)) * M + (M - q0 % M) := by
      have hkm : (k - (q0 / M + 1)) * M + (q0 / M + 1) * M = k * M := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hkle]
      have hsp : (q0 / M + 1) * M = M * (q0 / M) + M := by ring
      omega
    have hKu : K - u = d * (k * M - q0) := by
      rw [hk, show d * M * k = d * (k * M) by ring, ← hu_eq, ← Nat.mul_sub_left_distrib]
    rw [hKu, Nat.mul_div_cancel_left _ hd, hsub]
  rw [hdiv,
    show A * ((k - (q0 / M + 1)) * M + (M - q0 % M)) + c =
      (A * (M - q0 % M) + c) + A * (k - (q0 / M + 1)) * M by ring,
    Nat.add_mul_mod_self_right]

lemma dVal_at_s2 {K D u d : ℕ} (hD : 3000 ≤ D) (hDK : D.factorial ∣ K) (hK : 40 < K)
    (hu : u ≤ 30) (hd : 2 ≤ d) (hdu : d ∣ u) (hM : d * (d + 2) ≤ 3000) (hs : SyncAt K u d) :
    dVal (K - u + 2) = gMod' u d (d + 1) 1 2 (d + 2) := by
  have hdiv : d * (d + 2) ∣ K := dvd_trans (Nat.dvd_factorial (by positivity) (by omega)) hDK
  have hdvd : dVal (K - u + 2) ∣ d + 2 := hs.2 ▸ (dVal_dvd_linear_of_step hs.1).1
  have hq : a381466 (K - u) = (K - u) / d := by rw [a381466_of_reset hs.1, hs.2]
  have hdef : dVal (K - u + 2) =
      Nat.gcd ((d + 1) * ((K - u) / d) + 1) (d * ((K - u) / d) + 2) := by
    rw [dVal, show K - u + 2 - 1 = K - u + 1 by omega, a381466_step1 hs.1, hs.2, hq]
    congr 1; rw [Nat.mul_div_cancel' (hs.2 ▸ dVal_dvd (K - u))]
  rw [hdef, gcd_eq_mod_triple (hdef ▸ hdvd),
    lin_mod_gen (by omega) (by omega) (by omega) hdu hdiv,
    lin_mod_gen (by omega) (by omega) (by omega) hdu hdiv]
  rfl

lemma step2 {K D u d u' d' : ℕ} (hD : 3000 ≤ D) (hDK : D.factorial ∣ K) (hK : 40 < K)
    (h : u' + 2 = u ∧ u ≤ 30 ∧ 2 ≤ d ∧ d ∣ u ∧ d * (d + 2) ≤ 3000 ∧ 1 < d' ∧
      gMod' u d (d + 1) 1 2 (d + 2) = d')
    (hs : SyncAt K u d) : SyncAt K u' d' := by
  have heq : K - u' = K - u + 2 := by omega
  have hd' : dVal (K - u') = d' := by
    rw [heq, dVal_at_s2 hD hDK hK h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 hs, h.2.2.2.2.2.2]
  exact ⟨⟨by omega, hd' ▸ h.2.2.2.2.2.1⟩, hd'⟩

lemma step3 {K D u d u' d' : ℕ} (hD : 3000 ≤ D) (hDK : D.factorial ∣ K) (hK : 40 < K)
    (h : u' + 3 = u ∧ u ≤ 30 ∧ 2 ≤ d ∧ d ∣ u ∧ d * (3 * d + 3) ≤ 3000 ∧ 1 < d' ∧
      gMod' u d (d + 1) 1 2 (d + 2) = 1 ∧
      gMod' u d (2 * d + 1) 3 3 (3 * d + 3) = d')
    (hs : SyncAt K u d) : SyncAt K u' d' := by
  have hn2 : ¬IsReset (K - u + 2) := by
    have hg1 := (dVal_at_s2 hD hDK hK h.2.1 h.2.2.1 h.2.2.2.1 (by nlinarith) hs).trans
      h.2.2.2.2.2.2.1
    rintro ⟨_, hgt⟩; omega
  have hdiv : d * (3 * d + 3) ∣ K :=
    dvd_trans (Nat.dvd_factorial (by nlinarith) (by omega)) hDK
  have hdvd : dVal (K - u + 3) ∣ 3 * d + 3 := hs.2 ▸ (dVal_dvd_linear_of_step hs.1).2.1 hn2
  have hq : a381466 (K - u) = (K - u) / d := by rw [a381466_of_reset hs.1, hs.2]
  have hdef : dVal (K - u + 3) =
      Nat.gcd ((2 * d + 1) * ((K - u) / d) + 3) (d * ((K - u) / d) + 3) := by
    rw [dVal, show K - u + 3 - 1 = K - u + 2 by omega, a381466_step2 hs.1 hn2, hs.2, hq]
    congr 1; rw [Nat.mul_div_cancel' (hs.2 ▸ dVal_dvd (K - u))]
  have hd' : dVal (K - u') = d' := by
    rw [show K - u' = K - u + 3 by omega, hdef, gcd_eq_mod_triple (hdef ▸ hdvd),
      lin_mod_gen (by omega) (by omega) (by omega) h.2.2.2.1 hdiv,
      lin_mod_gen (by omega) (by omega) (by omega) h.2.2.2.1 hdiv]
    exact h.2.2.2.2.2.2.2
  exact ⟨⟨by omega, hd' ▸ h.2.2.2.2.2.1⟩, hd'⟩

lemma step4 {K D u d u' d' : ℕ} (hD : 3000 ≤ D) (hDK : D.factorial ∣ K) (hK : 40 < K)
    (h : u' + 4 = u ∧ u ≤ 30 ∧ 2 ≤ d ∧ d ∣ u ∧ d * (6 * d + 4) ≤ 3000 ∧ 1 < d' ∧
      gMod' u d (d + 1) 1 2 (d + 2) = 1 ∧
      gMod' u d (2 * d + 1) 3 3 (3 * d + 3) = 1 ∧
      gMod' u d (3 * d + 1) 6 4 (6 * d + 4) = d')
    (hs : SyncAt K u d) : SyncAt K u' d' := by
  have hn2 : ¬IsReset (K - u + 2) := by
    have hg1 := (dVal_at_s2 hD hDK hK h.2.1 h.2.2.1 h.2.2.2.1 (by nlinarith) hs).trans
      h.2.2.2.2.2.2.1
    rintro ⟨_, hgt⟩; omega
  have hdiv3 : d * (3 * d + 3) ∣ K :=
    dvd_trans (Nat.dvd_factorial (by nlinarith) (by nlinarith)) hDK
  have hq : a381466 (K - u) = (K - u) / d := by rw [a381466_of_reset hs.1, hs.2]
  have hn3 : ¬IsReset (K - u + 3) := by
    have hdvd3 : dVal (K - u + 3) ∣ 3 * d + 3 := hs.2 ▸ (dVal_dvd_linear_of_step hs.1).2.1 hn2
    have hdef3 : dVal (K - u + 3) =
        Nat.gcd ((2 * d + 1) * ((K - u) / d) + 3) (d * ((K - u) / d) + 3) := by
      rw [dVal, show K - u + 3 - 1 = K - u + 2 by omega, a381466_step2 hs.1 hn2, hs.2, hq]
      congr 1; rw [Nat.mul_div_cancel' (hs.2 ▸ dVal_dvd (K - u))]
    have hg3 : dVal (K - u + 3) = 1 := by
      rw [hdef3, gcd_eq_mod_triple (hdef3 ▸ hdvd3),
        lin_mod_gen (by omega) (by omega) (by omega) h.2.2.2.1 hdiv3,
        lin_mod_gen (by omega) (by omega) (by omega) h.2.2.2.1 hdiv3]
      exact h.2.2.2.2.2.2.2.1
    rintro ⟨_, hgt⟩; omega
  have hdiv4 : d * (6 * d + 4) ∣ K :=
    dvd_trans (Nat.dvd_factorial (by nlinarith) (by omega)) hDK
  have hdvd4 : dVal (K - u + 4) ∣ 6 * d + 4 := hs.2 ▸ (dVal_dvd_linear_of_step hs.1).2.2 hn2 hn3
  have hdef4 : dVal (K - u + 4) =
      Nat.gcd ((3 * d + 1) * ((K - u) / d) + 6) (d * ((K - u) / d) + 4) := by
    rw [dVal, show K - u + 4 - 1 = K - u + 3 by omega, a381466_step3 hs.1 hn2 hn3, hs.2, hq]
    congr 1; rw [Nat.mul_div_cancel' (hs.2 ▸ dVal_dvd (K - u))]
  have hd' : dVal (K - u') = d' := by
    rw [show K - u' = K - u + 4 by omega, hdef4, gcd_eq_mod_triple (hdef4 ▸ hdvd4),
      lin_mod_gen (by omega) (by omega) (by omega) h.2.2.2.1 hdiv4,
      lin_mod_gen (by omega) (by omega) (by omega) h.2.2.2.1 hdiv4]
    exact h.2.2.2.2.2.2.2.2
  exact ⟨⟨by omega, hd' ▸ h.2.2.2.2.2.1⟩, hd'⟩

lemma sync_to_two {K D j d : ℕ} (hD : 3000 ≤ D) (hDK : D.factorial ∣ K) (hK : 40 < K)
    (hj : j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30) (hd : 2 ≤ d) (hdj : d ∣ j)
    (hs : SyncAt K j d) : SyncAt K 2 2 := by
  have f12 : SyncAt K 12 2 → SyncAt K 2 2 := fun h => by
    have h1 : SyncAt K 9 9 := step3 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h
    have h2 : SyncAt K 6 2 := step3 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h1
    have h3 : SyncAt K 4 4 := step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h2
    exact step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h3
  have f18_2 : SyncAt K 18 2 → SyncAt K 2 2 := fun h => by
    have h1 : SyncAt K 16 2 := step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h
    exact f12 (step4 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h1)
  have f18_6 : SyncAt K 18 6 → SyncAt K 2 2 := fun h => by
    have h1 : SyncAt K 16 4 := step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h
    exact f12 (step4 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h1)
  have f21_3 : SyncAt K 21 3 → SyncAt K 2 2 := fun h =>
    f18_2 (step3 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h)
  have f24_2 : SyncAt K 24 2 → SyncAt K 2 2 := fun h =>
    f21_3 (step3 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h)
  have f24_4 : SyncAt K 24 4 → SyncAt K 2 2 := fun h =>
    f21_3 (step3 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h)
  have f25_5 : SyncAt K 25 5 → SyncAt K 2 2 := fun h => by
    have h1 : SyncAt K 22 2 := step3 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h
    have h2 : SyncAt K 20 4 := step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h1
    exact f18_6 (step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h2)
  have f26_2 : SyncAt K 26 2 → SyncAt K 2 2 := fun h =>
    f24_2 (step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h)
  have f28_2 : SyncAt K 28 2 → SyncAt K 2 2 := fun h =>
    f24_4 (step4 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h)
  have f28_4 : SyncAt K 28 4 → SyncAt K 2 2 := fun h =>
    f26_2 (step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h)
  have f28_7 : SyncAt K 28 7 → SyncAt K 2 2 := fun h =>
    f24_2 (step4 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h)
  have hle : d ≤ j := Nat.le_of_dvd (by rcases hj with rfl | rfl | rfl | rfl <;> omega) hdj
  rcases hj with rfl | rfl | rfl | rfl
  · rcases (show d = 3 ∨ d = 9 ∨ d = 27 by interval_cases d <;> omega) with rfl | rfl | rfl
    · exact f25_5 (step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs)
    · have h1 : SyncAt K 24 6 := step3 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs
      have h2 : SyncAt K 21 7 := step3 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h1
      exact f18_6 (step3 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) h2)
    · exact f24_4 (step3 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs)
  · rcases (show d = 2 ∨ d = 4 ∨ d = 7 ∨ d = 14 ∨ d = 28 by interval_cases d <;> omega) with
      rfl | rfl | rfl | rfl | rfl
    · exact f28_2 hs
    · exact f28_4 hs
    · exact f28_7 hs
    · exact f25_5 (step3 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs)
    · exact f26_2 (step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs)
  · have hd29 : d = 29 := by interval_cases d <;> omega
    subst hd29
    exact f26_2 (step3 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs)
  · rcases (show d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 10 ∨ d = 15 ∨ d = 30 by
      interval_cases d <;> omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact f28_4 (step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs)
    · exact f26_2 (step4 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs)
    · exact f28_7 (step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs)
    · exact f28_2 (step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs)
    · exact f28_4 (step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs)
    · exact f26_2 (step4 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs)
    · exact f28_2 (step2 hD hDK hK (by repeat (first | refine And.intro ?_ ?_ | rfl | omega)) hs)

lemma bad_prime_witness {D p : ℕ} (hD : 3000 ≤ D) (hp_gt : D.factorial < p)
    (hmod : (p : ZMod (D.factorial / 2)) = -1) (hbad : 2 * p ≤ a381466 (2 * p)) :
    ∃ t h s d₁ d₂,
      27 ≤ h ∧ h ≤ 32 + 4 * t ∧ h + 4 ≤ 2 * p ∧
      (s = 2 ∨ s = 3 ∨ s = 4) ∧
      2 ≤ d₁ ∧ 2 ≤ d₂ ∧
      D ^ (2 ^ t) < 10 * d₁ ∧ d₁ ^ 2 ≤ 64 * p ∧
      d₁ ≤ d₂ ^ 2 ∧ d₂ ∣ alphaC s * d₁ + betaC s ∧
      d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂ ∧
      d₁ ∣ 2 * p - h ∧ d₂ ∣ 2 * p - h + s ∧
      Nat.gcd (D.factorial / 2) d₁ ≤ h + 2 ∧
      Nat.gcd (D.factorial / 2) d₂ ≤ h + 2 := by
  set q := D.factorial / 2
  have h2dvd : 2 ∣ D.factorial := Nat.dvd_factorial (by omega) (by omega)
  have hfac : 2 * q = D.factorial := Nat.mul_div_cancel' h2dvd
  have hfac_pos : 40 < D.factorial := by
    have : (5 : ℕ).factorial ≤ D.factorial := Nat.factorial_le (by omega)
    norm_num [Nat.factorial] at this; omega
  have hqdvd : q ∣ p + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, hmod, Nat.cast_one, neg_add_cancel]
  obtain ⟨k, hk⟩ := hqdvd
  have hK_eq : 2 * p + 2 = D.factorial * k :=
    calc 2 * p + 2 = 2 * (p + 1) := by ring
      _ = 2 * (q * k) := by rw [hk]
      _ = (2 * q) * k := by ring
      _ = D.factorial * k := by rw [hfac]
  set K := 2 * p + 2
  have hDK : D.factorial ∣ K := ⟨k, hK_eq⟩
  have hK_gt : 40 < K := by omega
  have hn0_ex : ∃ j, (j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30) ∧ IsReset (K - j) := by
    rcases exists_reset_in_window (K - 27) (by omega) with h | h | h | h
    · exact ⟨27, Or.inl rfl, h⟩
    · exact ⟨28, Or.inr (Or.inl rfl), by rwa [show K - 28 = K - 27 - 1 by omega]⟩
    · exact ⟨29, Or.inr (Or.inr (Or.inl rfl)), by rwa [show K - 29 = K - 27 - 2 by omega]⟩
    · exact ⟨30, Or.inr (Or.inr (Or.inr rfl)), by rwa [show K - 30 = K - 27 - 3 by omega]⟩
  obtain ⟨j, hj, hr0⟩ := hn0_ex
  have hd0_gt : D < dVal (K - j) := by
    by_contra hle
    push Not at hle
    have hd_K : dVal (K - j) ∣ K :=
      dvd_trans (Nat.dvd_factorial (dVal_pos (by omega)) hle) hDK
    have hd_j : dVal (K - j) ∣ j := by
      have h1 := dVal_dvd (K - j)
      exact (Nat.dvd_add_right h1).mp (by
        rw [show K - j + j = K by rcases hj with rfl | rfl | rfl | rfl <;> omega]; exact hd_K)
    have hs2 := sync_to_two hD hDK hK_gt hj hr0.2 hd_j ⟨hr0, rfl⟩
    have hlt : a381466 (2 * p) < 2 * p := by
      have : K - 2 = 2 * p := by omega
      rw [← this]; exact a381466_lt_of_reset hs2.1
    omega
  have hj_bds : 27 ≤ j ∧ j ≤ 30 := by rcases hj with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨t, m₁, s, hc, hm₁4, hms_le, hm_le, hpow, hsq⟩ :=
    exists_bad_consec_pair (m := K - j) (by omega) (by omega) hr0 hd0_gt
  set d₁ := dVal m₁
  set d₂ := dVal (m₁ + s)
  set h := 2 * p - m₁
  have hs_bds : 2 ≤ s ∧ s ≤ 4 := by rcases hc.2.1 with rfl | rfl | rfl <;> omega
  have hm₁_eq : 2 * p - h = m₁ := by omega
  have hd₁_sq : d₁ ^ 2 ≤ 64 * p :=
    (dVal_sq_le_and_two_le m₁ hm₁4 hc.1).2.trans (by omega)
  have hqK : q ∣ K := ⟨2 * k, by rw [show K = D.factorial * k from hK_eq, ← hfac]; ring⟩
  have hgcd1 : Nat.gcd q d₁ ≤ h + 2 := by
    have h1 : Nat.gcd q d₁ ∣ m₁ := dvd_trans (Nat.gcd_dvd_right _ _) (dVal_dvd m₁)
    have h2 : Nat.gcd q d₁ ∣ K := dvd_trans (Nat.gcd_dvd_left _ _) hqK
    have h3 : Nat.gcd q d₁ ∣ h + 2 := (Nat.dvd_add_right h1).mp (by
      rw [show m₁ + (h + 2) = K by omega]; exact h2)
    exact Nat.le_of_dvd (by omega) h3
  have hgcd2 : Nat.gcd q d₂ ≤ h + 2 := by
    have h1 : Nat.gcd q d₂ ∣ m₁ + s := dvd_trans (Nat.gcd_dvd_right _ _) (dVal_dvd (m₁ + s))
    have h2 : Nat.gcd q d₂ ∣ K := dvd_trans (Nat.gcd_dvd_left _ _) hqK
    have h3 : Nat.gcd q d₂ ∣ h + 2 - s := (Nat.dvd_add_right h1).mp (by
      rw [show m₁ + s + (h + 2 - s) = K by omega]; exact h2)
    exact (Nat.le_of_dvd (by omega) h3).trans (by omega)
  exact ⟨t, h, s, d₁, d₂, by omega, by omega, by omega, hc.2.1, hc.1.2, hc.2.2.1.2,
    hpow, hd₁_sq, hsq, consec_dvd_linear hc, consec_mul_le_four_lcm hc,
    by rw [hm₁_eq]; exact dVal_dvd m₁, by rw [hm₁_eq]; exact dVal_dvd (m₁ + s),
    hgcd1, hgcd2⟩

/-! ### Part 3: Self-contained elementary Selberg upper-bound sieve (Brun-Titchmarsh) -/

lemma geom_sum_le_inv {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ k ∈ range n, x ^ k ≤ (1 - x)⁻¹ := by
  rw [geom_sum_eq hx1.ne]
  have h1 : x - 1 ≠ 0 := by linarith
  have h2 : 1 - x ≠ 0 := by linarith
  have heq : (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) := by field_simp [h1, h2]; ring
  rw [heq, div_le_iff₀ (by linarith), inv_mul_cancel₀ h2]
  linarith [pow_nonneg hx0 n]

lemma log_succ_le_harmonic (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [show Icc 1 (z + 1) = insert (z + 1) (Icc 1 z) by
      ext x; simp only [mem_insert, mem_Icc]; omega,
      sum_insert (by simp)]
    have hz : (0 : ℝ) < (z : ℝ) + 1 := by positivity
    have hstep : Real.log ((z : ℝ) + 2) - Real.log ((z : ℝ) + 1) ≤ ((z : ℝ) + 1)⁻¹ := by
      rw [← Real.log_div (by positivity) hz.ne',
        show ((z : ℝ) + 2) / ((z : ℝ) + 1) = ((z : ℝ) + 1)⁻¹ + 1 by field_simp; ring]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hcast : ((z + 1 : ℕ) : ℝ) + 1 = (z : ℝ) + 2 := by push_cast; ring
    have hcast1 : ((z + 1 : ℕ) : ℝ) = (z : ℝ) + 1 := by push_cast; ring
    rw [hcast, hcast1]
    linarith

lemma totient_div_eq_prod {Q : ℕ} (hQ : 0 < Q) :
    (Q : ℝ) / (Q.totient : ℝ) = ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hQt : (0 : ℝ) < Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ)
  have h1 := Nat.totient_eq_mul_prod_factors Q
  have hcast : (Q.totient : ℝ) = (Q : ℝ) * ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hrat : ((Q.totient : ℚ) : ℝ) =
        (((Q : ℚ) * ∏ p ∈ Q.primeFactors, (1 - (p : ℚ)⁻¹)) : ℝ) := by
      exact_mod_cast h1
    simpa [Rat.cast_mul, Rat.cast_prod] using hrat
  have hfac_ne : ∀ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 := fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  rw [div_eq_iff hQt.ne', hcast]
  calc (Q : ℝ) = (Q : ℝ) * ∏ p ∈ Q.primeFactors, ((1 - (p : ℝ)⁻¹)⁻¹ * (1 - (p : ℝ)⁻¹)) := by
        rw [prod_eq_one fun p hp => inv_mul_cancel₀ (hfac_ne p hp), mul_one]
    _ = (∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) *
          ((Q : ℝ) * ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)) := by
        rw [prod_mul_distrib]; ring

lemma totient_eq_prod_of_squarefree {m : ℕ} (hm : Squarefree m) :
    (m.totient : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      obtain ⟨k, rfl⟩ := hpm
      have hcop : Nat.Coprime p k := by
        rw [hp.coprime_iff_not_dvd]
        intro hpk; obtain ⟨r, rfl⟩ := hpk
        exact hp.not_isUnit (hm p ⟨r, by ring⟩)
      have hk_sq : Squarefree k := hm.squarefree_of_dvd (dvd_mul_left k p)
      have hk0 : k ≠ 0 := hk_sq.ne_zero
      have hpf : (p * k).primeFactors = insert p k.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hk0, hp.primeFactors, singleton_union]
      have hp_not : p ∉ k.primeFactors := fun h =>
        (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
      rw [hpf, prod_insert hp_not, Nat.totient_mul hcop, Nat.totient_prime hp,
        Nat.cast_mul, ih k (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt) hk_sq hk0,
        Nat.cast_sub hp.one_lt.le, Nat.cast_one]

lemma sum_smooth_inv_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ u ∈ (Icc 1 z).filter (fun u => u.primeFactors ⊆ S), (u : ℝ)⁻¹ ≤
      ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : (Icc 1 z).filter (fun u => u.primeFactors ⊆ ∅) =
        if 1 ≤ z then {1} else ∅ := by
      ext u; simp only [subset_empty, Nat.primeFactors_eq_empty, mem_filter, mem_Icc]
      split_ifs with hz
      · simp only [mem_singleton]; omega
      · simp only [notMem_empty, iff_false]; omega
    rw [heq, prod_empty]; split_ifs <;> simp
  | @insert p S hp ih =>
    have hpp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    let A := (Icc 1 z).filter (fun u => u.primeFactors ⊆ insert p S)
    let B := (Icc 1 z).filter (fun u => u.primeFactors ⊆ S)
    let f : ℕ → ℕ × ℕ := fun u => (u / p ^ u.factorization p, u.factorization p)
    have hpow_dvd : ∀ u : ℕ, p ^ u.factorization p ∣ u := fun u =>
      Nat.ordProj_dvd u p
    have hf_mem : ∀ u ∈ A, f u ∈ B ×ˢ range (z + 1) := by
      intro u hu
      simp only [A, mem_filter, mem_Icc] at hu
      have hu0 : u ≠ 0 := by omega
      set e := u.factorization p
      set u' := u / p ^ e
      have hdvd := hpow_dvd u
      have hu'_pos : 1 ≤ u' := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hpp.pos e)
      have hu'_le : u' ≤ z := (Nat.div_le_self u _).trans hu.1.2
      have hnot : ¬(p ∣ u') := Nat.not_dvd_ordCompl hpp hu0
      have hpf : u'.primeFactors ⊆ S := by
        intro q hq
        have hqu : q ∈ u.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
            dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hdvd), hu0⟩
        rcases mem_insert.mp (hu.2 hqu) with rfl | hqS
        · exact absurd (Nat.dvd_of_mem_primeFactors hq) hnot
        · exact hqS
      have he_lt : e < z + 1 := by
        have h1 : e < p ^ e := Nat.lt_pow_self hpp.one_lt
        have h2 : p ^ e ≤ u := Nat.le_of_dvd (by omega) hdvd
        omega
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu'_pos, hu'_le⟩, hpf⟩,
        mem_range.mpr he_lt⟩
    have hcalc : ∑ u ∈ A, (u : ℝ)⁻¹ ≤
        (∑ u' ∈ B, (u' : ℝ)⁻¹) * (∑ e ∈ range (z + 1), ((p : ℝ)⁻¹) ^ e) := by
      rw [sum_mul_sum, ← sum_product']
      have heq : ∑ u ∈ A, (u : ℝ)⁻¹ = ∑ u ∈ A, ((f u).1 : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ (f u).2 :=
        sum_congr rfl fun u _ => by
          have hm := Nat.div_mul_cancel (hpow_dvd u)
          conv_lhs => rw [← hm]
          rw [Nat.cast_mul, Nat.cast_pow, mul_inv, inv_pow]
      rw [heq]
      have hinj : Set.InjOn f A := fun u₁ _ u₂ _ h12 => by
        have e1 : (f u₁).1 = (f u₂).1 := congrArg Prod.fst h12
        have e2 : (f u₁).2 = (f u₂).2 := congrArg Prod.snd h12
        rw [← Nat.div_mul_cancel (hpow_dvd u₁), ← Nat.div_mul_cancel (hpow_dvd u₂)]
        exact congrArg₂ (· * ·) e1 (congrArg (p ^ ·) e2)
      rw [← sum_image (f := fun x : ℕ × ℕ => (x.1 : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ x.2) hinj]
      exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact hf_mem u hu) (fun _ _ _ => by positivity)
    have hgeom : ∑ e ∈ range (z + 1), ((p : ℝ)⁻¹) ^ e ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
      have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hpp.two_le
      exact geom_sum_le_inv (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) (z + 1)
    rw [prod_insert hp, mul_comm (1 - (p : ℝ)⁻¹)⁻¹]
    exact hcalc.trans (mul_le_mul (ih hS') hgeom (by positivity)
      (prod_nonneg fun q hq => inv_nonneg.mpr (by
        have : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (hS' q hq).two_le
        linarith [inv_lt_one_of_one_lt₀ (show (1 : ℝ) < q by linarith)])))

lemma sum_exact_rad_inv_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    ∑ v ∈ (Icc 1 z).filter (fun v => v.primeFactors = S), (v : ℝ)⁻¹ ≤
      ∏ p ∈ S, ((p : ℝ) - 1)⁻¹ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : (Icc 1 z).filter (fun v => v.primeFactors = ∅) =
        if 1 ≤ z then {1} else ∅ := by
      ext v; simp only [Nat.primeFactors_eq_empty, mem_filter, mem_Icc]
      split_ifs <;> simp <;> omega
    rw [heq, prod_empty]; split_ifs <;> simp
  | @insert p S hp ih =>
    have hpp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    let A := (Icc 1 z).filter (fun v => v.primeFactors = insert p S)
    let B := (Icc 1 z).filter (fun v => v.primeFactors = S)
    let f : ℕ → ℕ × ℕ := fun v => (v / p ^ v.factorization p, v.factorization p)
    have hf_mem : ∀ v ∈ A, f v ∈ B ×ˢ Icc 1 z := by
      intro v hv
      simp only [A, mem_filter, mem_Icc] at hv
      have hv0 : v ≠ 0 := by omega
      set e := v.factorization p
      set v' := v / p ^ e
      have hdvd : p ^ e ∣ v := Nat.ordProj_dvd v p
      have hpv : p ∈ v.primeFactors := hv.2 ▸ mem_insert_self p S
      have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hpp hv0 (Nat.dvd_of_mem_primeFactors hpv)
      have hez : e ≤ z :=
        (Nat.lt_pow_self hpp.one_lt).le.trans ((Nat.le_of_dvd (by omega) hdvd).trans hv.1.2)
      have hv'1 : 1 ≤ v' := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hpp.pos e)
      have hv'z : v' ≤ z := (Nat.div_le_self v _).trans hv.1.2
      have hcop : Nat.Coprime v' (p ^ e) :=
        (hpp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hpp hv0)).symm.pow_right e
      have hpf_union : insert p S = v'.primeFactors ∪ {p} := by
        rw [← hv.2, ← Nat.div_mul_cancel hdvd,
          Nat.primeFactors_mul (by omega) (pow_ne_zero e hpp.ne_zero),
          Nat.primeFactors_prime_pow (by omega) hpp]
      have hp_not : p ∉ v'.primeFactors := fun h =>
        Nat.not_dvd_ordCompl hpp hv0 (Nat.dvd_of_mem_primeFactors h)
      have hpf : v'.primeFactors = S := by
        ext q; constructor
        · intro hq
          have : q ∈ insert p S := hpf_union ▸ mem_union_left _ hq
          rcases mem_insert.mp this with rfl | hqS
          · exact absurd hq hp_not
          · exact hqS
        · intro hqS
          have : q ∈ v'.primeFactors ∪ {p} := hpf_union ▸ mem_insert_of_mem hqS
          rcases mem_union.mp this with hq | hqp
          · exact hq
          · rw [mem_singleton] at hqp; subst hqp; exact absurd hqS hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hv'1, hv'z⟩, hpf⟩,
        mem_Icc.mpr ⟨he1, hez⟩⟩
    have hcalc : ∑ v ∈ A, (v : ℝ)⁻¹ ≤
        (∑ v' ∈ B, (v' : ℝ)⁻¹) * (∑ e ∈ Icc 1 z, ((p : ℝ)⁻¹) ^ e) := by
      rw [sum_mul_sum, ← sum_product']
      have heq : ∑ v ∈ A, (v : ℝ)⁻¹ = ∑ v ∈ A, ((f v).1 : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ (f v).2 :=
        sum_congr rfl fun v _ => by
          conv_lhs => rw [← Nat.div_mul_cancel (Nat.ordProj_dvd v p)]
          rw [Nat.cast_mul, Nat.cast_pow, mul_inv, inv_pow]
      rw [heq]
      have hinj : Set.InjOn f A := fun v₁ _ v₂ _ h12 => by
        rw [← Nat.div_mul_cancel (Nat.ordProj_dvd v₁ p),
          ← Nat.div_mul_cancel (Nat.ordProj_dvd v₂ p)]
        exact congrArg₂ (· * ·) (congrArg Prod.fst h12)
          (congrArg (p ^ ·) (congrArg Prod.snd h12))
      rw [← sum_image (f := fun x : ℕ × ℕ => (x.1 : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ x.2) hinj]
      exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hx; exact hf_mem v hv) (fun _ _ _ => by positivity)
    have hgeom : ∑ e ∈ Icc 1 z, ((p : ℝ)⁻¹) ^ e ≤ ((p : ℝ) - 1)⁻¹ := by
      have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hpp.two_le
      have hr_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hshift : ∑ e ∈ Icc 1 z, ((p : ℝ)⁻¹) ^ e =
          (p : ℝ)⁻¹ * ∑ k ∈ range z, ((p : ℝ)⁻¹) ^ k := by
        rw [mul_sum]
        refine sum_bij (fun e _ => e - 1) (fun e he => by rw [mem_Icc] at he; rw [mem_range]; omega)
          (fun e₁ h₁ e₂ h₂ h => by rw [mem_Icc] at h₁ h₂; omega)
          (fun k hk => ⟨k + 1, by rw [mem_range] at hk; rw [mem_Icc]; omega, by omega⟩)
          (fun e he => by rw [mem_Icc] at he; rw [← pow_succ', show e - 1 + 1 = e by omega])
      rw [hshift]
      refine (mul_le_mul_of_nonneg_left (geom_sum_le_inv (by positivity) hr_lt z)
        (by positivity)).trans_eq ?_
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h1p : 1 - (p : ℝ)⁻¹ ≠ 0 := by linarith
      field_simp [hp0, hp1, h1p]
    rw [prod_insert hp, mul_comm ((p : ℝ) - 1)⁻¹]
    exact hcalc.trans (mul_le_mul (ih hS') hgeom (by positivity)
      (prod_nonneg fun q hq => inv_nonneg.mpr (by
        have : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (hS' q hq).two_le; linarith)))

lemma squarefree_and_primeFactors_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Squarefree]
  | @insert p S hp ih =>
    have hpp : p.Prime := hS p (mem_insert_self p S)
    obtain ⟨hsq, hpf⟩ := ih fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) :=
      hpp.coprime_iff_not_dvd.mpr fun hdvd =>
        hp (hpf ▸ Nat.mem_primeFactors.mpr ⟨hpp, hdvd, hsq.ne_zero⟩)
    rw [prod_insert hp]
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, hsq⟩, ?_⟩
    rw [Nat.primeFactors_mul hpp.ne_zero hsq.ne_zero, hpp.primeFactors, hpf, singleton_union]

lemma harmonic_le_selberg_J {Q z : ℕ} (hQ : 0 < Q) :
    let Dz := (Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime Q)
    ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ ≤ ((Q : ℝ) / Q.totient) * ∑ m ∈ Dz, (m.totient : ℝ)⁻¹ := by
  classical
  intro Dz
  let U := (Icc 1 z).filter (fun u => u.primeFactors ⊆ Q.primeFactors)
  let V := (Icc 1 z).filter (fun v => v.Coprime Q)
  -- Split every `n ∈ Icc 1 z` uniquely into `u ∈ U` and `v ∈ V` with `n = u * v`.
  let uPart : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors.filter (· ∣ Q), p ^ n.factorization p
  let vPart : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors.filter (fun p => ¬(p ∣ Q)), p ^ n.factorization p
  have huv_mul : ∀ n ∈ Icc 1 z, uPart n * vPart n = n := fun n hn => by
    have hn0 : n ≠ 0 := by rw [mem_Icc] at hn; omega
    dsimp only [uPart, vPart]
    rw [← prod_union (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1), filter_union_filter_not_eq]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hpf_prod_sub : ∀ (T : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ T, p.Prime) →
      (∏ p ∈ T, p ^ e p).primeFactors ⊆ T := by
    intro T e hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      rw [prod_insert hp]
      have hpp := hT p (mem_insert_self p T)
      have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
      have hne1 : p ^ e p ≠ 0 := pow_ne_zero _ hpp.ne_zero
      have hne2 : ∏ q ∈ T, q ^ e q ≠ 0 :=
        prod_ne_zero_iff.mpr fun q hq => pow_ne_zero _ (hT' q hq).ne_zero
      rw [Nat.primeFactors_mul hne1 hne2]
      refine union_subset ?_ ((ih hT').trans (subset_insert p T))
      by_cases he0 : e p = 0
      · simp [he0]
      · rw [Nat.primeFactors_prime_pow he0 hpp, singleton_subset_iff]; exact mem_insert_self p T
  have huv_mem : ∀ n ∈ Icc 1 z, (uPart n, vPart n) ∈ U ×ˢ V := by
    intro n hn
    have hmul := huv_mul n hn
    rw [mem_Icc] at hn
    have hu1 : 1 ≤ uPart n := by
      rcases Nat.eq_zero_or_pos (uPart n) with h0 | hp
      · rw [h0, zero_mul] at hmul; omega
      · exact hp
    have hv1 : 1 ≤ vPart n := by
      rcases Nat.eq_zero_or_pos (vPart n) with h0 | hp
      · rw [h0, mul_zero] at hmul; omega
      · exact hp
    have hu_le : uPart n ≤ z := (Nat.le_mul_of_pos_right _ hv1).trans (hmul.le.trans hn.2)
    have hv_le : vPart n ≤ z := (Nat.le_mul_of_pos_left _ hu1).trans (hmul.le.trans hn.2)
    have hu_pf : (uPart n).primeFactors ⊆ Q.primeFactors := by
      refine (hpf_prod_sub _ _ fun p hp =>
        Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).trans fun p hp => ?_
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2, by omega⟩
    have hv_cop : (vPart n).Coprime Q := by
      have hv0 : vPart n ≠ 0 := Nat.ne_of_gt hv1
      refine Nat.coprime_of_dvd' fun p hpp hpv hpQ => ?_
      have hmem := hpf_prod_sub _ _
        (fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)
        (Nat.mem_primeFactors.mpr ⟨hpp, hpv, hv0⟩)
      exact ((mem_filter.mp hmem).2 hpQ).elim
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hu1, hu_le⟩, hu_pf⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hv1, hv_le⟩, hv_cop⟩⟩
  have hstep1 : ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ ≤
      (∑ u ∈ U, (u : ℝ)⁻¹) * (∑ v ∈ V, (v : ℝ)⁻¹) := by
    rw [sum_mul_sum, ← sum_product']
    have heq : ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ =
        ∑ n ∈ Icc 1 z, (uPart n : ℝ)⁻¹ * (vPart n : ℝ)⁻¹ :=
      sum_congr rfl fun n hn => by
        conv_lhs => rw [← huv_mul n hn]
        rw [Nat.cast_mul, mul_inv]
    rw [heq]
    have hinj : Set.InjOn (fun n => (uPart n, vPart n)) (Icc 1 z) := fun n₁ h₁ n₂ h₂ h12 => by
      have e1 : uPart n₁ = uPart n₂ := congrArg Prod.fst h12
      have e2 : vPart n₁ = vPart n₂ := congrArg Prod.snd h12
      rw [← huv_mul n₁ h₁, ← huv_mul n₂ h₂, e1, e2]
    rw [← sum_image (f := fun x : ℕ × ℕ => (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹) hinj]
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hx; exact huv_mem n hn) (fun _ _ _ => by positivity)
  have hU_le : ∑ u ∈ U, (u : ℝ)⁻¹ ≤ (Q : ℝ) / Q.totient := by
    rw [totient_div_eq_prod hQ]
    exact sum_smooth_inv_le Q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) z
  have hV_le : ∑ v ∈ V, (v : ℝ)⁻¹ ≤ ∑ m ∈ Dz, (m.totient : ℝ)⁻¹ := by
    let rad : ℕ → ℕ := fun v => ∏ p ∈ v.primeFactors, p
    have hrad_mem : ∀ v ∈ V, rad v ∈ Dz := fun v hv => by
      simp only [V, mem_filter, mem_Icc] at hv
      obtain ⟨hsq, hpf⟩ := squarefree_and_primeFactors_prod v.primeFactors
        fun p hp => Nat.prime_of_mem_primeFactors hp
      have hdvd : rad v ∣ v := by
        conv_rhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : v ≠ 0)]
        exact prod_dvd_prod_of_dvd _ _ fun p hp =>
          dvd_pow_self p (Finsupp.mem_support_iff.mp (by simpa using hp))
      have h1 : 1 ≤ rad v := Nat.pos_of_ne_zero hsq.ne_zero
      have hz' : rad v ≤ z := (Nat.le_of_dvd (by omega) hdvd).trans hv.1.2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, hz'⟩, hsq, hv.2.coprime_dvd_left hdvd⟩
    rw [← sum_fiberwise_of_maps_to hrad_mem]
    refine sum_le_sum fun m hm => ?_
    have hm_sq : Squarefree m := (mem_filter.mp hm).2.1
    have hsub : V.filter (fun v => rad v = m) ⊆
        (Icc 1 z).filter (fun v => v.primeFactors = m.primeFactors) := fun v hv => by
      simp only [mem_filter, V] at hv
      refine mem_filter.mpr ⟨hv.1.1, ?_⟩
      rw [← hv.2]
      exact (squarefree_and_primeFactors_prod v.primeFactors
        fun p hp => Nat.prime_of_mem_primeFactors hp).2.symm
    calc ∑ v ∈ V.filter (fun v => rad v = m), (v : ℝ)⁻¹
        ≤ ∑ v ∈ (Icc 1 z).filter (fun v => v.primeFactors = m.primeFactors), (v : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∏ p ∈ m.primeFactors, ((p : ℝ) - 1)⁻¹ :=
          sum_exact_rad_inv_le m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) z
      _ = (m.totient : ℝ)⁻¹ := by
          rw [totient_eq_prod_of_squarefree hm_sq, prod_inv_distrib]
  exact hstep1.trans (mul_le_mul hU_le hV_le (sum_nonneg fun _ _ => by positivity) (by positivity))

noncomputable def muSign (n : ℕ) : ℝ := (-1 : ℝ) ^ n.primeFactors.card

lemma muSign_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    muSign (a * b) = muSign a * muSign b := by
  simp only [muSign, Nat.primeFactors_mul ha hb]
  have hdisj : Disjoint a.primeFactors b.primeFactors :=
    disjoint_left.mpr fun p hpa hpb =>
      (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
        (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))
  rw [card_union_of_disjoint hdisj, pow_add]

lemma muSign_sq (n : ℕ) : muSign n * muSign n = 1 := by
  simp only [muSign, ← pow_add, ← two_mul, pow_mul]; norm_num

lemma sum_divisors_muSign {r : ℕ} (hr : Squarefree r) :
    ∑ a ∈ r.divisors, muSign a = if r = 1 then 1 else 0 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr1 : r = 1
    · subst hr1; simp [muSign]
    · rw [if_neg hr1]
      obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd hr1
      obtain ⟨k, rfl⟩ := hpr
      have hcop : p.Coprime k := hp.coprime_iff_not_dvd.mpr fun hpk => by
        obtain ⟨t, rfl⟩ := hpk
        exact hp.not_isUnit (hr p ⟨t, by ring⟩)
      have hk_sq : Squarefree k := hr.squarefree_of_dvd (dvd_mul_left k p)
      have hdiv_eq : (p * k).divisors = k.divisors ∪ k.divisors.image (p * ·) := by
        ext d; simp only [Nat.mem_divisors, ne_eq, mul_eq_zero, hp.ne_zero, hk_sq.ne_zero,
          or_self, not_false_eq_true, and_true, mem_union, mem_image]
        constructor
        · intro hd
          by_cases hpd : p ∣ d
          · obtain ⟨c, rfl⟩ := hpd
            exact Or.inr ⟨c, (mul_dvd_mul_iff_left hp.ne_zero).mp hd, rfl⟩
          · exact Or.inl ((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd)
        · rintro (hd | ⟨c, hc, rfl⟩)
          · exact dvd_mul_of_dvd_right hd p
          · exact mul_dvd_mul_left p hc
      have hdisj : Disjoint k.divisors (k.divisors.image (p * ·)) :=
        disjoint_left.mpr fun d hdk hdp => by
          obtain ⟨c, _, rfl⟩ := mem_image.mp hdp
          exact (hp.coprime_iff_not_dvd.mp hcop)
            (dvd_trans (dvd_mul_right p c) (Nat.dvd_of_mem_divisors hdk))
      have hmu_p : muSign p = -1 := by simp [muSign, hp.primeFactors]
      rw [hdiv_eq, sum_union hdisj, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      have hneg : ∑ c ∈ k.divisors, muSign (p * c) = -(∑ c ∈ k.divisors, muSign c) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun c hc => ?_
        have hc0 : c ≠ 0 := ne_zero_of_dvd_ne_zero hk_sq.ne_zero (Nat.dvd_of_mem_divisors hc)
        rw [muSign_mul hp.ne_zero hc0 (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hc)),
          hmu_p, neg_one_mul]
      rw [hneg, add_neg_cancel]

lemma sum_divisors_inv_totient {d : ℕ} (hd : Squarefree d) :
    ∑ a ∈ d.divisors, (a.totient : ℝ)⁻¹ = (d : ℝ) / d.totient := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst hd1; simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨k, rfl⟩ := hpd
      have hcop : p.Coprime k := hp.coprime_iff_not_dvd.mpr fun hpk => by
        obtain ⟨t, rfl⟩ := hpk
        exact hp.not_isUnit (hd p ⟨t, by ring⟩)
      have hk_sq : Squarefree k := hd.squarefree_of_dvd (dvd_mul_left k p)
      have hdiv_eq : (p * k).divisors = k.divisors ∪ k.divisors.image (p * ·) := by
        ext a; simp only [Nat.mem_divisors, ne_eq, mul_eq_zero, hp.ne_zero, hk_sq.ne_zero,
          or_self, not_false_eq_true, and_true, mem_union, mem_image]
        exact ⟨fun ha => if hpa : p ∣ a then
            let ⟨c, hc⟩ := hpa; Or.inr ⟨c, (mul_dvd_mul_iff_left hp.ne_zero).mp (hc ▸ ha), hc.symm⟩
          else Or.inl ((hp.coprime_iff_not_dvd.mpr hpa).symm.dvd_of_dvd_mul_left ha),
          fun h => h.elim (fun ha => dvd_mul_of_dvd_right ha p)
            (fun ⟨_, hc, hca⟩ => hca ▸ mul_dvd_mul_left p hc)⟩
      have hdisj : Disjoint k.divisors (k.divisors.image (p * ·)) :=
        disjoint_left.mpr fun a hak hap => by
          obtain ⟨c, _, rfl⟩ := mem_image.mp hap
          exact (hp.coprime_iff_not_dvd.mp hcop)
            (dvd_trans (dvd_mul_right p c) (Nat.dvd_of_mem_divisors hak))
      rw [hdiv_eq, sum_union hdisj, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      have hmul_sum : ∑ c ∈ k.divisors, ((p * c).totient : ℝ)⁻¹ =
          ((p : ℝ) - 1)⁻¹ * ∑ c ∈ k.divisors, (c.totient : ℝ)⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl fun c hc => ?_
        rw [Nat.totient_mul (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hc)),
          Nat.totient_prime hp, Nat.cast_mul, mul_inv, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.two_le; linarith
      have hkt : (0 : ℝ) < k.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hk_sq.ne_zero))
      rw [hmul_sum, ih k (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk_sq.ne_zero) hp.one_lt) hk_sq,
        Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      field_simp [hp1.ne', hkt.ne']; ring

lemma card_mod_approx (Y M c : ℕ) (hM : 0 < M) (hc0 : c ≠ 0) (hc : c < M) :
    |(((Icc 1 Y).filter (fun n => n % M = c)).card : ℝ) - (Y : ℝ) / M| ≤ 1 := by
  set S := (Icc 1 Y).filter (fun n => n % M = c)
  have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  by_cases hYc : Y < c
  · have hempty : S = ∅ := by
      ext n; simp only [S, mem_filter, mem_Icc, notMem_empty, iff_false, not_and]
      intro hn hmod
      have : c ≤ n := hmod ▸ Nat.mod_le n M
      omega
    rw [hempty, card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity),
      div_le_one hM_r]
    exact_mod_cast (by omega : Y ≤ M)
  · have hcard : S.card = (Y - c) / M + 1 := by
      rw [eq_comm, ← card_range ((Y - c) / M + 1)]
      refine card_nbij (fun k => k * M + c) (fun k hk => ?_) (fun k₁ _ k₂ _ h => ?_)
        (fun n hn => ?_)
      · dsimp only
        have hk' : k < (Y - c) / M + 1 := mem_range.mp hk
        have hle : k * M ≤ Y - c :=
          (Nat.mul_le_mul_right M (Nat.le_of_lt_succ hk')).trans (Nat.div_mul_le_self _ M)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]⟩
      · exact Nat.eq_of_mul_eq_mul_right hM (by dsimp only at h; omega)
      · obtain ⟨hnI, hnm⟩ := mem_filter.mp (show n ∈ S from hn)
        obtain ⟨_, hnY⟩ := mem_Icc.mp hnI
        refine ⟨n / M, mem_coe.mpr (mem_range.mpr ?_),
          by have := Nat.div_add_mod n M; rw [hnm] at this; dsimp only; linarith⟩
        have h1 : M * (n / M) ≤ Y - c := by have := Nat.div_add_mod n M; omega
        exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hM).mpr (by linarith))
    rw [hcard, abs_le]
    have hdm := Nat.div_add_mod (Y - c) M
    have hrm : (Y - c) % M < M := Nat.mod_lt (Y - c) hM
    set q := (Y - c) / M
    set r := (Y - c) % M
    have hYeq : (Y : ℝ) = (M : ℝ) * q + (r : ℝ) + (c : ℝ) := by
      have : Y = M * q + r + c := by omega
      exact_mod_cast this
    have hr_lt : (r : ℝ) < M := by exact_mod_cast hrm
    have hc_lt : (c : ℝ) < M := by exact_mod_cast hc
    have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    push_cast
    constructor
    · have h1 : (Y : ℝ) / M ≤ (q : ℝ) + 2 := by rw [div_le_iff₀ hM_r]; nlinarith
      linarith
    · have h1 : (q : ℝ) ≤ (Y : ℝ) / M := by rw [le_div_iff₀ hM_r]; nlinarith
      linarith

lemma card_mod_zero_approx (Y M : ℕ) (hM : 0 < M) :
    |(((Icc 1 Y).filter (fun n => n % M = 0)).card : ℝ) - (Y : ℝ) / M| ≤ 1 := by
  have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcard : ((Icc 1 Y).filter (fun n => n % M = 0)).card = Y / M := by
    rw [eq_comm, ← card_range (Y / M)]
    refine card_nbij (fun k => (k + 1) * M) (fun k hk => ?_) (fun k₁ _ k₂ _ h => ?_)
      (fun n hn => ?_)
    · have hk' : k < Y / M := mem_range.mp hk
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, ?_⟩, Nat.mul_mod_left _ _⟩
      exact (Nat.mul_le_mul_right M (by omega : k + 1 ≤ Y / M)).trans (Nat.div_mul_le_self Y M)
    · have := Nat.eq_of_mul_eq_mul_right hM h; omega
    · obtain ⟨hnI, hnm⟩ := mem_filter.mp (show n ∈ (Icc 1 Y).filter (fun n => n % M = 0) from hn)
      obtain ⟨hn1, hnY⟩ := mem_Icc.mp hnI
      have hdvd := Nat.dvd_of_mod_eq_zero hnm
      have hpos : 1 ≤ n / M := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hM
      refine ⟨n / M - 1, mem_coe.mpr (mem_range.mpr ?_), by
        dsimp only; rw [Nat.sub_add_cancel hpos, mul_comm, Nat.mul_div_cancel' hdvd]⟩
      have : n / M ≤ Y / M := Nat.div_le_div_right hnY
      omega
  rw [hcard, abs_le]
  have hdm := Nat.div_add_mod Y M
  have hrm : Y % M < M := Nat.mod_lt Y hM
  set q := Y / M
  have hY : (Y : ℝ) = (M : ℝ) * q + (Y % M : ℕ) := by exact_mod_cast hdm.symm
  have hr_lt : ((Y % M : ℕ) : ℝ) < M := by exact_mod_cast hrm
  have hr0 : (0 : ℝ) ≤ (Y % M : ℕ) := Nat.cast_nonneg _
  constructor
  · have h1 : (Y : ℝ) / M ≤ (q : ℝ) + 1 := by rw [div_le_iff₀ hM_r]; nlinarith
    linarith
  · have h1 : (q : ℝ) ≤ (Y : ℝ) / M := by rw [le_div_iff₀ hM_r]; nlinarith
    linarith

lemma card_ap_dvd_approx (Y Q R L : ℕ) (hQ : 0 < Q) (hL : 0 < L) (hcop : L.Coprime Q) :
    |(((Icc 1 Y).filter (fun n => n % Q = R % Q ∧ L ∣ n)).card : ℝ) -
      (Y : ℝ) / ((Q : ℝ) * L)| ≤ 1 := by
  obtain ⟨c, hc_mod⟩ := Nat.chineseRemainder hcop 0 R
  let c0 := c % (L * Q)
  have hc0_lt : c0 < Q * L := by rw [mul_comm]; exact Nat.mod_lt c (Nat.mul_pos hL hQ)
  have heq : (Icc 1 Y).filter (fun n => n % Q = R % Q ∧ L ∣ n) =
      (Icc 1 Y).filter (fun n => n % (Q * L) = c0) := by
    ext n; simp only [mem_filter, and_congr_right_iff]
    intro _
    have hcL : c0 % L = 0 := by
      rw [Nat.mod_mod_of_dvd c (dvd_mul_right L Q), hc_mod.1, Nat.zero_mod]
    have hcQ : c0 % Q = R % Q := by
      rw [Nat.mod_mod_of_dvd c (dvd_mul_left Q L), hc_mod.2]
    constructor
    · rintro ⟨hnQ, hnL⟩
      have hme : n ≡ c0 [MOD L * Q] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨by change n % L = c0 % L; rw [Nat.mod_eq_zero_of_dvd hnL, hcL],
           by change n % Q = c0 % Q; rw [hnQ, hcQ]⟩
      rw [mul_comm]; exact Eq.trans hme (Nat.mod_eq_of_lt (by rwa [mul_comm]))
    · intro hmod
      have hme : n ≡ c0 [MOD L * Q] := by
        change n % (L * Q) = c0 % (L * Q)
        rw [mul_comm L Q, hmod, Nat.mod_eq_of_lt hc0_lt]
      obtain ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hme
      exact ⟨(show n % Q = c0 % Q from h2).trans hcQ,
        Nat.dvd_of_mod_eq_zero ((show n % L = c0 % L from h1).trans hcL)⟩
  rw [heq, ← Nat.cast_mul]
  by_cases hc0z : c0 = 0
  · rw [hc0z]; exact card_mod_zero_approx Y (Q * L) (Nat.mul_pos hQ hL)
  · exact card_mod_approx Y (Q * L) c0 (Nat.mul_pos hQ hL) hc0z hc0_lt

lemma selberg_brun_titchmarsh (Y Q R : ℕ) (hQ : 0 < Q) (hYQ : 8 * Q ≤ Y) :
    (((Icc 1 Y).filter (fun p : ℕ => p.Prime ∧ p % Q = R % Q)).card : ℝ) ≤
      3 * (Y : ℝ) / ((Q.totient : ℝ) * Real.log ((Y : ℝ) / Q)) +
        2 * ((Y : ℝ) / Q) ^ (2 / 3 : ℝ) := by
  classical
  have hQ_r : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hYQ_r : (8 : ℝ) ≤ (Y : ℝ) / Q := (le_div_iff₀ hQ_r).mpr (by exact_mod_cast hYQ)
  have hlog_pos : 0 < Real.log ((Y : ℝ) / Q) := Real.log_pos (by linarith)
  let x : ℝ := ((Y : ℝ) / Q) ^ (1 / 3 : ℝ)
  have hx_pos : 0 < x := by positivity
  have hx_ge1 : (1 : ℝ) ≤ x := Real.one_le_rpow (by linarith) (by norm_num)
  let z : ℕ := Nat.floor x
  have hz_le : (z : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt : x < (z : ℝ) + 1 := Nat.lt_floor_add_one x
  have hz1 : 1 ≤ z := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ x by simpa using hx_ge1)
  let Dz : Finset ℕ := (Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime Q)
  have h1Dz : 1 ∈ Dz := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hz1⟩, squarefree_one, Nat.coprime_one_left Q⟩
  let J : ℝ := ∑ m ∈ Dz, (m.totient : ℝ)⁻¹
  have hJ_pos : 0 < J := lt_of_lt_of_le (by simp : (0 : ℝ) < (Nat.totient 1 : ℝ)⁻¹)
    (single_le_sum (f := fun m : ℕ => (m.totient : ℝ)⁻¹) (fun m _ => by positivity) h1Dz)
  let y : ℕ → ℝ := fun m => if m ∈ Dz then muSign m / ((m.totient : ℝ) * J) else 0
  let lam : ℕ → ℝ := fun d =>
    if d ∈ Dz then (d : ℝ) * ∑ k ∈ Dz.filter (fun k => d * k ≤ z ∧ d.Coprime k),
      muSign k * y (d * k)
    else 0
  have hmul_Dz : ∀ {a b : ℕ}, a ∈ Dz → b ∈ Dz → a.Coprime b → a * b ≤ z → a * b ∈ Dz := by
    intro a b ha hb hcop hle
    simp only [Dz, mem_filter, mem_Icc] at ha hb
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha.1.1 hb.1.1, hle⟩,
      (Nat.squarefree_mul hcop).mpr ⟨ha.2.1, hb.2.1⟩, ha.2.2.mul_left hb.2.2⟩
  have hdiv_Dz : ∀ {a b : ℕ}, b ∈ Dz → a ∣ b → a ∈ Dz := by
    intro a b hb hab
    simp only [Dz, mem_filter, mem_Icc] at hb
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos hab hb.1.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1, (Nat.le_of_dvd hb.1.1 hab).trans hb.1.2⟩,
      hb.2.1.squarefree_of_dvd hab, hb.2.2.coprime_dvd_left hab⟩
  -- (1) `lam 1 = 1`.
  have hlam1 : lam 1 = 1 := by
    simp only [lam, h1Dz, ↓reduceIte, Nat.cast_one, one_mul]
    have hf : Dz.filter (fun k => k ≤ z ∧ Nat.Coprime 1 k) = Dz :=
      filter_true_of_mem fun k hk =>
        ⟨(mem_Icc.mp (mem_filter.mp hk).1).2, Nat.coprime_one_left k⟩
    rw [hf]
    have hsum : ∑ k ∈ Dz, muSign k * y k = (∑ k ∈ Dz, (k.totient : ℝ)⁻¹) / J := by
      rw [sum_div]
      refine sum_congr rfl fun k hk => ?_
      simp only [y, hk, ↓reduceIte]
      rw [← mul_div_assoc, muSign_sq, one_div, mul_inv, div_eq_mul_inv]
    rw [hsum]; exact div_self hJ_pos.ne'
  -- (2) `|lam d| ≤ 1` for every `d ∈ Dz`.
  have hlam_abs : ∀ d ∈ Dz, |lam d| ≤ 1 := by
    intro d hd
    have hd_sq : Squarefree d := (mem_filter.mp hd).2.1
    have hd_pos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hdt : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
    let Kd := Dz.filter (fun k => d * k ≤ z ∧ d.Coprime k)
    have hform : lam d = muSign d * ((d : ℝ) / ((d.totient : ℝ) * J)) *
        ∑ k ∈ Kd, (k.totient : ℝ)⁻¹ := by
      simp only [lam, hd, ↓reduceIte]
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hkDz, hdkz, hcop⟩ := mem_filter.mp hk
      have hdkDz := hmul_Dz hd hkDz hcop hdkz
      have hk0 : k ≠ 0 := (mem_filter.mp hkDz).2.1.ne_zero
      simp only [y, hdkDz, ↓reduceIte, muSign_mul hd_sq.ne_zero hk0 hcop,
        Nat.totient_mul hcop, Nat.cast_mul, div_eq_mul_inv, mul_inv]
      calc (d : ℝ) * (muSign k * (muSign d * muSign k *
              ((d.totient : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ * J⁻¹)))
          = (muSign k * muSign k) *
              (muSign d * ((d : ℝ) * ((d.totient : ℝ)⁻¹ * J⁻¹)) * (k.totient : ℝ)⁻¹) := by ring
        _ = _ := by rw [muSign_sq, one_mul]
    rw [hform, abs_mul, abs_mul, show |muSign d| = 1 by simp [muSign], one_mul,
      abs_of_pos (by positivity), abs_of_nonneg (sum_nonneg fun _ _ => by positivity),
      div_mul_eq_mul_div, div_le_one (mul_pos hdt hJ_pos)]
    suffices hleJ : ((d : ℝ) / d.totient) * ∑ k ∈ Kd, (k.totient : ℝ)⁻¹ ≤ J by
      have := mul_le_mul_of_nonneg_left hleJ hdt.le
      have hcancel : (d.totient : ℝ) * ((d : ℝ) / d.totient * ∑ k ∈ Kd, (k.totient : ℝ)⁻¹) =
          (d : ℝ) * ∑ k ∈ Kd, (k.totient : ℝ)⁻¹ := by field_simp [hdt.ne']
      linarith
    · rw [← sum_divisors_inv_totient hd_sq, sum_mul_sum, ← sum_product']
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(d.divisors ×ˢ Kd) := by
        rintro ⟨a₁, k₁⟩ h₁ ⟨a₂, k₂⟩ h₂ heq
        obtain ⟨ha1m, hk1m⟩ := mem_product.mp (show (a₁, k₁) ∈ d.divisors ×ˢ Kd from h₁)
        obtain ⟨ha2m, hk2m⟩ := mem_product.mp (show (a₂, k₂) ∈ d.divisors ×ˢ Kd from h₂)
        have ha1d : a₁ ∣ d := (Nat.mem_divisors.mp ha1m).1
        have ha2d : a₂ ∣ d := (Nat.mem_divisors.mp ha2m).1
        have hk1c : d.Coprime k₁ := (mem_filter.mp hk1m).2.2
        have hk2c : d.Coprime k₂ := (mem_filter.mp hk2m).2.2
        dsimp only at heq
        have ha1 : a₁ = Nat.gcd (a₁ * k₁) d := by
          obtain ⟨c, rfl⟩ := ha1d
          rw [Nat.gcd_mul_left,
            (hk1c.coprime_dvd_left (dvd_mul_left c a₁)).symm.gcd_eq_one, mul_one]
        have ha2 : a₂ = Nat.gcd (a₂ * k₂) d := by
          obtain ⟨c, rfl⟩ := ha2d
          rw [Nat.gcd_mul_left,
            (hk2c.coprime_dvd_left (dvd_mul_left c a₂)).symm.gcd_eq_one, mul_one]
        have hae : a₁ = a₂ := by rw [ha1, heq, ← ha2]
        subst hae
        have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos ha1d hd_pos
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha_pos heq)
      have heq_sum : ∑ p ∈ d.divisors ×ˢ Kd, (p.1.totient : ℝ)⁻¹ * (p.2.totient : ℝ)⁻¹ =
          ∑ p ∈ d.divisors ×ˢ Kd, ((p.1 * p.2).totient : ℝ)⁻¹ :=
        sum_congr rfl fun p hp => by
          simp only [mem_product, Nat.mem_divisors, Kd, mem_filter] at hp
          rw [Nat.totient_mul (hp.2.2.2.coprime_dvd_left hp.1.1), Nat.cast_mul, mul_inv]
      rw [heq_sum, ← sum_image (f := fun w : ℕ => (w.totient : ℝ)⁻¹) hinj]
      refine sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) (fun _ _ _ => by positivity)
      obtain ⟨⟨a, k⟩, hak, rfl⟩ := mem_image.mp hw
      simp only [mem_product, Nat.mem_divisors, Kd, mem_filter] at hak
      exact hmul_Dz (hdiv_Dz hd hak.1.1) hak.2.1 (hak.2.2.2.coprime_dvd_left hak.1.1)
        ((Nat.mul_le_mul_right k (Nat.le_of_dvd hd_pos hak.1.1)).trans hak.2.2.1)
  -- (3) Mobius inversion: for `m ∈ Dz`, `∑ d ∈ Dz with m ∣ d, lam d / d = y m`.
  have hmob : ∀ m ∈ Dz, ∑ d ∈ Dz.filter (fun d => m ∣ d), lam d / (d : ℝ) = y m := by
    intro m hm
    have hm_pos : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
    have hm_sq : Squarefree m := (mem_filter.mp hm).2.1
    let Rm := Dz.filter (fun r => m * r ≤ z ∧ m.Coprime r)
    have hlhs : ∑ d ∈ Dz.filter (fun d => m ∣ d), lam d / (d : ℝ) =
        ∑ r ∈ Rm, y (m * r) * ∑ a ∈ r.divisors, muSign a := by
      have hterm : ∀ d ∈ Dz.filter (fun d => m ∣ d), lam d / (d : ℝ) =
          ∑ k ∈ Dz.filter (fun k => d * k ≤ z ∧ d.Coprime k), muSign k * y (d * k) := by
        intro d hd
        have hdDz := (mem_filter.mp hd).1
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_filter.mp hdDz).2.1.ne_zero
        simp only [lam, hdDz, ↓reduceIte, mul_div_cancel_left₀ _ hd0]
      rw [sum_congr rfl hterm, sum_sigma']
      have hrhs : ∑ r ∈ Rm, y (m * r) * ∑ a ∈ r.divisors, muSign a =
          ∑ p ∈ Rm.sigma (fun r => r.divisors), muSign p.2 * y (m * p.1) := by
        calc ∑ r ∈ Rm, y (m * r) * ∑ a ∈ r.divisors, muSign a
            = ∑ r ∈ Rm, ∑ a ∈ r.divisors, muSign a * y (m * r) :=
              sum_congr rfl fun r _ => by rw [mul_sum]; exact sum_congr rfl fun a _ => mul_comm _ _
          _ = ∑ p ∈ Rm.sigma (fun r => r.divisors), muSign p.2 * y (m * p.1) :=
              sum_sigma' Rm (fun r => r.divisors) (fun r a => muSign a * y (m * r))
      rw [hrhs]
      symm
      refine sum_bij (fun p _ => ⟨m * (p.1 / p.2), p.2⟩) (fun p hp => ?_) (fun p₁ h₁ p₂ h₂ h => ?_)
        (fun q hq => ?_) (fun p hp => ?_)
      · simp only [mem_sigma, Rm, mem_filter, Nat.mem_divisors] at hp ⊢
        set r := p.1; set k := p.2; set a := r / k
        have hr_eq : a * k = r := Nat.div_mul_cancel hp.2.1
        have haDz : a ∈ Dz := hdiv_Dz hp.1.1 ⟨k, hr_eq.symm⟩
        have hkDz : k ∈ Dz := hdiv_Dz hp.1.1 hp.2.1
        have hcop_ak : a.Coprime k :=
          Nat.coprime_of_dvd' fun q hqp hqa hqk =>
            (hqp.not_isUnit ((mem_filter.mp hp.1.1).2.1 q
              (by obtain ⟨u, hu⟩ := hqa; obtain ⟨v, hv⟩ := hqk
                  exact ⟨u * v, by rw [← hr_eq, hu, hv]; ring⟩))).elim
        have hma_le : m * a ≤ z :=
          (Nat.mul_le_mul_left m (Nat.div_le_self r k)).trans hp.1.2.1
        have hmaDz : m * a ∈ Dz :=
          hmul_Dz hm haDz (hp.1.2.2.coprime_dvd_right ⟨k, hr_eq.symm⟩) hma_le
        exact ⟨⟨hmaDz, dvd_mul_right m a⟩, hkDz, by rw [mul_assoc, hr_eq]; exact hp.1.2.1,
          (hp.1.2.2.coprime_dvd_right hp.2.1).mul_left hcop_ak⟩
      · simp only [mem_sigma, Rm, mem_filter, Nat.mem_divisors] at h₁ h₂
        have h12 := Sigma.mk.inj_iff.mp h
        have hma : m * (p₁.1 / p₁.2) = m * (p₂.1 / p₂.2) := h12.1
        have hk : p₁.2 = p₂.2 := eq_of_heq h12.2
        have ha := Nat.eq_of_mul_eq_mul_left hm_pos hma
        have hr : p₁.1 = p₂.1 := by
          rw [← Nat.div_mul_cancel h₁.2.1, ← Nat.div_mul_cancel h₂.2.1, ha, hk]
        exact Sigma.ext hr (heq_of_eq hk)
      · simp only [mem_sigma, Rm, mem_filter, Nat.mem_divisors] at hq ⊢
        set d := q.1; set k := q.2; set a := d / m
        have hd_eq : m * a = d := Nat.mul_div_cancel' hq.1.2
        have haDz : a ∈ Dz := hdiv_Dz hq.1.1 ⟨m, by rw [mul_comm, hd_eq]⟩
        have hcop_ma : m.Coprime a :=
          Nat.coprime_of_dvd' fun p hpp hpm hpa =>
            (hpp.not_isUnit ((mem_filter.mp hq.1.1).2.1 p
              (by obtain ⟨u, hu⟩ := hpm; obtain ⟨v, hv⟩ := hpa
                  exact ⟨u * v, by rw [← hd_eq, hu, hv]; ring⟩))).elim
        have hcop_ak : a.Coprime k := hq.2.2.2.coprime_dvd_left ⟨m, by rw [mul_comm, hd_eq]⟩
        have hcop_mk : m.Coprime k := hq.2.2.2.coprime_dvd_left hq.1.2
        have hak_le : a * k ≤ z :=
          (Nat.le_mul_of_pos_left _ hm_pos).trans (by rw [← mul_assoc, hd_eq]; exact hq.2.2.1)
        have hakDz : a * k ∈ Dz := hmul_Dz haDz hq.2.1 hcop_ak hak_le
        have hk_pos : 0 < k := (mem_Icc.mp (mem_filter.mp hq.2.1).1).1
        refine ⟨⟨a * k, k⟩, ⟨⟨hakDz, by rw [← mul_assoc, hd_eq]; exact hq.2.2.1,
          hcop_ma.mul_right hcop_mk⟩, dvd_mul_left k a, (mem_filter.mp hakDz).2.1.ne_zero⟩, ?_⟩
        exact Sigma.ext (by dsimp only; rw [Nat.mul_div_cancel _ hk_pos, hd_eq]) HEq.rfl
      · simp only [mem_sigma, Nat.mem_divisors] at hp
        rw [mul_assoc, Nat.div_mul_cancel hp.2.1]
    rw [hlhs]
    have h1Rm : 1 ∈ Rm := mem_filter.mpr ⟨h1Dz, by simpa using (mem_Icc.mp (mem_filter.mp hm).1).2,
      Nat.coprime_one_right m⟩
    rw [sum_eq_single 1]
    · rw [sum_divisors_muSign squarefree_one, if_pos rfl, mul_one, mul_one]
    · intro r hr hne
      rw [sum_divisors_muSign (mem_filter.mp (mem_filter.mp hr).1).2.1, if_neg hne, mul_zero]
    · exact fun h => absurd h1Rm h
  -- (4) Diagonalize the quadratic form.
  have hdiag : ∑ d₁ ∈ Dz, ∑ d₂ ∈ Dz, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) = J⁻¹ := by
    have hlcm : ∀ d₁ ∈ Dz, ∀ d₂ ∈ Dz, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        (lam d₁ / d₁) * (lam d₂ / d₂) * ∑ m ∈ Dz.filter (fun m => m ∣ d₁ ∧ m ∣ d₂),
          (m.totient : ℝ) := by
      intro d₁ hd₁ d₂ hd₂
      have hd10 : 0 < d₁ := (mem_Icc.mp (mem_filter.mp hd₁).1).1
      have hd20 : 0 < d₂ := (mem_Icc.mp (mem_filter.mp hd₂).1).1
      have hg_eq : (Nat.gcd d₁ d₂).divisors = Dz.filter (fun m => m ∣ d₁ ∧ m ∣ d₂) := by
        ext m; rw [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨hdiv_Dz hd₁ h1, h1, h2⟩,
          fun ⟨_, h1, h2⟩ => ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left hd10.ne'⟩⟩
      have htot : (Nat.gcd d₁ d₂ : ℝ) =
          ∑ m ∈ Dz.filter (fun m => m ∣ d₁ ∧ m ∣ d₂), (m.totient : ℝ) := by
        rw [← hg_eq]; exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
      have hgl : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * d₂ := by
        exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
      have hl_pos : (0 : ℝ) < Nat.lcm d₁ d₂ := Nat.cast_pos.mpr (Nat.lcm_pos hd10 hd20)
      rw [← htot]
      have hd1r : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd10.ne'
      have hd2r : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd20.ne'
      field_simp [hl_pos.ne', hd1r, hd2r]
      linear_combination -(lam d₁ * lam d₂ * hgl)
    have hswap : ∑ d₁ ∈ Dz, ∑ d₂ ∈ Dz, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ m ∈ Dz, (m.totient : ℝ) * (∑ d ∈ Dz.filter (fun d => m ∣ d), lam d / d) ^ 2 := by
      calc _ = ∑ d₁ ∈ Dz, ∑ d₂ ∈ Dz, ∑ m ∈ Dz,
            if m ∣ d₁ ∧ m ∣ d₂ then (lam d₁ / d₁) * (lam d₂ / d₂) * (m.totient : ℝ) else 0 :=
            sum_congr rfl fun d₁ hd₁ => sum_congr rfl fun d₂ hd₂ => by
              rw [hlcm d₁ hd₁ d₂ hd₂, mul_sum, sum_filter]
        _ = ∑ d₁ ∈ Dz, ∑ m ∈ Dz, ∑ d₂ ∈ Dz,
            if m ∣ d₁ ∧ m ∣ d₂ then (lam d₁ / d₁) * (lam d₂ / d₂) * (m.totient : ℝ) else 0 :=
            sum_congr rfl fun _ _ => sum_comm
        _ = ∑ m ∈ Dz, ∑ d₁ ∈ Dz, ∑ d₂ ∈ Dz,
            if m ∣ d₁ ∧ m ∣ d₂ then (lam d₁ / d₁) * (lam d₂ / d₂) * (m.totient : ℝ) else 0 :=
            sum_comm
        _ = _ := sum_congr rfl fun m _ => by
            rw [pow_two, sum_mul_sum, mul_sum]
            simp only [sum_filter, mul_sum]
            refine sum_congr rfl fun d₁ _ => ?_
            by_cases h1 : m ∣ d₁
            · simp only [h1, true_and, ↓reduceIte]
              refine sum_congr rfl fun d₂ _ => ?_
              by_cases h2 : m ∣ d₂ <;> simp [h2]; ring
            · simp [h1]
    rw [hswap]
    have hsimp : ∑ m ∈ Dz, (m.totient : ℝ) * (∑ d ∈ Dz.filter (fun d => m ∣ d), lam d / d) ^ 2 =
        J / J ^ 2 := by
      rw [sum_div]
      refine sum_congr rfl fun m hm => ?_
      have hmt : (m.totient : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp hm).1).1)).ne'
      rw [hmob m hm]; simp only [y, hm, ↓reduceIte]
      rw [div_pow, ← mul_one (muSign m ^ 2), show muSign m ^ 2 = 1 by rw [pow_two]; exact muSign_sq m]
      field_simp [hmt, hJ_pos.ne']
    rw [hsimp, pow_two, div_mul_cancel_left₀ hJ_pos.ne']
  -- (5) Upper bound on primes in `(z, Y]` with `p % Q = R % Q`.
  let AP := (Icc 1 Y).filter (fun n => n % Q = R % Q)
  let Pbig := AP.filter (fun p : ℕ => p.Prime ∧ z < p)
  have hPbig_le : (Pbig.card : ℝ) ≤ ∑ n ∈ AP, (∑ d ∈ Dz.filter (· ∣ n), lam d) ^ 2 := by
    calc (Pbig.card : ℝ) = ∑ p ∈ Pbig, (1 : ℝ) := by simp
      _ = ∑ p ∈ Pbig, (∑ d ∈ Dz.filter (· ∣ p), lam d) ^ 2 := sum_congr rfl fun p hp => by
          obtain ⟨_, hpp, hzp⟩ := mem_filter.mp hp
          have honly : Dz.filter (· ∣ p) = {1} := by
            ext d; simp only [mem_filter, mem_singleton]
            refine ⟨fun ⟨hd, hdp⟩ => ?_, fun h => h ▸ ⟨h1Dz, one_dvd p⟩⟩
            rcases hpp.eq_one_or_self_of_dvd d hdp with rfl | rfl
            · rfl
            · have := (mem_Icc.mp (mem_filter.mp hd).1).2; omega
          rw [honly, sum_singleton, hlam1, one_pow]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ AP) fun _ _ _ => sq_nonneg _
  have hexpand : ∑ n ∈ AP, (∑ d ∈ Dz.filter (· ∣ n), lam d) ^ 2 =
      ∑ d₁ ∈ Dz, ∑ d₂ ∈ Dz, lam d₁ * lam d₂ *
        ((AP.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    calc _ = ∑ n ∈ AP, ∑ d₁ ∈ Dz, ∑ d₂ ∈ Dz,
          if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0 := sum_congr rfl fun n _ => by
          rw [pow_two, sum_mul_sum]; simp only [sum_filter]
          refine sum_congr rfl fun d₁ _ => by
            split_ifs with h1
            · exact sum_congr rfl fun d₂ _ => by by_cases h2 : d₂ ∣ n <;> simp [h1, h2]
            · symm; exact sum_eq_zero fun d₂ _ => if_neg fun h => h1 h.1
      _ = ∑ d₁ ∈ Dz, ∑ d₂ ∈ Dz, ∑ n ∈ AP,
          if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
          rw [sum_comm]; refine sum_congr rfl fun d₁ _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun d₂ _ => sum_congr rfl fun n _ => by
            simp only [Nat.lcm_dvd_iff]
      _ = _ := sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hquad_le : ∑ n ∈ AP, (∑ d ∈ Dz.filter (· ∣ n), lam d) ^ 2 ≤
      (Y : ℝ) / (Q * J) + (z : ℝ) ^ 2 := by
    rw [hexpand]
    have hmain : (Y : ℝ) / (Q * J) =
        ∑ d₁ ∈ Dz, ∑ d₂ ∈ Dz, lam d₁ * lam d₂ * ((Y : ℝ) / (Q * Nat.lcm d₁ d₂)) := by
      rw [show (Y : ℝ) / ((Q : ℝ) * J) = ((Y : ℝ) / Q) * J⁻¹ by ring, ← hdiag, mul_sum]
      refine sum_congr rfl fun d₁ _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun d₂ _ => by ring
    have hdiff : (∑ d₁ ∈ Dz, ∑ d₂ ∈ Dz, lam d₁ * lam d₂ *
          ((AP.filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card : ℝ)) - (Y : ℝ) / (Q * J) ≤
        ∑ d₁ ∈ Dz, ∑ d₂ ∈ Dz, (1 : ℝ) := by
      rw [hmain, ← sum_sub_distrib]
      refine sum_le_sum fun d₁ hd₁ => ?_
      rw [← sum_sub_distrib]
      refine sum_le_sum fun d₂ hd₂ => ?_
      rw [← mul_sub]
      have hL_pos : 0 < Nat.lcm d₁ d₂ :=
        Nat.lcm_pos (mem_Icc.mp (mem_filter.mp hd₁).1).1 (mem_Icc.mp (mem_filter.mp hd₂).1).1
      have hL_cop : (Nat.lcm d₁ d₂).Coprime Q :=
        ((mem_filter.mp hd₁).2.2.mul_left (mem_filter.mp hd₂).2.2).coprime_dvd_left
          (Nat.lcm_dvd_mul d₁ d₂)
      have hfilt : AP.filter (fun n => Nat.lcm d₁ d₂ ∣ n) =
          (Icc 1 Y).filter (fun n => n % Q = R % Q ∧ Nat.lcm d₁ d₂ ∣ n) := by
        simp only [AP, filter_filter]
      have happ := card_ap_dvd_approx Y Q R (Nat.lcm d₁ d₂) hQ hL_pos hL_cop
      rw [← hfilt] at happ
      calc lam d₁ * lam d₂ * _
          ≤ |lam d₁ * lam d₂ * _| := le_abs_self _
        _ = |lam d₁| * |lam d₂| * |_| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul (hlam_abs d₁ hd₁) (hlam_abs d₂ hd₂)
            (abs_nonneg _) zero_le_one) happ (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hDz_le : (Dz.card : ℝ) ≤ z := by
      have : Dz.card ≤ (Icc 1 z).card := card_le_card (filter_subset _ _)
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact_mod_cast this
    have herr : ∑ _d₁ ∈ Dz, ∑ _d₂ ∈ Dz, (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      rw [pow_two]; exact mul_le_mul hDz_le hDz_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  -- (6) Bound `(Y / (Q * J))` via `harmonic_le_selberg_J` and `log_succ_le_harmonic`.
  have hmain_le : (Y : ℝ) / (Q * J) ≤
      3 * (Y : ℝ) / ((Q.totient : ℝ) * Real.log ((Y : ℝ) / Q)) := by
    have hQt : (0 : ℝ) < Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ)
    have hlogx : (1 / 3 : ℝ) * Real.log ((Y : ℝ) / Q) = Real.log x := by
      dsimp only [x]; rw [Real.log_rpow (by positivity)]
    have hlog_le : (1 / 3 : ℝ) * Real.log ((Y : ℝ) / Q) ≤ ((Q : ℝ) / Q.totient) * J :=
      calc (1 / 3 : ℝ) * Real.log ((Y : ℝ) / Q) = Real.log x := hlogx
        _ ≤ Real.log ((z : ℝ) + 1) := Real.log_le_log hx_pos hx_lt.le
        _ ≤ ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ := log_succ_le_harmonic z
        _ ≤ ((Q : ℝ) / Q.totient) * J := harmonic_le_selberg_J hQ
    rw [div_le_div_iff₀ (mul_pos hQ_r hJ_pos) (mul_pos hQt hlog_pos)]
    have hlog_le' : (Q.totient : ℝ) * Real.log ((Y : ℝ) / Q) ≤ 3 * ((Q : ℝ) * J) := by
      have := mul_le_mul_of_nonneg_left hlog_le (show (0 : ℝ) ≤ 3 * Q.totient by positivity)
      have hsimp : 3 * (Q.totient : ℝ) * ((Q : ℝ) / Q.totient * J) = 3 * ((Q : ℝ) * J) := by
        field_simp [hQt.ne']
      linarith
    have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
    nlinarith
  -- (7) Add the `≤ z` small primes and conclude.
  have hsplit : ((Icc 1 Y).filter (fun p : ℕ => p.Prime ∧ p % Q = R % Q)).card ≤
      Pbig.card + z := by
    let Psmall := (Icc 1 z).filter (fun p : ℕ => p.Prime)
    have hsub : (Icc 1 Y).filter (fun p : ℕ => p.Prime ∧ p % Q = R % Q) ⊆ Pbig ∪ Psmall := by
      intro p hp
      simp only [mem_filter, mem_Icc] at hp
      by_cases hzp : z < p
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_Icc.mpr hp.1, hp.2.2⟩, hp.2.1, hzp⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.1.1, by omega⟩, hp.2.1⟩)
    have hPs : Psmall.card ≤ z :=
      (card_le_card (filter_subset _ _)).trans (by simp)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hPs _))
  have hx2 : x ^ 2 = ((Y : ℝ) / Q) ^ (2 / 3 : ℝ) := by
    dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hz2_le : (z : ℝ) ^ 2 ≤ ((Y : ℝ) / Q) ^ (2 / 3 : ℝ) := by
    rw [← hx2]; exact pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le 2
  have hz_le2 : (z : ℝ) ≤ ((Y : ℝ) / Q) ^ (2 / 3 : ℝ) := by
    rw [← hx2]; exact hz_le.trans (by nlinarith [hx_ge1])
  have hcard_r : (((Icc 1 Y).filter (fun p : ℕ => p.Prime ∧ p % Q = R % Q)).card : ℝ) ≤
      (Pbig.card : ℝ) + z := by exact_mod_cast hsplit
  linarith

/-! ### Part 4: Multiplicative divisor/totient bounds and convergent bad-pair tail -/

noncomputable def cDiv : ℝ := (16 : ℝ) ^ (65536 : ℕ)

noncomputable def cTot : ℝ := (2 : ℝ) ^ (256 : ℕ)

lemma card_divisors_le_rpow {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℝ) ≤ cDiv * (n : ℝ) ^ (1 / 8 : ℝ) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hcard : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    exact_mod_cast Nat.card_divisors hn0
  have hrpow : (n : ℝ) ^ (1 / 8 : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ (1 / 8 : ℝ) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Nat.cast_pow]
    exact (Real.finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) (1 / 8 : ℝ)).symm
  have hfac : ∀ p ∈ n.primeFactors,
      ((n.factorization p : ℝ) + 1) ≤
        (if p < 65536 then (16 : ℝ) else 1) * ((p : ℝ) ^ n.factorization p) ^ (1 / 8 : ℝ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    set e := n.factorization p
    have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hpp hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hpe : ((p : ℝ) ^ e) ^ (1 / 8 : ℝ) = ((p : ℝ) ^ (1 / 8 : ℝ)) ^ e := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
        Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    rw [hpe]
    split_ifs with hlt
    · have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hpp.two_le
      have h2_8 : (1 : ℝ) + 1 / 16 ≤ (2 : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 8),
          ← Real.rpow_mul (by norm_num)]; norm_num
      have hbase : (1 : ℝ) + (e : ℝ) * (1 / 16) ≤ ((p : ℝ) ^ (1 / 8 : ℝ)) ^ e :=
        (one_add_mul_le_pow (by norm_num) e).trans
          (pow_le_pow_left₀ (by norm_num)
            (h2_8.trans (Real.rpow_le_rpow (by norm_num) hp2 (by norm_num))) e)
      linarith
    · have hpbig : ((65536 : ℝ)) ≤ p := by exact_mod_cast (show 65536 ≤ p by omega)
      have h4 : (4 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
        have h65 : (4 : ℝ) = (65536 : ℝ) ^ (1 / 8 : ℝ) := by
          rw [eq_comm, ← Real.rpow_left_inj (by positivity) (by norm_num) (by norm_num : (8 : ℝ) ≠ 0),
            ← Real.rpow_mul (by norm_num)]; norm_num
        rw [h65]; exact Real.rpow_le_rpow (by norm_num) hpbig (by norm_num)
      have h4e : (e : ℝ) + 1 ≤ (4 : ℝ) ^ e := by
        have : e + 1 ≤ 4 ^ e := by
          induction e with
          | zero => norm_num
          | succ k ih => calc k + 1 + 1 ≤ 4 ^ k + 4 ^ k := by have := Nat.one_le_pow k 4 (by omega); omega
              _ ≤ 4 ^ (k + 1) := by rw [pow_succ]; omega
        exact_mod_cast this
      rw [one_mul]
      exact h4e.trans (pow_le_pow_left₀ (by norm_num) h4 e)
  rw [hcard, hrpow]
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ n.primeFactors,
          (if p < 65536 then (16 : ℝ) else 1) * ((p : ℝ) ^ n.factorization p) ^ (1 / 8 : ℝ) :=
        prod_le_prod (fun _ _ => by positivity) hfac
    _ = (∏ p ∈ n.primeFactors, if p < 65536 then (16 : ℝ) else 1) *
          ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ (1 / 8 : ℝ) := prod_mul_distrib
    _ ≤ cDiv * _ := mul_le_mul_of_nonneg_right (by
        rw [← prod_filter, prod_const]
        have hle : (n.primeFactors.filter (· < 65536)).card ≤ 65536 :=
          (card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans (by simp)
        exact pow_le_pow_right₀ (by norm_num) hle)
        (prod_nonneg fun _ _ => by positivity)

lemma inv_totient_le_rpow {L : ℕ} (hL : 0 < L) :
    (L.totient : ℝ)⁻¹ ≤ cTot * (L : ℝ) ^ (-(7 / 8 : ℝ)) := by
  have hLt : (0 : ℝ) < L.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hL)
  have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  rw [Real.rpow_neg hLr.le, ← div_eq_mul_inv, ← one_div (L.totient : ℝ),
    div_le_div_iff₀ hLt (by positivity), one_mul]
  -- Show `L ^ (7/8) ≤ cTot * L.totient`, i.e., `L / L.totient ≤ cTot * L ^ (1/8)`.
  have hsplit : (L : ℝ) ^ (7 / 8 : ℝ) * (L : ℝ) ^ (1 / 8 : ℝ) = L := by
    rw [← Real.rpow_add hLr]; norm_num
  have hrat : (L : ℝ) / L.totient ≤ cTot * (L : ℝ) ^ (1 / 8 : ℝ) := by
    rw [totient_div_eq_prod hL]
    have hrpow : (L : ℝ) ^ (1 / 8 : ℝ) =
        ∏ p ∈ L.primeFactors, ((p : ℝ) ^ L.factorization p) ^ (1 / 8 : ℝ) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hL.ne']
      simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Nat.cast_pow]
      exact (Real.finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) (1 / 8 : ℝ)).symm
    rw [hrpow]
    have hfac : ∀ p ∈ L.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ ≤
        (if p < 256 then (2 : ℝ) else 1) * ((p : ℝ) ^ L.factorization p) ^ (1 / 8 : ℝ) := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hpp.two_le
      have he1 : 1 ≤ L.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hpp hL.ne' (Nat.dvd_of_mem_primeFactors hp)
      have hpe : (p : ℝ) ^ (1 / 8 : ℝ) ≤ ((p : ℝ) ^ L.factorization p) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (le_self_pow₀ (by linarith) (by omega)) (by norm_num)
      have hinv_le2 : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by
          simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      split_ifs with hlt
      · have h1le : (1 : ℝ) ≤ ((p : ℝ) ^ L.factorization p) ^ (1 / 8 : ℝ) :=
          (Real.one_le_rpow (by linarith) (by norm_num)).trans hpe
        nlinarith
      · rw [one_mul]
        have hp256 : (256 : ℝ) ≤ p := by exact_mod_cast (show 256 ≤ p by omega)
        have h2le : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
          have : (2 : ℝ) = (256 : ℝ) ^ (1 / 8 : ℝ) := by
            rw [eq_comm, ← Real.rpow_left_inj (by positivity) (by norm_num) (by norm_num : (8 : ℝ) ≠ 0),
              ← Real.rpow_mul (by norm_num)]; norm_num
          rw [this]; exact Real.rpow_le_rpow (by norm_num) hp256 (by norm_num)
        exact hinv_le2.trans (h2le.trans hpe)
    calc ∏ p ∈ L.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹
        ≤ ∏ p ∈ L.primeFactors,
            (if p < 256 then (2 : ℝ) else 1) * ((p : ℝ) ^ L.factorization p) ^ (1 / 8 : ℝ) :=
          prod_le_prod (fun p hp => by
            have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).two_le
            have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            positivity) hfac
      _ = (∏ p ∈ L.primeFactors, if p < 256 then (2 : ℝ) else 1) * _ := prod_mul_distrib
      _ ≤ cTot * _ := mul_le_mul_of_nonneg_right (by
          rw [← prod_filter, prod_const]
          have hle : (L.primeFactors.filter (· < 256)).card ≤ 256 :=
            (card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans (by simp)
          exact pow_le_pow_right₀ (by norm_num) hle)
          (prod_nonneg fun _ _ => by positivity)
  have h1 := (div_le_iff₀ hLt).mp hrat
  have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (L : ℝ) ^ (7 / 8 : ℝ) by positivity)
  have h3 : cTot * (L : ℝ) ^ (1 / 8 : ℝ) * (L.totient : ℝ) * (L : ℝ) ^ (7 / 8 : ℝ) =
      cTot * (L.totient : ℝ) * (L : ℝ) := by
    calc _ = cTot * (L.totient : ℝ) * ((L : ℝ) ^ (7 / 8 : ℝ) * (L : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ = _ := by rw [hsplit]
  rw [h3] at h2
  have h4 : (L : ℝ) * (L : ℝ) ^ (7 / 8 : ℝ) ≤ (L : ℝ) * (cTot * (L.totient : ℝ)) := by linarith
  exact le_of_mul_le_mul_left h4 hLr

lemma sum_rpow_tail {M : ℕ} (hM : 1 ≤ M) :
    ∀ N, M < N → ∑ d ∈ Ioc M N, (d : ℝ) ^ (-(19 / 16 : ℝ)) ≤ 8 * (M : ℝ) ^ (-(3 / 16 : ℝ)) := by
  -- Telescope: `d ^ (-19/16) ≤ (16/3) * ((d - 1) ^ (-3/16) - d ^ (-3/16))` via MVT / convexity!
  have hstep : ∀ d : ℕ, 2 ≤ d →
      (d : ℝ) ^ (-(19 / 16 : ℝ)) ≤
        8 * (((d - 1 : ℕ) : ℝ) ^ (-(3 / 16 : ℝ)) - (d : ℝ) ^ (-(3 / 16 : ℝ))) := by
    intro d hd
    have hd1 : (0 : ℝ) < (d - 1 : ℕ) := by exact_mod_cast (show 0 < d - 1 by omega)
    have hdr : (0 : ℝ) < d := by positivity
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    -- Factor out `d ^ (-3/16)`: equivalent to `d⁻¹ ≤ 8 * ((1 - d⁻¹) ^ (-3/16) - 1)`.
    -- By convexity of `u ↦ (1 + u) ^ (3/16)` or `(1 - x) ^ (3/16) ≤ 1 - (3/16) * x` (for `0 < x < 1`):
    have hx0 : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hdr
    have hx1 : (d : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < d by omega))
    have hpos1 : 0 < (1 - (d : ℝ)⁻¹) ^ (3 / 16 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have hinv : 1 + (1 / 8 : ℝ) * (d : ℝ)⁻¹ ≤ ((1 - (d : ℝ)⁻¹) ^ (3 / 16 : ℝ))⁻¹ := by
      set u := (1 - (d : ℝ)⁻¹) ^ (3 / 16 : ℝ) * (1 + (1 / 8 : ℝ) * (d : ℝ)⁻¹)
      suffices hu : u ≤ 1 by
        have hm := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hpos1.le)
        rwa [mul_one, inv_mul_cancel_left₀ hpos1.ne'] at hm
      have hu16 : u ^ 16 ≤ 1 := by
        have h1 : ((1 - (d : ℝ)⁻¹) ^ (3 / 16 : ℝ)) ^ 16 = (1 - (d : ℝ)⁻¹) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
            show (3 / 16 : ℝ) * (16 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        have he1 : (1 - (d : ℝ)⁻¹) ^ 3 ≤ (Real.exp (-(d : ℝ)⁻¹)) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(d : ℝ)⁻¹)]) 3
        have he2 : (1 + (1 / 8 : ℝ) * (d : ℝ)⁻¹) ^ 16 ≤
            (Real.exp ((1 / 8 : ℝ) * (d : ℝ)⁻¹)) ^ 16 :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * (d : ℝ)⁻¹)]) 16
        dsimp only [u]
        rw [mul_pow, h1]
        calc (1 - (d : ℝ)⁻¹) ^ 3 * (1 + (1 / 8 : ℝ) * (d : ℝ)⁻¹) ^ 16
            ≤ (Real.exp (-(d : ℝ)⁻¹)) ^ 3 * (Real.exp ((1 / 8 : ℝ) * (d : ℝ)⁻¹)) ^ 16 :=
              mul_le_mul he1 he2 (by positivity) (by positivity)
          _ = Real.exp (-(d : ℝ)⁻¹) := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
              congr 1; push_cast; ring
          _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      by_contra hgt
      have : (1 : ℝ) < u ^ 16 := one_lt_pow₀ (by linarith) (by omega)
      linarith
    have hratio : ((d - 1 : ℕ) : ℝ) ^ (-(3 / 16 : ℝ)) =
        (d : ℝ) ^ (-(3 / 16 : ℝ)) * ((1 - (d : ℝ)⁻¹) ^ (3 / 16 : ℝ))⁻¹ := by
      rw [hcast, show (d : ℝ) - 1 = (d : ℝ) * (1 - (d : ℝ)⁻¹) by field_simp [hdr.ne'],
        Real.mul_rpow hdr.le (by linarith),
        show (1 - (d : ℝ)⁻¹) ^ (-(3 / 16 : ℝ)) = ((1 - (d : ℝ)⁻¹) ^ (3 / 16 : ℝ))⁻¹ from
          Real.rpow_neg (by linarith) (3 / 16 : ℝ)]
    have hpow19 : (d : ℝ) ^ (-(19 / 16 : ℝ)) = (d : ℝ) ^ (-(3 / 16 : ℝ)) * (d : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one (d : ℝ), ← Real.rpow_add hdr]; norm_num
    rw [hratio, hpow19]
    have hd3 : 0 < (d : ℝ) ^ (-(3 / 16 : ℝ)) := Real.rpow_pos_of_pos hdr _
    have : (d : ℝ)⁻¹ ≤ 8 * (((1 - (d : ℝ)⁻¹) ^ (3 / 16 : ℝ))⁻¹ - 1) := by linarith
    nlinarith
  intro N hMN
  have htel : ∀ k, ∑ d ∈ Ioc M (M + k),
      (((d - 1 : ℕ) : ℝ) ^ (-(3 / 16 : ℝ)) - (d : ℝ) ^ (-(3 / 16 : ℝ))) =
      (M : ℝ) ^ (-(3 / 16 : ℝ)) - ((M + k : ℕ) : ℝ) ^ (-(3 / 16 : ℝ)) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show Ioc M (M + (k + 1)) = insert (M + k + 1) (Ioc M (M + k)) by
        ext x; simp only [mem_insert, mem_Ioc]; omega,
        sum_insert (by simp), ih, show M + k + 1 - 1 = M + k by omega,
        show M + (k + 1) = M + k + 1 by omega]
      ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN.le
  calc ∑ d ∈ Ioc M (M + k), (d : ℝ) ^ (-(19 / 16 : ℝ))
      ≤ ∑ d ∈ Ioc M (M + k),
          8 * (((d - 1 : ℕ) : ℝ) ^ (-(3 / 16 : ℝ)) - (d : ℝ) ^ (-(3 / 16 : ℝ))) :=
        sum_le_sum fun d hd => hstep d (by rw [mem_Ioc] at hd; omega)
    _ = 8 * ((M : ℝ) ^ (-(3 / 16 : ℝ)) - ((M + k : ℕ) : ℝ) ^ (-(3 / 16 : ℝ))) := by
        rw [← mul_sum, htel k]
    _ ≤ 8 * (M : ℝ) ^ (-(3 / 16 : ℝ)) := by
        have : (0 : ℝ) ≤ ((M + k : ℕ) : ℝ) ^ (-(3 / 16 : ℝ)) := by positivity
        linarith

lemma pair_totient_sum_le {D : ℕ} (hD : 3000 ≤ D) (t s N : ℕ) (hs : s = 2 ∨ s = 3 ∨ s = 4) :
    ∑ d₁ ∈ (Icc 2 N).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
      ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2),
        ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ ≤
      (256 * cDiv * cTot) * ((D : ℝ) ^ (-(3 / 16 : ℝ))) ^ (2 ^ t) := by
  let M : ℕ := D ^ (2 ^ t) / 10
  have hDpow : 3000 ≤ D ^ (2 ^ t) :=
    le_self_pow₀ (by omega) (Nat.ne_of_gt (pow_pos (by omega : 0 < 2) t)) |> hD.trans
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hM_lb : (D : ℝ) ^ (2 ^ t) / 20 ≤ (M : ℝ) := by
    have : D ^ (2 ^ t) ≤ 20 * M := by dsimp only [M]; omega
    have hr : ((D ^ (2 ^ t) : ℕ) : ℝ) ≤ 20 * (M : ℝ) := by exact_mod_cast this
    rw [Nat.cast_pow] at hr; linarith
  have hinner : ∀ d₁ : ℕ, 2 ≤ d₁ →
      ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2),
        ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ ≤
      (16 * cDiv * cTot) * (d₁ : ℝ) ^ (-(19 / 16 : ℝ)) := by
    intro d₁ hd₁
    set m := alphaC s * d₁ + betaC s
    have hm_pos : 0 < m := by rcases hs with rfl | rfl | rfl <;> simp [m, alphaC, betaC]
    have hm_le : (m : ℝ) ≤ 10 * (d₁ : ℝ) := by
      have : m ≤ 10 * d₁ := by rcases hs with rfl | rfl | rfl <;> simp [m, alphaC, betaC] <;> omega
      exact_mod_cast this
    have hd1r : (0 : ℝ) < d₁ := by positivity
    have hterm : ∀ d₂ ∈ m.divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2),
        ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ ≤
          4 * cTot * (d₁ : ℝ) ^ (-(21 / 16 : ℝ)) := by
      intro d₂ hd₂
      obtain ⟨hd2m, hsq⟩ := mem_filter.mp hd₂
      have hd2_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd2m) hm_pos
      have hL_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos (by omega) hd2_pos
      -- Bound `gcd(d₁, d₂) ≤ betaC s ≤ 4` from `d₂ ∣ alphaC s * d₁ + betaC s`!
      have hg_le : Nat.gcd d₁ d₂ ≤ 4 := by
        have h1 : Nat.gcd d₁ d₂ ∣ alphaC s * d₁ :=
          dvd_mul_of_dvd_right (Nat.gcd_dvd_left d₁ d₂) (alphaC s)
        have h2 : Nat.gcd d₁ d₂ ∣ alphaC s * d₁ + betaC s :=
          dvd_trans (Nat.gcd_dvd_right d₁ d₂) (Nat.dvd_of_mem_divisors hd2m)
        have h3 : Nat.gcd d₁ d₂ ∣ betaC s := (Nat.dvd_add_right h1).mp h2
        rcases hs with rfl | rfl | rfl <;> simp [betaC] at h3 ⊢ <;>
          exact (Nat.le_of_dvd (by omega) h3).trans (by omega)
      have hL_lb : (d₁ : ℝ) ^ (3 / 2 : ℝ) / 4 ≤ (Nat.lcm d₁ d₂ : ℝ) := by
        have h1 : d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂ := by
          rw [← Nat.gcd_mul_lcm d₁ d₂]; exact Nat.mul_le_mul_right _ hg_le
        have h1r : (d₁ : ℝ) * d₂ ≤ 4 * (Nat.lcm d₁ d₂ : ℝ) := by exact_mod_cast h1
        have hsqr : (d₁ : ℝ) ^ (1 / 2 : ℝ) ≤ (d₂ : ℝ) := by
          have : (d₁ : ℝ) ≤ (d₂ : ℝ) ^ 2 := by exact_mod_cast hsq
          calc (d₁ : ℝ) ^ (1 / 2 : ℝ) ≤ ((d₂ : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow hd1r.le this (by norm_num)
            _ = d₂ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d₂)]; norm_num
        have h32 : (d₁ : ℝ) ^ (3 / 2 : ℝ) = (d₁ : ℝ) * (d₁ : ℝ) ^ (1 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd1r, Real.rpow_one]
        have : (d₁ : ℝ) ^ (3 / 2 : ℝ) ≤ (d₁ : ℝ) * d₂ := by
          rw [h32]; exact mul_le_mul_of_nonneg_left hsqr hd1r.le
        linarith
      have hrp : (Nat.lcm d₁ d₂ : ℝ) ^ (-(7 / 8 : ℝ)) ≤
          ((d₁ : ℝ) ^ (3 / 2 : ℝ) / 4) ^ (-(7 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hL_lb (by norm_num)
      have h4_78 : ((4 : ℝ)⁻¹) ^ (-(7 / 8 : ℝ)) ≤ 4 := by
        rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        calc (4 : ℝ) ^ (7 / 8 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := Real.rpow_one 4
      have hsimp : ((d₁ : ℝ) ^ (3 / 2 : ℝ) / 4) ^ (-(7 / 8 : ℝ)) ≤
          4 * (d₁ : ℝ) ^ (-(21 / 16 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
          ← Real.rpow_mul hd1r.le, show (3 / 2 : ℝ) * -(7 / 8 : ℝ) = -(21 / 16 : ℝ) by norm_num,
          mul_comm]
        exact mul_le_mul_of_nonneg_right h4_78 (by positivity)
      have hcT0 : 0 ≤ cTot := by unfold cTot; positivity
      calc ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹
          ≤ cTot * (Nat.lcm d₁ d₂ : ℝ) ^ (-(7 / 8 : ℝ)) := inv_totient_le_rpow hL_pos
        _ ≤ cTot * (4 * (d₁ : ℝ) ^ (-(21 / 16 : ℝ))) := mul_le_mul_of_nonneg_left (hrp.trans hsimp) hcT0
        _ = _ := by ring
    have hcard_le : ((m.divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2)).card : ℝ) ≤
        4 * cDiv * (d₁ : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 : ((m.divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2)).card : ℝ) ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast card_le_card (filter_subset _ _)
      have h10_8 : (10 : ℝ) ^ (1 / 8 : ℝ) ≤ 4 := by
        calc (10 : ℝ) ^ (1 / 8 : ℝ) ≤ (10 : ℝ) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ ≤ (16 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 4 := by
              rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
      have hcD0 : 0 ≤ cDiv := by unfold cDiv; positivity
      calc _ ≤ cDiv * (m : ℝ) ^ (1 / 8 : ℝ) := h1.trans (card_divisors_le_rpow hm_pos)
        _ ≤ cDiv * (10 * (d₁ : ℝ)) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm_le (by norm_num)) hcD0
        _ = cDiv * (10 : ℝ) ^ (1 / 8 : ℝ) * (d₁ : ℝ) ^ (1 / 8 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hd1r.le, mul_assoc]
        _ ≤ 4 * cDiv * (d₁ : ℝ) ^ (1 / 8 : ℝ) := by
            have := mul_le_mul_of_nonneg_left h10_8 hcD0
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc ∑ d₂ ∈ m.divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2), ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹
        ≤ ∑ _d₂ ∈ m.divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2),
            4 * cTot * (d₁ : ℝ) ^ (-(21 / 16 : ℝ)) := sum_le_sum hterm
      _ = ((m.divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2)).card : ℝ) *
            (4 * cTot * (d₁ : ℝ) ^ (-(21 / 16 : ℝ))) := by simp [nsmul_eq_mul]
      _ ≤ (4 * cDiv * (d₁ : ℝ) ^ (1 / 8 : ℝ)) * (4 * cTot * (d₁ : ℝ) ^ (-(21 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (by unfold cTot; positivity)
      _ = (16 * cDiv * cTot) * ((d₁ : ℝ) ^ (1 / 8 : ℝ) * (d₁ : ℝ) ^ (-(21 / 16 : ℝ))) := by ring
      _ = (16 * cDiv * cTot) * (d₁ : ℝ) ^ (-(19 / 16 : ℝ)) := by
          rw [← Real.rpow_add hd1r]; norm_num
  have hc0 : 0 ≤ 16 * cDiv * cTot := by unfold cDiv cTot; positivity
  by_cases hMN : M < N
  · have hsub : (Icc 2 N).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁) ⊆ Ioc M N := fun d₁ hd => by
      simp only [mem_filter, mem_Icc, mem_Ioc] at hd ⊢; dsimp only [M]; omega
    have hM_rpow : (M : ℝ) ^ (-(3 / 16 : ℝ)) ≤ 2 * ((D : ℝ) ^ (-(3 / 16 : ℝ))) ^ (2 ^ t) := by
      have h20 : ((20 : ℝ)⁻¹) ^ (-(3 / 16 : ℝ)) ≤ 2 := by
        rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        calc (20 : ℝ) ^ (3 / 16 : ℝ) ≤ (32 : ℝ) ^ (3 / 16 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = (2 : ℝ) ^ (15 / 16 : ℝ) := by
              rw [show (32 : ℝ) = 2 ^ 5 by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hDr : (0 : ℝ) < D := by positivity
      have heq : ((D : ℝ) ^ (2 ^ t)) ^ (-(3 / 16 : ℝ)) =
          ((D : ℝ) ^ (-(3 / 16 : ℝ))) ^ (2 ^ t) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hDr.le, mul_comm,
          Real.rpow_mul hDr.le, Real.rpow_natCast]
      calc (M : ℝ) ^ (-(3 / 16 : ℝ))
          ≤ ((D : ℝ) ^ (2 ^ t) / 20) ^ (-(3 / 16 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hM_lb (by norm_num)
        _ = ((20 : ℝ)⁻¹) ^ (-(3 / 16 : ℝ)) * ((D : ℝ) ^ (-(3 / 16 : ℝ))) ^ (2 ^ t) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num), heq, mul_comm]
        _ ≤ 2 * ((D : ℝ) ^ (-(3 / 16 : ℝ))) ^ (2 ^ t) :=
            mul_le_mul_of_nonneg_right h20 (by positivity)
    calc _ ≤ ∑ d₁ ∈ (Icc 2 N).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
            (16 * cDiv * cTot) * (d₁ : ℝ) ^ (-(19 / 16 : ℝ)) :=
          sum_le_sum fun d₁ hd => hinner d₁ (mem_Icc.mp (mem_filter.mp hd).1).1
      _ ≤ ∑ d₁ ∈ Ioc M N, (16 * cDiv * cTot) * (d₁ : ℝ) ^ (-(19 / 16 : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (16 * cDiv * cTot) * ∑ d₁ ∈ Ioc M N, (d₁ : ℝ) ^ (-(19 / 16 : ℝ)) := by rw [← mul_sum]
      _ ≤ (16 * cDiv * cTot) * (8 * (M : ℝ) ^ (-(3 / 16 : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_rpow_tail hM1 N hMN) hc0
      _ ≤ (16 * cDiv * cTot) * (8 * (2 * ((D : ℝ) ^ (-(3 / 16 : ℝ))) ^ (2 ^ t))) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = _ := by ring
  · have hempty : (Icc 2 N).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁) = ∅ := by
      ext d₁; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]; dsimp only [M] at hMN; omega
    rw [hempty, sum_empty]; unfold cDiv cTot; positivity

lemma exists_good_D :
    ∃ D : ℕ, 3000 ≤ D ∧
      ∀ (T N : ℕ),
        (96 : ℝ) * ∑ t ∈ range T, ∑ h ∈ Icc 27 (32 + 4 * t), ((h + 2 : ℕ) : ℝ) ^ 2 *
          ∑ s ∈ ({2, 3, 4} : Finset ℕ),
            ∑ d₁ ∈ (Icc 2 N).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
              ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2),
                ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ ≤ 1 / 8 := by
  let K0 : ℝ := 96 * 3 * (256 * cDiv * cTot) * (40000 : ℝ)
  have hK0 : 0 < K0 := by unfold K0 cDiv cTot; positivity
  have htend : Tendsto (fun D : ℕ => (D : ℝ) ^ (-(3 / 16 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 16)).comp tendsto_natCast_atTop_atTop
  let eps : ℝ := min (1 / 2) (1 / (2048 * K0))
  have heps : 0 < eps := lt_min (by norm_num) (by positivity)
  obtain ⟨D0, hD0⟩ := (Metric.tendsto_atTop.mp htend) eps heps
  let D := max 3000 D0
  have hD_ge : 3000 ≤ D := le_max_left _ _
  refine ⟨D, hD_ge, fun T N => ?_⟩
  set r : ℝ := (D : ℝ) ^ (-(3 / 16 : ℝ))
  have hr0 : 0 ≤ r := by positivity
  have hr_lt : r < eps := by
    have hd0 : dist ((D : ℝ) ^ (-(3 / 16 : ℝ))) 0 < eps := hD0 D (le_max_right _ _)
    rw [Real.dist_eq, sub_zero] at hd0
    exact (le_abs_self r).trans_lt hd0
  have hr_half : r ≤ 1 / 2 := hr_lt.le.trans (min_le_left _ _)
  have hr_K : r ≤ 1 / (2048 * K0) := hr_lt.le.trans (min_le_right _ _)
  have hh_sum : ∀ t : ℕ, ∑ h ∈ Icc 27 (32 + 4 * t), ((h + 2 : ℕ) : ℝ) ^ 2 ≤
      40000 * ((t : ℝ) + 1) ^ 3 := fun t => by
    have hcard : ((Icc 27 (32 + 4 * t)).card : ℝ) ≤ 6 + 4 * (t : ℝ) := by
      rw [Nat.card_Icc]; have : 32 + 4 * t + 1 - 27 = 6 + 4 * t := by omega
      rw [this]; push_cast; linarith
    calc ∑ h ∈ Icc 27 (32 + 4 * t), ((h + 2 : ℕ) : ℝ) ^ 2
        ≤ ∑ _h ∈ Icc 27 (32 + 4 * t), (34 + 4 * (t : ℝ)) ^ 2 := sum_le_sum fun h hh => by
          rw [mem_Icc] at hh
          have : ((h + 2 : ℕ) : ℝ) ≤ 34 + 4 * (t : ℝ) := by
            exact_mod_cast (show h + 2 ≤ 34 + 4 * t by omega)
          exact pow_le_pow_left₀ (by positivity) this 2
      _ = ((Icc 27 (32 + 4 * t)).card : ℝ) * (34 + 4 * (t : ℝ)) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ (6 + 4 * (t : ℝ)) * (34 + 4 * (t : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ ≤ 40000 * ((t : ℝ) + 1) ^ 3 := by
          have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
          nlinarith [sq_nonneg (t : ℝ), pow_nonneg ht0 3]
  have hpoly3 : ∀ t : ℕ, ((t : ℝ) + 1) ^ 3 ≤ 64 * (3 / 2 : ℝ) ^ t := by
    intro t; induction t with
    | zero => norm_num
    | succ t ih =>
      by_cases ht6 : t < 6
      · interval_cases t <;> norm_num
      · have htr : (6 : ℝ) ≤ t := by exact_mod_cast (show 6 ≤ t by omega)
        have hstep : ((t : ℝ) + 2) ^ 3 ≤ (3 / 2 : ℝ) * ((t : ℝ) + 1) ^ 3 := by
          nlinarith [sq_nonneg ((t : ℝ) - 6)]
        push_cast
        calc ((t : ℝ) + 1 + 1) ^ 3 = ((t : ℝ) + 2) ^ 3 := by ring
          _ ≤ (3 / 2 : ℝ) * ((t : ℝ) + 1) ^ 3 := hstep
          _ ≤ (3 / 2 : ℝ) * (64 * (3 / 2 : ℝ) ^ t) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 64 * (3 / 2 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
  have ht_pow : ∀ t : ℕ, ((t : ℝ) + 1) ^ 3 * r ^ (2 ^ t) ≤ 64 * r * (3 / 4 : ℝ) ^ t := by
    intro t
    have h2t : t + 1 ≤ 2 ^ t := Nat.lt_pow_self (n := t) one_lt_two
    have hr_pow : r ^ (2 ^ t) ≤ r * (1 / 2 : ℝ) ^ t :=
      calc r ^ (2 ^ t) ≤ r ^ (t + 1) := pow_le_pow_of_le_one hr0 (by linarith) h2t
        _ = r * r ^ t := pow_succ' r t
        _ ≤ r * (1 / 2 : ℝ) ^ t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr_half t) hr0
    calc ((t : ℝ) + 1) ^ 3 * r ^ (2 ^ t)
        ≤ (64 * (3 / 2 : ℝ) ^ t) * (r * (1 / 2 : ℝ) ^ t) :=
          mul_le_mul (hpoly3 t) hr_pow (by positivity) (by positivity)
      _ = 64 * r * ((3 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ t) := by ring
      _ = 64 * r * (3 / 4 : ℝ) ^ t := by rw [← mul_pow]; norm_num
  have hs_card : (({2, 3, 4} : Finset ℕ).card : ℝ) ≤ 3 := by
    exact_mod_cast (card_insert_le 2 {3, 4}).trans (Nat.add_le_add_right (card_insert_le 3 {4}) 1)
  have hs_sum : ∀ t : ℕ,
      ∑ s ∈ ({2, 3, 4} : Finset ℕ),
        ∑ d₁ ∈ (Icc 2 N).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
          ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2),
            ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ ≤
      3 * (256 * cDiv * cTot) * r ^ (2 ^ t) := fun t => by
    calc _ ≤ ∑ _s ∈ ({2, 3, 4} : Finset ℕ), (256 * cDiv * cTot) * r ^ (2 ^ t) :=
          sum_le_sum fun s hs => pair_totient_sum_le hD_ge t s N (by
            simp only [mem_insert, mem_singleton] at hs; exact hs)
      _ = (({2, 3, 4} : Finset ℕ).card : ℝ) * ((256 * cDiv * cTot) * r ^ (2 ^ t)) := by
          simp [nsmul_eq_mul]
      _ ≤ 3 * ((256 * cDiv * cTot) * r ^ (2 ^ t)) :=
          mul_le_mul_of_nonneg_right hs_card (by unfold cDiv cTot; positivity)
      _ = _ := by ring
  have hgeom : ∑ t ∈ range T, (3 / 4 : ℝ) ^ t ≤ 4 :=
    (geom_sum_le_inv (by norm_num) (by norm_num) T).trans_eq (by norm_num)
  have hc0 : 0 ≤ 3 * (256 * cDiv * cTot) := by unfold cDiv cTot; positivity
  calc (96 : ℝ) * ∑ t ∈ range T, ∑ h ∈ Icc 27 (32 + 4 * t), ((h + 2 : ℕ) : ℝ) ^ 2 *
          ∑ s ∈ ({2, 3, 4} : Finset ℕ),
            ∑ d₁ ∈ (Icc 2 N).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
              ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2),
                ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹
      ≤ (96 : ℝ) * ∑ t ∈ range T,
          (40000 * ((t : ℝ) + 1) ^ 3) * (3 * (256 * cDiv * cTot) * r ^ (2 ^ t)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => by
          rw [← sum_mul]
          exact mul_le_mul (hh_sum t) (hs_sum t)
            (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)
            (by positivity)) (by norm_num)
    _ = K0 * ∑ t ∈ range T, ((t : ℝ) + 1) ^ 3 * r ^ (2 ^ t) := by
        dsimp only [K0]; rw [mul_sum, mul_sum]
        exact sum_congr rfl fun t _ => by ring
    _ ≤ K0 * ∑ t ∈ range T, 64 * r * (3 / 4 : ℝ) ^ t :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ht_pow t) hK0.le
    _ = K0 * (64 * r) * ∑ t ∈ range T, (3 / 4 : ℝ) ^ t := by
        rw [← mul_sum]; ring
    _ ≤ K0 * (64 * r) * 4 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 256 * (K0 * r) := by ring
    _ ≤ 1 / 8 := by
        have h1 : K0 * r ≤ 1 / 2048 := by
          have := mul_le_mul_of_nonneg_left hr_K hK0.le
          have heq : K0 * (1 / (2048 * K0)) = 1 / 2048 := by field_simp [hK0.ne']
          linarith
        linarith

/-! ### Part 5: Dyadic bad-prime bound and Dirichlet simple-pole contradiction -/

lemma exists_ap_cover (Y q d₁ d₂ h s : ℕ) :
    let L := Nat.lcm d₁ d₂
    let L' := L / Nat.gcd 2 L
    let Q := Nat.lcm q L'
    ∃ R : ℕ,
      (Ioc Y (2 * Y)).filter
        (fun p : ℕ => p.Prime ∧ (p : ZMod q) = -1 ∧ h ≤ 2 * p ∧
          d₁ ∣ 2 * p - h ∧ d₂ ∣ 2 * p - h + s) ⊆
      (Icc 1 (2 * Y)).filter (fun p : ℕ => p.Prime ∧ p % Q = R % Q) := by
  classical
  intro L L' Q
  let S := (Ioc Y (2 * Y)).filter
    (fun p : ℕ => p.Prime ∧ (p : ZMod q) = -1 ∧ h ≤ 2 * p ∧
      d₁ ∣ 2 * p - h ∧ d₂ ∣ 2 * p - h + s)
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    refine ⟨p₀, fun p hp => ?_⟩
    simp only [S, mem_filter, mem_Ioc] at hp₀ hp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hp.1.2⟩, hp.2.1, ?_⟩
    -- Show `Q ∣ |p - p₀|`, i.e., `p ≡ p₀ [MOD Q]`.
    suffices hme : p ≡ p₀ [MOD Q] from hme
    have hdiff_dvd : ∀ {a b : ℕ}, a ≤ b →
        (a : ZMod q) = -1 → (b : ZMod q) = -1 →
        h ≤ 2 * a → h ≤ 2 * b →
        d₁ ∣ 2 * a - h → d₁ ∣ 2 * b - h →
        d₂ ∣ 2 * a - h + s → d₂ ∣ 2 * b - h + s → Q ∣ b - a := by
      intro a b hab haq hbq hha hhb ha1 hb1 ha2 hb2
      have hqd : q ∣ b - a := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hab, hbq, haq, sub_self]
      have hd1d : d₁ ∣ 2 * (b - a) := by
        have := Nat.dvd_sub hb1 ha1
        rwa [show 2 * b - h - (2 * a - h) = 2 * (b - a) by omega] at this
      have hd2d : d₂ ∣ 2 * (b - a) := by
        have := Nat.dvd_sub hb2 ha2
        rwa [show 2 * b - h + s - (2 * a - h + s) = 2 * (b - a) by omega] at this
      have hLd : L ∣ 2 * (b - a) := Nat.lcm_dvd hd1d hd2d
      have hL'd : L' ∣ b - a := by
        set g := Nat.gcd 2 L
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left L two_pos
        have hcop : (L / g).Coprime (2 / g) :=
          Nat.coprime_div_gcd_div_gcd hg_pos |> Nat.Coprime.symm
        have hdvd' : L / g ∣ (2 / g) * (b - a) := by
          refine (mul_dvd_mul_iff_left hg_pos.ne').mp ?_
          rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right 2 L),
            Nat.mul_div_cancel' (Nat.gcd_dvd_left 2 L)]
          exact hLd
        exact hcop.dvd_of_dvd_mul_left hdvd'
      exact Nat.lcm_dvd hqd hL'd
    rcases le_total p₀ p with hle | hle
    · exact ((Nat.modEq_iff_dvd' hle).mpr
        (hdiff_dvd hle hp₀.2.2.1 hp.2.2.1 hp₀.2.2.2.1 hp.2.2.2.1
          hp₀.2.2.2.2.1 hp.2.2.2.2.1 hp₀.2.2.2.2.2 hp.2.2.2.2.2)).symm
    · exact (Nat.modEq_iff_dvd' hle).mpr
        (hdiff_dvd hle hp.2.2.1 hp₀.2.2.1 hp.2.2.2.1 hp₀.2.2.2.1
          hp.2.2.2.2.1 hp₀.2.2.2.2.1 hp.2.2.2.2.2 hp₀.2.2.2.2.2)
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, fun p hp => absurd (show p ∈ S from hp) (by simp [hne])⟩

lemma totient_Q_lower {q d₁ d₂ M : ℕ} (hq : 0 < q) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hg1 : Nat.gcd q d₁ ≤ M) (hg2 : Nat.gcd q d₂ ≤ M) :
    let L := Nat.lcm d₁ d₂
    let L' := L / Nat.gcd 2 L
    let Q := Nat.lcm q L'
    (q.totient : ℝ) * (L.totient : ℝ) ≤ 2 * (M : ℝ) ^ 2 * (Q.totient : ℝ) := by
  intro L L' Q
  have hL_pos : 0 < L := Nat.lcm_pos hd₁ hd₂
  have hg2L : Nat.gcd 2 L = 1 ∨ Nat.gcd 2 L = 2 := by
    have hd := Nat.gcd_dvd_left 2 L
    have hle := Nat.le_of_dvd two_pos hd
    rcases (show Nat.gcd 2 L = 1 ∨ Nat.gcd 2 L = 2 by
      have := Nat.gcd_pos_of_pos_left L two_pos; omega) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hL_tot : L.totient ≤ 2 * L'.totient := by
    rcases hg2L with h1 | h2
    · dsimp only [L']; rw [h1, Nat.div_one]; omega
    · have hL_eq : L = 2 * L' := by dsimp only [L']; rw [h2, Nat.mul_div_cancel' (h2 ▸ Nat.gcd_dvd_right 2 L)]
      conv_lhs => rw [hL_eq]
      by_cases h2' : 2 ∣ L'
      · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2']
      · rw [Nat.totient_mul (Nat.prime_two.coprime_iff_not_dvd.mpr h2'),
          Nat.totient_prime Nat.prime_two]; omega
  have hL'_pos : 0 < L' := Nat.div_pos (Nat.le_of_dvd hL_pos (Nat.gcd_dvd_right 2 L))
    (Nat.gcd_pos_of_pos_left L two_pos)
  have hgcd_le : (Nat.gcd q L').totient ≤ M ^ 2 := by
    have hdvd1 : Nat.gcd q L' ∣ d₁ * d₂ :=
      dvd_trans (Nat.gcd_dvd_right q L')
        (dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right 2 L)) (Nat.lcm_dvd_mul d₁ d₂))
    have hdvd2 : Nat.gcd q L' ∣ Nat.gcd q (d₁ * d₂) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left q L') hdvd1
    have hdvd3 : Nat.gcd q (d₁ * d₂) ∣ Nat.gcd q d₁ * Nat.gcd q d₂ := by
      have hq1 := Nat.gcd_dvd_left q (d₁ * d₂)
      have h12 := Nat.gcd_dvd_right q (d₁ * d₂)
      have hprod : Nat.gcd q d₁ * Nat.gcd q d₂ =
          Nat.gcd (Nat.gcd (q * q) (q * d₂)) (Nat.gcd (d₁ * q) (d₁ * d₂)) := by
        rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_right]
      rw [hprod]
      exact Nat.dvd_gcd
        (Nat.dvd_gcd (dvd_mul_of_dvd_left hq1 q) (dvd_mul_of_dvd_left hq1 d₂))
        (Nat.dvd_gcd (dvd_mul_of_dvd_right hq1 d₁) h12)
    have hle : Nat.gcd q L' ≤ M ^ 2 :=
      (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left d₁ hq) (Nat.gcd_pos_of_pos_left d₂ hq))
        (dvd_trans hdvd2 hdvd3)).trans (by rw [pow_two]; exact Nat.mul_le_mul hg1 hg2)
    exact (Nat.totient_le _).trans hle
  have hid : (Nat.gcd q L').totient * Q.totient = q.totient * L'.totient := by
    have hg_pos : 0 < Nat.gcd q L' := Nat.gcd_pos_of_pos_left L' hq
    have hQ_pos : 0 < Q := Nat.lcm_pos hq hL'_pos
    have hunion : (Nat.gcd q L').primeFactors ∪ Q.primeFactors =
        q.primeFactors ∪ L'.primeFactors := by
      ext p; simp only [mem_union, Nat.mem_primeFactors, ne_eq, hg_pos.ne', hQ_pos.ne',
        hq.ne', hL'_pos.ne', not_false_eq_true, and_true]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with ⟨hp, hd⟩ | ⟨hp, hd⟩
        · exact Or.inl ⟨hp, dvd_trans hd (Nat.gcd_dvd_left q L')⟩
        · rcases hp.dvd_mul.mp (dvd_trans hd (Nat.lcm_dvd_mul q L')) with h1 | h2
          · exact Or.inl ⟨hp, h1⟩
          · exact Or.inr ⟨hp, h2⟩
      · rcases h with ⟨hp, hd⟩ | ⟨hp, hd⟩
        · exact Or.inr ⟨hp, dvd_trans hd (Nat.dvd_lcm_left q L')⟩
        · exact Or.inr ⟨hp, dvd_trans hd (Nat.dvd_lcm_right q L')⟩
    have hinter : (Nat.gcd q L').primeFactors ∩ Q.primeFactors =
        q.primeFactors ∩ L'.primeFactors := by
      ext p; simp only [mem_inter, Nat.mem_primeFactors, ne_eq, hg_pos.ne', hQ_pos.ne',
        hq.ne', hL'_pos.ne', not_false_eq_true, and_true, Nat.dvd_gcd_iff]
      refine ⟨fun ⟨⟨hp, h1, h2⟩, _⟩ => ⟨⟨hp, h1⟩, ⟨hp, h2⟩⟩,
        fun ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩ => ⟨⟨hp, h1, h2⟩, hp, dvd_trans h1 (Nat.dvd_lcm_left q L')⟩⟩
    have hprod_pf : (∏ p ∈ (Nat.gcd q L').primeFactors, (1 - (p : ℚ)⁻¹)) *
        (∏ p ∈ Q.primeFactors, (1 - (p : ℚ)⁻¹)) =
        (∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹)) *
        (∏ p ∈ L'.primeFactors, (1 - (p : ℚ)⁻¹)) := by
      rw [← prod_union_inter, hunion, hinter, prod_union_inter]
    have hrat : ((Nat.gcd q L').totient : ℚ) * (Q.totient : ℚ) =
        (q.totient : ℚ) * (L'.totient : ℚ) := by
      have hgl : ((Nat.gcd q L' : ℚ) * (Q : ℚ)) = (q : ℚ) * (L' : ℚ) := by
        exact_mod_cast Nat.gcd_mul_lcm q L'
      rw [Nat.totient_eq_mul_prod_factors (Nat.gcd q L'), Nat.totient_eq_mul_prod_factors Q,
        Nat.totient_eq_mul_prod_factors q, Nat.totient_eq_mul_prod_factors L']
      calc _ = ((Nat.gcd q L' : ℚ) * (Q : ℚ)) *
              ((∏ p ∈ (Nat.gcd q L').primeFactors, (1 - (p : ℚ)⁻¹)) *
                (∏ p ∈ Q.primeFactors, (1 - (p : ℚ)⁻¹))) := by ring
        _ = ((q : ℚ) * (L' : ℚ)) *
              ((∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹)) *
                (∏ p ∈ L'.primeFactors, (1 - (p : ℚ)⁻¹))) := by rw [hgl, hprod_pf]
        _ = _ := by ring
    exact_mod_cast hrat
  have hnat : q.totient * L.totient ≤ 2 * M ^ 2 * Q.totient :=
    calc q.totient * L.totient ≤ q.totient * (2 * L'.totient) := Nat.mul_le_mul_left _ hL_tot
      _ = 2 * (q.totient * L'.totient) := by ring
      _ = 2 * ((Nat.gcd q L').totient * Q.totient) := by rw [hid]
      _ ≤ 2 * (M ^ 2 * Q.totient) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hgcd_le)
      _ = 2 * M ^ 2 * Q.totient := by ring
  exact_mod_cast hnat

lemma card_medium_ap_le (Y d₁ d₂ h s : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hL4 : d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂) (hsq : d₁ ≤ d₂ ^ 2) :
    (((Ioc Y (2 * Y)).filter
        (fun p => h ≤ 2 * p ∧ d₁ ∣ 2 * p - h ∧ d₂ ∣ 2 * p - h + s)).card : ℝ) ≤
      8 * (Y : ℝ) * (d₁ : ℝ) ^ (-(3 / 2 : ℝ)) + 1 := by
  classical
  set L := Nat.lcm d₁ d₂
  set L' := L / Nat.gcd 2 L
  have hL_pos : 0 < L := Nat.lcm_pos hd₁ hd₂
  have hL'_pos : 0 < L' := Nat.div_pos (Nat.le_of_dvd hL_pos (Nat.gcd_dvd_right 2 L))
    (Nat.gcd_pos_of_pos_left L two_pos)
  let S := (Ioc Y (2 * Y)).filter (fun p => h ≤ 2 * p ∧ d₁ ∣ 2 * p - h ∧ d₂ ∣ 2 * p - h + s)
  have hcard_nat : S.card ≤ Y / L' + 1 := by
    by_cases hne : S.Nonempty
    · let p₀ := S.min' hne
      have hp₀ : p₀ ∈ S := min'_mem S hne
      rw [← card_range (Y / L' + 1)]
      have hinj : ∀ p ∈ S, L' ∣ p - p₀ ∧ (p - p₀) / L' < Y / L' + 1 := by
        intro p hp
        have hle : p₀ ≤ p := min'_le S p hp
        simp only [S, mem_filter, mem_Ioc] at hp₀ hp
        have hd1d : d₁ ∣ 2 * (p - p₀) := by
          have := Nat.dvd_sub hp.2.2.1 hp₀.2.2.1
          rwa [show 2 * p - h - (2 * p₀ - h) = 2 * (p - p₀) by omega] at this
        have hd2d : d₂ ∣ 2 * (p - p₀) := by
          have := Nat.dvd_sub hp.2.2.2 hp₀.2.2.2
          rwa [show 2 * p - h + s - (2 * p₀ - h + s) = 2 * (p - p₀) by omega] at this
        have hLd : L ∣ 2 * (p - p₀) := Nat.lcm_dvd hd1d hd2d
        set g := Nat.gcd 2 L
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left L two_pos
        have hL'd : L' ∣ p - p₀ :=
          (Nat.coprime_div_gcd_div_gcd hg_pos).symm.dvd_of_dvd_mul_left
            ((mul_dvd_mul_iff_left hg_pos.ne').mp (by
              rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right 2 L),
                Nat.mul_div_cancel' (Nat.gcd_dvd_left 2 L)]
              exact hLd))
        exact ⟨hL'd, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : p - p₀ ≤ Y))⟩
      have hmap : Set.InjOn (fun p => (p - p₀) / L') S := fun p₁ h₁ p₂ h₂ heq => by
        have hle1 := min'_le S p₁ h₁
        have hle2 := min'_le S p₂ h₂
        have e1 := Nat.mul_div_cancel' (hinj p₁ h₁).1
        have e2 := Nat.mul_div_cancel' (hinj p₂ h₂).1
        have em : L' * ((p₁ - p₀) / L') = L' * ((p₂ - p₀) / L') :=
          congrArg (L' * ·) heq
        omega
      rw [← card_image_of_injOn hmap]
      exact card_le_card fun k hk => by
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (hinj p hp).2
    · rw [not_nonempty_iff_eq_empty] at hne; simp [hne]
  have hd1r : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hL'_lb : (d₁ : ℝ) ^ (3 / 2 : ℝ) / 8 ≤ (L' : ℝ) := by
    have h8 : d₁ * d₂ ≤ 8 * L' := by
      have hg2 : Nat.gcd 2 L ≤ 2 := Nat.le_of_dvd two_pos (Nat.gcd_dvd_left 2 L)
      have hLL' : L = Nat.gcd 2 L * L' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right 2 L)).symm
      nlinarith
    have h8r : (d₁ : ℝ) * d₂ ≤ 8 * (L' : ℝ) := by exact_mod_cast h8
    have hsqr : (d₁ : ℝ) ^ (1 / 2 : ℝ) ≤ (d₂ : ℝ) := by
      have : (d₁ : ℝ) ≤ (d₂ : ℝ) ^ 2 := by exact_mod_cast hsq
      calc (d₁ : ℝ) ^ (1 / 2 : ℝ) ≤ ((d₂ : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hd1r.le this (by norm_num)
        _ = d₂ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d₂)]; norm_num
    have h32 : (d₁ : ℝ) ^ (3 / 2 : ℝ) ≤ (d₁ : ℝ) * d₂ := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd1r, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hsqr hd1r.le
    linarith
  have hdiv_le : ((Y / L' : ℕ) : ℝ) ≤ 8 * (Y : ℝ) * (d₁ : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h1 : ((Y / L' : ℕ) : ℝ) ≤ (Y : ℝ) / L' :=
      (le_div_iff₀ (Nat.cast_pos.mpr hL'_pos)).mpr
        (by exact_mod_cast Nat.div_mul_le_self Y L')
    have h2 : (Y : ℝ) / L' ≤ (Y : ℝ) / ((d₁ : ℝ) ^ (3 / 2 : ℝ) / 8) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg Y) (by positivity) hL'_lb
    refine h1.trans (h2.trans_eq ?_)
    rw [Real.rpow_neg hd1r.le]; ring
  have hcr : (S.card : ℝ) ≤ ((Y / L' : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
  linarith

lemma card_split_le (B : Finset ℕ) (P Q : ℕ → Prop) (h : ∀ x ∈ B, P x ∨ Q x) :
    ∃ (B₁ B₂ : Finset ℕ), (∀ x ∈ B₁, P x) ∧ (∀ x ∈ B₂, Q x) ∧
      (B.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by
  classical
  refine ⟨B.filter P, B.filter Q, fun x hx => (mem_filter.mp hx).2,
    fun x hx => (mem_filter.mp hx).2, ?_⟩
  have hsub : B ⊆ B.filter P ∪ B.filter Q := fun x hx =>
    (h x hx).elim (fun hp => mem_union_left _ (mem_filter.mpr ⟨hx, hp⟩))
      (fun hq => mem_union_right _ (mem_filter.mpr ⟨hx, hq⟩))
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

lemma card_cover5_le (B A : Finset ℕ) (A₂ : ℕ → Finset ℕ) (A₃ : Finset ℕ)
    (A₄ : ℕ → Finset ℕ) (A₅ : ℕ → ℕ → Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hcov : ∀ p ∈ B, ∃ t ∈ A, ∃ h ∈ A₂ t, ∃ s ∈ A₃, ∃ d₁ ∈ A₄ t, ∃ d₂ ∈ A₅ s d₁,
      p ∈ F t h s d₁ d₂) :
    (B.card : ℝ) ≤ ∑ t ∈ A, ∑ h ∈ A₂ t, ∑ s ∈ A₃, ∑ d₁ ∈ A₄ t, ∑ d₂ ∈ A₅ s d₁,
      ((F t h s d₁ d₂).card : ℝ) := by
  classical
  have hbu : ∀ (I : Finset ℕ) (G : ℕ → Finset ℕ),
      ((I.biUnion G).card : ℝ) ≤ ∑ i ∈ I, ((G i).card : ℝ) := fun I G => by
    exact_mod_cast card_biUnion_le (s := I) (t := G)
  have hsub : B ⊆ A.biUnion fun t => (A₂ t).biUnion fun h => A₃.biUnion fun s =>
      (A₄ t).biUnion fun d₁ => (A₅ s d₁).biUnion fun d₂ => F t h s d₁ d₂ := fun p hp => by
    obtain ⟨t, ht, h, hh, s, hs, d₁, hd₁, d₂, hd₂, hpf⟩ := hcov p hp
    exact mem_biUnion.mpr ⟨t, ht, mem_biUnion.mpr ⟨h, hh, mem_biUnion.mpr ⟨s, hs,
      mem_biUnion.mpr ⟨d₁, hd₁, mem_biUnion.mpr ⟨d₂, hd₂, hpf⟩⟩⟩⟩⟩
  have h0 : (B.card : ℝ) ≤ _ := Nat.cast_le.mpr (card_le_card hsub)
  refine h0.trans ((hbu _ _).trans (sum_le_sum fun t _ => (hbu _ _).trans
    (sum_le_sum fun h _ => (hbu _ _).trans (sum_le_sum fun s _ =>
      (hbu _ _).trans (sum_le_sum fun d₁ _ => hbu _ _)))))

lemma small_cell_bt_le {k q h s d₁ d₂ : ℕ} (hq_pos : 0 < q)
    (hk_q : 80 * (q : ℝ) ≤ ((2 : ℝ) ^ k) ^ (1 / 20 : ℝ))
    (hk_err : 2 * (q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)) ≤ ((2 : ℝ) ^ k) ^ (1 / 6 : ℝ))
    (hd1_2 : 2 ≤ d₁) (hd1_sm : (d₁ : ℝ) ≤ ((2 : ℝ) ^ k) ^ (1 / 5 : ℝ))
    (hd2_pos : 0 < d₂) (hd2_le : d₂ ≤ 10 * d₁)
    (hg1 : Nat.gcd q d₁ ≤ h + 2) (hg2 : Nat.gcd q d₂ ≤ h + 2) :
    (((Ioc (2 ^ k) (2 * 2 ^ k)).filter
        (fun p : ℕ => p.Prime ∧ (p : ZMod q) = -1 ∧ h ≤ 2 * p ∧
          d₁ ∣ 2 * p - h ∧ d₂ ∣ 2 * p - h + s)).card : ℝ) ≤
      (96 : ℝ) * ((h + 2 : ℕ) : ℝ) ^ 2 * ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ *
        ((2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)))) := by
  classical
  set Y : ℕ := 2 ^ k
  have hY2 : 2 ^ (k + 1) = 2 * Y := by dsimp only [Y]; rw [pow_succ, mul_comm]
  have hYr : (0 : ℝ) < Y := by positivity
  have hYr_eq : (Y : ℝ) = (2 : ℝ) ^ k := by simp [Y]
  have hqt_r : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  have hlog2Y : 0 < Real.log ((2 : ℝ) ^ (k + 1)) :=
    Real.log_pos (by exact_mod_cast (Nat.one_lt_pow (Nat.succ_ne_zero k) one_lt_two))
  set L := Nat.lcm d₁ d₂
  set L' := L / Nat.gcd 2 L
  set Q := Nat.lcm q L'
  have hL_pos : 0 < L := Nat.lcm_pos (by omega) hd2_pos
  have hL'_pos : 0 < L' := Nat.div_pos (Nat.le_of_dvd hL_pos (Nat.gcd_dvd_right 2 L))
    (Nat.gcd_pos_of_pos_left L two_pos)
  have hQ_pos : 0 < Q := Nat.lcm_pos hq_pos hL'_pos
  have hQ_r : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
  have hQt_r : (0 : ℝ) < Q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hQ_pos)
  rw [← hYr_eq] at hk_q hk_err hd1_sm
  have hQ_ub : 8 * (Q : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : Q ≤ 10 * q * d₁ ^ 2 :=
      calc Q ≤ q * L' := Nat.le_of_dvd (Nat.mul_pos hq_pos hL'_pos) (Nat.lcm_dvd_mul q L')
        _ ≤ q * L := Nat.mul_le_mul_left q (Nat.div_le_self L _)
        _ ≤ q * (d₁ * d₂) := Nat.mul_le_mul_left q
            (Nat.le_of_dvd (Nat.mul_pos (by omega) hd2_pos) (Nat.lcm_dvd_mul d₁ d₂))
        _ ≤ q * (d₁ * (10 * d₁)) := Nat.mul_le_mul_left q (Nat.mul_le_mul_left d₁ hd2_le)
        _ = 10 * q * d₁ ^ 2 := by ring
    have h1r : 8 * (Q : ℝ) ≤ (80 * (q : ℝ)) * (d₁ : ℝ) ^ 2 := by
      have : (Q : ℝ) ≤ 10 * (q : ℝ) * (d₁ : ℝ) ^ 2 := by exact_mod_cast h1
      linarith
    have hd1_2r : (d₁ : ℝ) ^ 2 ≤ (Y : ℝ) ^ (2 / 5 : ℝ) :=
      calc (d₁ : ℝ) ^ 2 ≤ ((Y : ℝ) ^ (1 / 5 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hd1_sm 2
        _ = (Y : ℝ) ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_natCast ((Y : ℝ) ^ (1 / 5 : ℝ)), ← Real.rpow_mul hYr.le]; norm_num
    calc 8 * (Q : ℝ) ≤ ((Y : ℝ) ^ (1 / 20 : ℝ)) * ((Y : ℝ) ^ (2 / 5 : ℝ)) :=
          h1r.trans (mul_le_mul hk_q hd1_2r (by positivity) (by positivity))
      _ = (Y : ℝ) ^ (9 / 20 : ℝ) := by rw [← Real.rpow_add hYr]; norm_num
      _ ≤ (Y : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_pow k 2 two_pos))
            (by norm_num)
  have h8Q : 8 * Q ≤ 2 * Y := by
    have hhalf : (Y : ℝ) ^ (1 / 2 : ℝ) ≤ (Y : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (Y : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_pow k 2 two_pos))
        (by norm_num)
    have : (8 * (Q : ℝ)) ≤ 2 * (Y : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨R, hRsub⟩ := exists_ap_cover Y q d₁ d₂ h s
  have hbt := selberg_brun_titchmarsh (2 * Y) Q R hQ_pos h8Q
  have hcard1 : (((Ioc Y (2 * Y)).filter
      (fun p : ℕ => p.Prime ∧ (p : ZMod q) = -1 ∧ h ≤ 2 * p ∧
        d₁ ∣ 2 * p - h ∧ d₂ ∣ 2 * p - h + s)).card : ℝ) ≤
      (((Icc 1 (2 * Y)).filter (fun p : ℕ => p.Prime ∧ p % Q = R % Q)).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card fun p hp => by
      have hp' := mem_filter.mp hp
      have hm := mem_filter.mp (hRsub (mem_filter.mpr hp'))
      exact mem_filter.mpr hm)
  have h2Yr : ((2 * Y : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by exact_mod_cast hY2.symm
  have hQ_sqrt : (Q : ℝ) ≤ ((2 : ℝ) ^ (k + 1)) ^ (1 / 2 : ℝ) :=
    (by linarith : (Q : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ)).trans
      (Real.rpow_le_rpow hYr.le (by rw [← h2Yr]; push_cast; linarith) (by norm_num))
  have hlog_half : (1 / 2 : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)) ≤
      Real.log (((2 * Y : ℕ) : ℝ) / Q) := by
    rw [h2Yr]
    have hdiv_lb : ((2 : ℝ) ^ (k + 1)) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) / Q := by
      rw [le_div_iff₀ hQ_r]
      have hsq' : ((2 : ℝ) ^ (k + 1)) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (k + 1)) ^ (1 / 2 : ℝ) =
          (2 : ℝ) ^ (k + 1) := by rw [← Real.rpow_add (by positivity)]; norm_num
      nlinarith [mul_le_mul_of_nonneg_left hQ_sqrt
        (show (0 : ℝ) ≤ ((2 : ℝ) ^ (k + 1)) ^ (1 / 2 : ℝ) by positivity)]
    calc (1 / 2 : ℝ) * Real.log ((2 : ℝ) ^ (k + 1))
        = Real.log (((2 : ℝ) ^ (k + 1)) ^ (1 / 2 : ℝ)) := (Real.log_rpow (by positivity) _).symm
      _ ≤ Real.log ((2 : ℝ) ^ (k + 1) / Q) := Real.log_le_log (by positivity) hdiv_lb
  have hterm1 : 3 * ((2 * Y : ℕ) : ℝ) / ((Q.totient : ℝ) * Real.log (((2 * Y : ℕ) : ℝ) / Q)) ≤
      12 * (2 : ℝ) ^ k / ((Q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1))) := by
    have hnum : 3 * ((2 * Y : ℕ) : ℝ) = 6 * (2 : ℝ) ^ k := by rw [h2Yr, pow_succ]; ring
    rw [hnum, show (12 : ℝ) * (2 : ℝ) ^ k / ((Q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1))) =
      6 * (2 : ℝ) ^ k / ((Q.totient : ℝ) * ((1 / 2 : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)))) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hlog_half hQt_r.le)
  have hterm2 : 2 * (((2 * Y : ℕ) : ℝ) / Q) ^ (2 / 3 : ℝ) ≤
      4 * (2 : ℝ) ^ k / ((Q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1))) := by
    have hQt_le : (Q.totient : ℝ) ≤ Q := by exact_mod_cast Nat.totient_le Q
    have hsub13 : (((2 * Y : ℕ) : ℝ) / Q) ^ (2 / 3 : ℝ) * (((2 * Y : ℕ) : ℝ) / Q) ^ (1 / 3 : ℝ) =
        ((2 * Y : ℕ) : ℝ) / Q := by rw [← Real.rpow_add (by positivity)]; norm_num
    have h13_lb : (Y : ℝ) ^ (1 / 6 : ℝ) ≤ (((2 * Y : ℕ) : ℝ) / Q) ^ (1 / 3 : ℝ) := by
      have hbase : (Y : ℝ) ^ (1 / 2 : ℝ) ≤ ((2 * Y : ℕ) : ℝ) / Q := by
        rw [le_div_iff₀ hQ_r]
        have : (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) = Y := by
          rw [← Real.rpow_add hYr]; norm_num
        have h2Y' : ((2 * Y : ℕ) : ℝ) = 2 * (Y : ℝ) := by push_cast; ring
        have hq1 : (Q : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hq1
          (show (0 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) by positivity)]
      calc (Y : ℝ) ^ (1 / 6 : ℝ) = ((Y : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul hYr.le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    have hlog_le13 : Real.log ((2 : ℝ) ^ (k + 1)) ≤ (((2 * Y : ℕ) : ℝ) / Q) ^ (1 / 3 : ℝ) := by
      have : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq_pos
      exact (by nlinarith : Real.log ((2 : ℝ) ^ (k + 1)) ≤ (Y : ℝ) ^ (1 / 6 : ℝ)).trans h13_lb
    rw [le_div_iff₀ (mul_pos hQt_r hlog2Y)]
    have hmul1 : (((2 * Y : ℕ) : ℝ) / Q) ^ (2 / 3 : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)) ≤
        ((2 * Y : ℕ) : ℝ) / Q := by
      conv_rhs => rw [← hsub13]
      exact mul_le_mul_of_nonneg_left hlog_le13
        (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hQ_r.le) _)
    have hmul2 : (((2 * Y : ℕ) : ℝ) / Q) * (Q.totient : ℝ) ≤ ((2 * Y : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hQ_r]
      exact mul_le_mul_of_nonneg_left hQt_le (Nat.cast_nonneg _)
    have h2Y_eq : 2 * ((2 * Y : ℕ) : ℝ) = 4 * (2 : ℝ) ^ k := by rw [h2Yr, pow_succ]; ring
    nlinarith [mul_le_mul_of_nonneg_right hmul1 hQt_r.le]
  have htot_low := totient_Q_lower hq_pos (by omega : 0 < d₁) hd2_pos hg1 hg2
  have hLt_r : (0 : ℝ) < L.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hL_pos)
  have hQinv : (Q.totient : ℝ)⁻¹ ≤
      2 * ((h + 2 : ℕ) : ℝ) ^ 2 * (L.totient : ℝ)⁻¹ / (q.totient : ℝ) := by
    rw [← one_div (Q.totient : ℝ), div_le_div_iff₀ hQt_r hqt_r, one_mul]
    have := mul_le_mul_of_nonneg_right htot_low (inv_nonneg.mpr hLt_r.le)
    rw [mul_inv_cancel_right₀ hLt_r.ne'] at this
    linarith
  have h16 : (((Ioc Y (2 * Y)).filter
      (fun p : ℕ => p.Prime ∧ (p : ZMod q) = -1 ∧ h ≤ 2 * p ∧
        d₁ ∣ 2 * p - h ∧ d₂ ∣ 2 * p - h + s)).card : ℝ) ≤
      16 * (2 : ℝ) ^ k / Real.log ((2 : ℝ) ^ (k + 1)) * (Q.totient : ℝ)⁻¹ := by
    have hcomb : 12 * (2 : ℝ) ^ k / ((Q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1))) +
        4 * (2 : ℝ) ^ k / ((Q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1))) =
        16 * (2 : ℝ) ^ k / Real.log ((2 : ℝ) ^ (k + 1)) * (Q.totient : ℝ)⁻¹ := by ring
    linarith
  have h32 : 16 * (2 : ℝ) ^ k / Real.log ((2 : ℝ) ^ (k + 1)) * (Q.totient : ℝ)⁻¹ ≤
      32 * ((h + 2 : ℕ) : ℝ) ^ 2 * (L.totient : ℝ)⁻¹ *
        ((2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)))) :=
    (mul_le_mul_of_nonneg_left hQinv (by positivity)).trans_eq (by ring)
  have hnn : (0 : ℝ) ≤ ((h + 2 : ℕ) : ℝ) ^ 2 * (L.totient : ℝ)⁻¹ *
      ((2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)))) := by positivity
  linarith

lemma med_d1_sum_le {k : ℕ} (hk20 : 20 ≤ k) :
    let Y : ℕ := 2 ^ k
    let Nsmall : ℕ := Nat.floor ((Y : ℝ) ^ (1 / 5 : ℝ))
    let Nbig : ℕ := Nat.floor (12 * (Y : ℝ) ^ (1 / 2 : ℝ))
    ∑ d₁ ∈ Ioc Nsmall Nbig,
      (4 * cDiv * (d₁ : ℝ) ^ (1 / 8 : ℝ) * (8 * (Y : ℝ) * (d₁ : ℝ) ^ (-(3 / 2 : ℝ)) + 1)) ≤
      2000 * cDiv * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by
  intro Y Nsmall Nbig
  have hcD : 0 < cDiv := by unfold cDiv; positivity
  have hYr : (0 : ℝ) < Y := by positivity
  have hYr_eq : (Y : ℝ) = (2 : ℝ) ^ k := by simp [Y]
  have hNsmall_ge : 2 ≤ Nsmall := Nat.le_floor (by
    rw [hYr_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((k : ℝ) * (1 / 5 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have hk20r : (20 : ℝ) ≤ k := by exact_mod_cast hk20
            linarith))
  by_cases hNN : Nsmall < Nbig
  · have hNsm_lb : (Y : ℝ) ^ (1 / 5 : ℝ) / 2 ≤ (Nsmall : ℝ) := by
      have h1 : (Y : ℝ) ^ (1 / 5 : ℝ) < (Nsmall : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (2 : ℝ) ≤ Nsmall := by exact_mod_cast hNsmall_ge
      linarith
    have hsum1 : ∑ d₁ ∈ Ioc Nsmall Nbig, (d₁ : ℝ) ^ (-(11 / 8 : ℝ)) ≤
        16 * (2 : ℝ) ^ (-(3 / 80 : ℝ) * k) := by
      have hle19 : ∀ d₁ ∈ Ioc Nsmall Nbig,
          (d₁ : ℝ) ^ (-(11 / 8 : ℝ)) ≤ (d₁ : ℝ) ^ (-(19 / 16 : ℝ)) := fun d₁ hd₁ =>
        Real.rpow_le_rpow_of_exponent_le
          (by rw [mem_Ioc] at hd₁; exact_mod_cast (show 1 ≤ d₁ by omega)) (by norm_num)
      have h1 : ∑ d₁ ∈ Ioc Nsmall Nbig, (d₁ : ℝ) ^ (-(11 / 8 : ℝ)) ≤
          8 * (Nsmall : ℝ) ^ (-(3 / 16 : ℝ)) :=
        (sum_le_sum hle19).trans (sum_rpow_tail (by omega) Nbig hNN)
      have h2_316 : ((2 : ℝ)⁻¹) ^ (-(3 / 16 : ℝ)) ≤ 2 := by
        rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
          (Real.rpow_one 2)
      have h2 : (Nsmall : ℝ) ^ (-(3 / 16 : ℝ)) ≤ 2 * (2 : ℝ) ^ (-(3 / 80 : ℝ) * k) :=
        calc (Nsmall : ℝ) ^ (-(3 / 16 : ℝ))
            ≤ ((Y : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(3 / 16 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hNsm_lb (by norm_num)
          _ = ((2 : ℝ)⁻¹) ^ (-(3 / 16 : ℝ)) * ((Y : ℝ) ^ (1 / 5 : ℝ)) ^ (-(3 / 16 : ℝ)) := by
              rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num), mul_comm]
          _ ≤ 2 * ((Y : ℝ) ^ (1 / 5 : ℝ)) ^ (-(3 / 16 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2_316 (by positivity)
          _ = 2 * (2 : ℝ) ^ (-(3 / 80 : ℝ) * k) := by
              rw [hYr_eq, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; congr 2; ring
      linarith
    have hsum2 : ∑ d₁ ∈ Ioc Nsmall Nbig, (d₁ : ℝ) ^ (1 / 8 : ℝ) ≤
        24 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by
      have hNb : (Nbig : ℝ) ≤ 12 * (Y : ℝ) ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
      have h12_8 : (12 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
        calc (12 : ℝ) ^ (1 / 8 : ℝ) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans
                (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num))
          _ = 2 := by
              rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; norm_num
      have hcard_m : ((Ioc Nsmall Nbig).card : ℝ) ≤ 12 * (Y : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Nat.card_Ioc]
        exact (show ((Nbig - Nsmall : ℕ) : ℝ) ≤ Nbig by
          exact_mod_cast Nat.sub_le Nbig Nsmall).trans hNb
      calc ∑ d₁ ∈ Ioc Nsmall Nbig, (d₁ : ℝ) ^ (1 / 8 : ℝ)
          ≤ ∑ _d₁ ∈ Ioc Nsmall Nbig, (12 * (Y : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 8 : ℝ) :=
            sum_le_sum fun d₁ hd₁ => Real.rpow_le_rpow (by positivity)
              ((Nat.cast_le.mpr (mem_Ioc.mp hd₁).2).trans hNb) (by norm_num)
        _ = ((Ioc Nsmall Nbig).card : ℝ) * (12 * (Y : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 8 : ℝ) := by
            simp [nsmul_eq_mul]
        _ ≤ (12 * (Y : ℝ) ^ (1 / 2 : ℝ)) * (2 * ((Y : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 8 : ℝ)) :=
            mul_le_mul hcard_m (by
              rw [Real.mul_rpow (by norm_num) (by positivity)]
              exact mul_le_mul_of_nonneg_right h12_8 (by positivity))
              (by positivity) (by positivity)
        _ = 24 * (2 : ℝ) ^ ((9 / 16 : ℝ) * k) := by
            have hexp : (Y : ℝ) ^ (1 / 2 : ℝ) * ((Y : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 8 : ℝ) =
                (2 : ℝ) ^ ((9 / 16 : ℝ) * k) := by
              rw [← Real.rpow_mul hYr.le, ← Real.rpow_add hYr, hYr_eq, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num)]; congr 1; ring
            calc _ = 24 * ((Y : ℝ) ^ (1 / 2 : ℝ) * ((Y : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 8 : ℝ)) := by
                  ring
              _ = _ := by rw [hexp]
        _ ≤ 24 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)) (by norm_num)
    have hY_comb : (Y : ℝ) * (2 : ℝ) ^ (-(3 / 80 : ℝ) * k) =
        (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by
      rw [hYr_eq, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by norm_num)]; congr 1; ring
    calc _ = ∑ d₁ ∈ Ioc Nsmall Nbig,
            (32 * cDiv * (Y : ℝ) * (d₁ : ℝ) ^ (-(11 / 8 : ℝ)) +
              4 * cDiv * (d₁ : ℝ) ^ (1 / 8 : ℝ)) := sum_congr rfl fun d₁ hd₁ => by
            have hd1r : (0 : ℝ) < d₁ :=
              Nat.cast_pos.mpr (by have := (mem_Ioc.mp hd₁).1; omega)
            have hpw : (d₁ : ℝ) ^ (1 / 8 : ℝ) * (d₁ : ℝ) ^ (-(3 / 2 : ℝ)) =
                (d₁ : ℝ) ^ (-(11 / 8 : ℝ)) := by rw [← Real.rpow_add hd1r]; norm_num
            linear_combination 32 * cDiv * (Y : ℝ) * hpw
      _ = 32 * cDiv * (Y : ℝ) * (∑ d₁ ∈ Ioc Nsmall Nbig, (d₁ : ℝ) ^ (-(11 / 8 : ℝ))) +
            4 * cDiv * (∑ d₁ ∈ Ioc Nsmall Nbig, (d₁ : ℝ) ^ (1 / 8 : ℝ)) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ 32 * cDiv * (Y : ℝ) * (16 * (2 : ℝ) ^ (-(3 / 80 : ℝ) * k)) +
            4 * cDiv * (24 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k)) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum1 (by positivity))
            (mul_le_mul_of_nonneg_left hsum2 (by positivity))
      _ = 608 * cDiv * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by
          calc _ = 512 * cDiv * ((Y : ℝ) * (2 : ℝ) ^ (-(3 / 80 : ℝ) * k)) +
                  96 * cDiv * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by ring
            _ = _ := by rw [hY_comb]; ring
      _ ≤ 2000 * cDiv * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by
          have : (0 : ℝ) < cDiv * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by positivity
          linarith
  · have hem : Ioc Nsmall Nbig = ∅ := by
      ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
    rw [hem, sum_empty]; positivity

lemma dyadic_bad_primes_bound {D : ℕ} (hD : 3000 ≤ D)
    (hDtail : ∀ (T N : ℕ),
      (96 : ℝ) * ∑ t ∈ range T, ∑ h ∈ Icc 27 (32 + 4 * t), ((h + 2 : ℕ) : ℝ) ^ 2 *
        ∑ s ∈ ({2, 3, 4} : Finset ℕ),
          ∑ d₁ ∈ (Icc 2 N).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
            ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2),
              ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ ≤ 1 / 8) :
    let q := D.factorial / 2
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      (((Ioc (2 ^ k) (2 ^ (k + 1))).filter
          (fun p : ℕ => p.Prime ∧ (p : ZMod q) = -1 ∧ 2 * p ≤ a381466 (2 * p))).card : ℝ) ≤
        (1 / 4 : ℝ) * (2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1))) := by
  classical
  intro q
  have hfac_pos : 40 < D.factorial := by
    have : (5 : ℕ).factorial ≤ D.factorial := Nat.factorial_le (by omega)
    norm_num [Nat.factorial] at this; omega
  have hq_pos : 0 < q := by dsimp only [q]; omega
  have hq_r : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hqt_r : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
  -- Pick `K₀` large enough using `isLittleO` / `Tendsto` for the elementary asymptotic thresholds!
  have ht1 : ∀ᶠ k : ℕ in atTop, D.factorial < 2 ^ k :=
    eventually_atTop.mpr ⟨D.factorial + 1, fun k hk =>
      lt_of_le_of_lt (by omega : D.factorial ≤ k) (Nat.lt_pow_self one_lt_two)⟩
  have ht2 : ∀ᶠ k : ℕ in atTop, 80 * (q : ℝ) ≤ ((2 : ℝ) ^ k) ^ (1 / 20 : ℝ) := by
    have : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (1 / 20 : ℝ)) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) (by norm_num))
    refine (this.eventually_ge_atTop (80 * (q : ℝ))).mono fun k hk => ?_
    have heq : ((2 : ℝ) ^ (1 / 20 : ℝ)) ^ k = ((2 : ℝ) ^ k) ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rwa [heq] at hk
  have ht3 : ∀ᶠ k : ℕ in atTop,
      2 * (q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)) ≤ ((2 : ℝ) ^ k) ^ (1 / 6 : ℝ) := by
    -- `(k + 1) / (2^(1/6))^k → 0`!
    have hb : (1 : ℝ) < (2 : ℝ) ^ (1 / 6 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    have ho : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ k) atTop (nhds 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hb
      have h2 := tendsto_pow_const_div_const_pow_of_one_lt 0 hb
      simpa [add_div, pow_one, pow_zero] using h1.add h2
    have hc : 0 < (2 * (q.totient : ℝ) * Real.log 2)⁻¹ := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    refine ((tendsto_order.mp ho).2 _ hc).mono fun k hk => ?_
    have hpow : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ k = ((2 : ℝ) ^ k) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [div_lt_iff₀ (by positivity), hpow] at hk
    have hlg : Real.log ((2 : ℝ) ^ (k + 1)) = ((k : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_pow]; push_cast; rfl
    rw [hlg]
    have hpos : 0 < 2 * (q.totient : ℝ) * Real.log 2 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    have h2 := mul_le_mul_of_nonneg_left hk.le hpos.le
    rw [mul_inv_cancel_left₀ hpos.ne'] at h2
    linarith
  -- Medium-range asymptotic: `C_med * (k + 1)^3 * (2^(37/40))^k ≤ (1/8) * 2^k / (q.totient * log(2^(k+1)))`!
  let Cmed : ℝ := 200000 * cDiv
  have ht4 : ∀ᶠ k : ℕ in atTop,
      Cmed * ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) ≤
        (1 / 8 : ℝ) * (2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1))) := by
    have hb : (1 : ℝ) < (2 : ℝ) ^ (3 / 80 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    have ho : Tendsto (fun k : ℕ => ((k : ℝ) ^ 4) / ((2 : ℝ) ^ (3 / 80 : ℝ)) ^ k) atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 4 hb
    have hden_pos : 0 < 16 * Cmed * (q.totient : ℝ) * Real.log 2 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      unfold Cmed cDiv; positivity
    refine (((tendsto_order.mp ho).2 ((1 / 8 : ℝ) / (16 * Cmed * (q.totient : ℝ) * Real.log 2))
      (by positivity)).and (eventually_ge_atTop 1)).mono fun k ⟨hk, hk1⟩ => ?_
    have hk4 : ((k : ℝ) + 1) ^ 4 ≤ 16 * (k : ℝ) ^ 4 := by
      have : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
        have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith
      calc ((k : ℝ) + 1) ^ 4 ≤ (2 * (k : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = 16 * (k : ℝ) ^ 4 := by ring
    have hlg : Real.log ((2 : ℝ) ^ (k + 1)) = ((k : ℝ) + 1) * Real.log 2 := by
      rw [Real.log_pow]; push_cast; rfl
    have hlg_pos : 0 < (q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)) := by
      rw [hlg]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    rw [le_div_iff₀ hlg_pos, hlg]
    have hsplit : (2 : ℝ) ^ ((77 / 80 : ℝ) * k) * ((2 : ℝ) ^ (3 / 80 : ℝ)) ^ k = (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 80 : ℝ)), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ)]
      congr 1; ring
    rw [div_lt_iff₀ (by positivity)] at hk
    have hcpos : 0 ≤ 16 * Cmed * (q.totient : ℝ) * Real.log 2 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); unfold Cmed cDiv; positivity
    have h1 : (k : ℝ) ^ 4 * (16 * Cmed * (q.totient : ℝ) * Real.log 2 *
        (2 : ℝ) ^ ((77 / 80 : ℝ) * k)) ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ k := by
      have := mul_le_mul_of_nonneg_right hk.le hcpos
      calc (k : ℝ) ^ 4 * (16 * Cmed * (q.totient : ℝ) * Real.log 2 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k))
          ≤ ((1 / 8 : ℝ) / (16 * Cmed * (q.totient : ℝ) * Real.log 2) *
              ((2 : ℝ) ^ (3 / 80 : ℝ)) ^ k) *
            (16 * Cmed * (q.totient : ℝ) * Real.log 2 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k)) := this
        _ = (1 / 8 : ℝ) * ((2 : ℝ) ^ ((77 / 80 : ℝ) * k) * ((2 : ℝ) ^ (3 / 80 : ℝ)) ^ k) := by
            have hdn : 16 * Cmed * (q.totient : ℝ) * Real.log 2 ≠ 0 := hden_pos.ne'
            calc _ = (1 / 8 : ℝ) * (((16 * Cmed * (q.totient : ℝ) * Real.log 2)⁻¹ *
                    (16 * Cmed * (q.totient : ℝ) * Real.log 2)) *
                    ((2 : ℝ) ^ ((77 / 80 : ℝ) * k) * ((2 : ℝ) ^ (3 / 80 : ℝ)) ^ k)) := by ring
              _ = _ := by rw [inv_mul_cancel₀ hdn, one_mul]
        _ = (1 / 8 : ℝ) * (2 : ℝ) ^ k := by rw [hsplit]
    have hcm0 : 0 ≤ Cmed * (q.totient : ℝ) * Real.log 2 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); unfold Cmed cDiv; positivity
    calc Cmed * ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) *
            ((q.totient : ℝ) * (((k : ℝ) + 1) * Real.log 2))
        = ((k : ℝ) + 1) ^ 4 *
            (Cmed * (q.totient : ℝ) * Real.log 2 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k)) := by ring
      _ ≤ (16 * (k : ℝ) ^ 4) *
            (Cmed * (q.totient : ℝ) * Real.log 2 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k)) :=
          mul_le_mul_of_nonneg_right hk4 hcm0
      _ ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ k := by linarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (ht1.and (ht2.and (ht3.and (ht4.and (eventually_ge_atTop 20)))))
  refine ⟨K₀, by have := (hK₀ K₀ le_rfl).2.2.2.2; omega, fun k hk => ?_⟩
  obtain ⟨hk_fac, hk_q, hk_err, hk_med, hk20⟩ := hK₀ k hk
  set Y : ℕ := 2 ^ k
  have hY2 : 2 ^ (k + 1) = 2 * Y := by dsimp only [Y]; rw [pow_succ, mul_comm]
  have hYr : (0 : ℝ) < Y := by positivity
  have hYr_eq : (Y : ℝ) = (2 : ℝ) ^ k := by simp [Y]
  have hlog2Y : 0 < Real.log ((2 : ℝ) ^ (k + 1)) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 ^ (k + 1) by
      exact Nat.one_lt_pow (by omega) one_lt_two))
  let Bad := (Ioc Y (2 * Y)).filter
    (fun p : ℕ => p.Prime ∧ (p : ZMod q) = -1 ∧ 2 * p ≤ a381466 (2 * p))
  let Nsmall : ℕ := Nat.floor (((Y : ℝ)) ^ (1 / 5 : ℝ))
  let Nbig : ℕ := Nat.floor (12 * ((Y : ℝ)) ^ (1 / 2 : ℝ))
  let Tmax : ℕ := k + 2
  have hNsmall_ge : 2 ≤ Nsmall := Nat.le_floor (by
    rw [hYr_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((k : ℝ) * (1 / 5 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have hk20r : (20 : ℝ) ≤ k := by exact_mod_cast hk20
            linarith))
  -- Cover `Bad` by `Small` (`d₁ ≤ Nsmall`) and `Med` (`Nsmall < d₁ ≤ Nbig`).
  let cell := fun (t h s d₁ d₂ : ℕ) =>
    (Ioc Y (2 * Y)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = -1 ∧ h ≤ 2 * p ∧
      d₁ ∣ 2 * p - h ∧ d₂ ∣ 2 * p - h + s)
  have hcover : ∀ p ∈ Bad,
      ∃ t ∈ range Tmax, ∃ h ∈ Icc 27 (32 + 4 * t), ∃ s ∈ ({2, 3, 4} : Finset ℕ),
        ∃ d₁ ∈ (Icc 2 Nbig).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
          ∃ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter
              (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂),
            p ∈ cell t h s d₁ d₂ ∧
              Nat.gcd q d₁ ≤ h + 2 ∧ Nat.gcd q d₂ ≤ h + 2 := by
    intro p hp
    simp only [Bad, mem_filter, mem_Ioc] at hp
    obtain ⟨t, h, s, d₁, d₂, hh1, hh2, hhp, hs, hd1, hd2, hpow, hd1sq, hsq, hd2m, hlcm4,
      hdvd1, hdvd2, hg1, hg2⟩ :=
      bad_prime_witness hD (lt_trans hk_fac hp.1.1) hp.2.2.1 hp.2.2.2
    have hd1_le : d₁ ≤ Nbig := Nat.le_floor (by
      have h1 : (d₁ : ℝ) ^ 2 ≤ 128 * (Y : ℝ) := by
        have : d₁ ^ 2 ≤ 128 * Y := by omega
        exact_mod_cast this
      have h2 : (12 * (Y : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 144 * (Y : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((Y : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hYr.le]; norm_num
      nlinarith [sq_nonneg ((d₁ : ℝ) - 12 * (Y : ℝ) ^ (1 / 2 : ℝ)),
        show (0 : ℝ) ≤ 12 * (Y : ℝ) ^ (1 / 2 : ℝ) by positivity])
    have ht_lt : t < Tmax := by
      have h1 : 2 ^ (2 ^ t) < 2 ^ (k + 1) := by
        have h2pow : 10 * 2 ^ (2 ^ t) ≤ D ^ (2 ^ t) := by
          have ht1' : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 two_pos
          calc 10 * 2 ^ (2 ^ t) ≤ 2 ^ 4 * 2 ^ (2 ^ t) := by omega
            _ ≤ (2 ^ 5) ^ (2 ^ t) := by
                rw [← pow_add, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
            _ ≤ D ^ (2 ^ t) := Nat.pow_le_pow_left (by omega) _
        have hY1024 : 1024 ≤ Y := by
          calc (1024 : ℕ) = 2 ^ 10 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
        have hd1_Y : d₁ < 2 * Y := by nlinarith
        rw [hY2]; omega
      have h2 : 2 ^ t < k + 1 := (Nat.pow_lt_pow_iff_right one_lt_two).mp h1
      have h3 : t < 2 ^ t := Nat.lt_pow_self one_lt_two
      dsimp only [Tmax]; omega
    have hm_ne : alphaC s * d₁ + betaC s ≠ 0 := by
      rcases hs with rfl | rfl | rfl <;> simp [alphaC, betaC]
    exact ⟨t, mem_range.mpr ht_lt, h, mem_Icc.mpr ⟨hh1, hh2⟩, s, by
        rcases hs with rfl | rfl | rfl <;> simp,
      d₁, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, hd1_le⟩, hpow⟩,
      d₂, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd2m, hm_ne⟩, hsq, hlcm4⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr hp.1, hp.2.1, hp.2.2.1, by omega, hdvd1, hdvd2⟩,
      hg1, hg2⟩
  -- Split `Bad = BadS ∪ BadM` into small `d₁ ≤ Nsmall` and medium `Nsmall < d₁ ≤ Nbig`.
  let cellG := fun (t h s d₁ d₂ : ℕ) =>
    if Nat.gcd q d₁ ≤ h + 2 ∧ Nat.gcd q d₂ ≤ h + 2 then cell t h s d₁ d₂ else ∅
  have hBad_le : (Bad.card : ℝ) ≤
      (∑ t ∈ range Tmax, ∑ h ∈ Icc 27 (32 + 4 * t), ∑ s ∈ ({2, 3, 4} : Finset ℕ),
        ∑ d₁ ∈ (Icc 2 Nsmall).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
          ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter
              (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂),
            ((cellG t h s d₁ d₂).card : ℝ)) +
      (∑ t ∈ range Tmax, ∑ h ∈ Icc 27 (32 + 4 * t), ∑ s ∈ ({2, 3, 4} : Finset ℕ),
        ∑ d₁ ∈ Ioc Nsmall Nbig,
          ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter
              (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂),
            ((cellG t h s d₁ d₂).card : ℝ)) := by
    obtain ⟨BadS, BadM, hBS, hBM, h0⟩ := card_split_le Bad
      (fun p => ∃ t ∈ range Tmax, ∃ h ∈ Icc 27 (32 + 4 * t), ∃ s ∈ ({2, 3, 4} : Finset ℕ),
        ∃ d₁ ∈ (Icc 2 Nsmall).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
          ∃ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter
              (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂),
            p ∈ cellG t h s d₁ d₂)
      (fun p => ∃ t ∈ range Tmax, ∃ h ∈ Icc 27 (32 + 4 * t), ∃ s ∈ ({2, 3, 4} : Finset ℕ),
        ∃ d₁ ∈ Ioc Nsmall Nbig,
          ∃ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter
              (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂),
            p ∈ cellG t h s d₁ d₂)
      (fun p hp => by
        obtain ⟨t, ht, h, hh, s, hs, d₁, hd₁, d₂, hd₂, hpc, hg1, hg2⟩ := hcover p hp
        have hpcG : p ∈ cellG t h s d₁ d₂ := by
          simp only [cellG, hg1, hg2, and_self, ↓reduceIte]; exact hpc
        obtain ⟨hd1I, hd1p⟩ := mem_filter.mp hd₁
        obtain ⟨hd1_lo, hd1_hi⟩ := mem_Icc.mp hd1I
        by_cases hsm : d₁ ≤ Nsmall
        · exact Or.inl ⟨t, ht, h, hh, s, hs, d₁,
            mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1_lo, hsm⟩, hd1p⟩, d₂, hd₂, hpcG⟩
        · exact Or.inr ⟨t, ht, h, hh, s, hs, d₁,
            mem_Ioc.mpr ⟨by omega, hd1_hi⟩, d₂, hd₂, hpcG⟩)
    have h1 := card_cover5_le BadS (range Tmax) (fun t => Icc 27 (32 + 4 * t)) {2, 3, 4}
      (fun t => (Icc 2 Nsmall).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁))
      (fun s d₁ => (alphaC s * d₁ + betaC s).divisors.filter
        (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂))
      cellG hBS
    have h2 := card_cover5_le BadM (range Tmax) (fun t => Icc 27 (32 + 4 * t)) {2, 3, 4}
      (fun _ => Ioc Nsmall Nbig)
      (fun s d₁ => (alphaC s * d₁ + betaC s).divisors.filter
        (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂))
      cellG hBM
    linarith
  -- Bound the small sum via Selberg Brun-Titchmarsh + `hDtail`!
  have hSmall_le :
      (∑ t ∈ range Tmax, ∑ h ∈ Icc 27 (32 + 4 * t), ∑ s ∈ ({2, 3, 4} : Finset ℕ),
        ∑ d₁ ∈ (Icc 2 Nsmall).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
          ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter
              (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂),
            ((cellG t h s d₁ d₂).card : ℝ)) ≤
        (1 / 8 : ℝ) * (2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1))) := by
    have hcell_bt : ∀ t h, ∀ s ∈ ({2, 3, 4} : Finset ℕ),
        ∀ d₁ ∈ (Icc 2 Nsmall).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
        ∀ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter
            (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂),
        ((cellG t h s d₁ d₂).card : ℝ) ≤
          (96 : ℝ) * ((h + 2 : ℕ) : ℝ) ^ 2 * ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ *
            ((2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)))) := by
      intro t h s hs d₁ hd₁ d₂ hd₂
      dsimp only [cellG]
      split_ifs with hgg
      · have hd1_2 : 2 ≤ d₁ := (mem_Icc.mp (mem_filter.mp hd₁).1).1
        have hd1_sm : (d₁ : ℝ) ≤ ((2 : ℝ) ^ k) ^ (1 / 5 : ℝ) := by
          rw [← hYr_eq]
          exact (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hd₁).1).2).trans
            (Nat.floor_le (by positivity))
        have hm_pos : 0 < alphaC s * d₁ + betaC s := by
          simp only [mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> simp [alphaC, betaC]
        have hd2_dvd := Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1
        have hd2_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd2_dvd hm_pos
        have hd2_le : d₂ ≤ 10 * d₁ := (Nat.le_of_dvd hm_pos hd2_dvd).trans (by
          simp only [mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> simp [alphaC, betaC] <;> omega)
        exact (Nat.cast_le.mpr (card_le_card fun p hp => mem_filter.mpr (mem_filter.mp hp))).trans
          (small_cell_bt_le hq_pos hk_q hk_err hd1_2 hd1_sm hd2_pos hd2_le hgg.1 hgg.2)
      · rw [card_empty, Nat.cast_zero]; positivity
    have hfactor : (2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1))) ≥ 0 := by
      positivity
    calc _ ≤ ∑ t ∈ range Tmax, ∑ h ∈ Icc 27 (32 + 4 * t), ∑ s ∈ ({2, 3, 4} : Finset ℕ),
            ∑ d₁ ∈ (Icc 2 Nsmall).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
              ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2),
                (96 : ℝ) * ((h + 2 : ℕ) : ℝ) ^ 2 * ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹ *
                  ((2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)))) :=
          sum_le_sum fun t _ => sum_le_sum fun h _ => sum_le_sum fun s hs =>
            sum_le_sum fun d₁ hd₁ => (sum_le_sum (hcell_bt t h s hs d₁ hd₁)).trans
              (sum_le_sum_of_subset_of_nonneg
                (fun d₂ hd₂ => mem_filter.mpr ⟨(mem_filter.mp hd₂).1, (mem_filter.mp hd₂).2.1⟩)
                fun _ _ _ => by positivity)
      _ = ((96 : ℝ) * ∑ t ∈ range Tmax, ∑ h ∈ Icc 27 (32 + 4 * t), ((h + 2 : ℕ) : ℝ) ^ 2 *
            ∑ s ∈ ({2, 3, 4} : Finset ℕ),
              ∑ d₁ ∈ (Icc 2 Nsmall).filter (fun d₁ => D ^ (2 ^ t) < 10 * d₁),
                ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter (fun d₂ => d₁ ≤ d₂ ^ 2),
                  ((Nat.lcm d₁ d₂).totient : ℝ)⁻¹) *
            ((2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)))) := by
          simp only [mul_sum, sum_mul]; refine sum_congr rfl fun t _ =>
            sum_congr rfl fun h _ => sum_congr rfl fun s _ =>
              sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => by ring
      _ ≤ (1 / 8 : ℝ) * ((2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)))) :=
          mul_le_mul_of_nonneg_right (hDtail Tmax Nsmall) hfactor
      _ = _ := by ring
  -- Bound the medium sum via `card_medium_ap_le` + `ht4`!
  have hMed_le :
      (∑ t ∈ range Tmax, ∑ h ∈ Icc 27 (32 + 4 * t), ∑ s ∈ ({2, 3, 4} : Finset ℕ),
        ∑ d₁ ∈ Ioc Nsmall Nbig,
          ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter
              (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂),
            ((cellG t h s d₁ d₂).card : ℝ)) ≤
        (1 / 8 : ℝ) * (2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1))) := by
    have hinner_m : ∀ (t h : ℕ), ∀ s ∈ ({2, 3, 4} : Finset ℕ),
        ∑ d₁ ∈ Ioc Nsmall Nbig,
          ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter
              (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂),
            ((cellG t h s d₁ d₂).card : ℝ) ≤
          2000 * cDiv * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by
      intro t h s hs
      have hper_d1 : ∀ d₁ ∈ Ioc Nsmall Nbig,
          ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter
              (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂),
            ((cellG t h s d₁ d₂).card : ℝ) ≤
          4 * cDiv * (d₁ : ℝ) ^ (1 / 8 : ℝ) *
            (8 * (Y : ℝ) * (d₁ : ℝ) ^ (-(3 / 2 : ℝ)) + 1) := by
        intro d₁ hd₁
        rw [mem_Ioc] at hd₁
        have hd1_pos : 0 < d₁ := by omega
        have hm_pos : 0 < alphaC s * d₁ + betaC s := by
          simp only [mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl | rfl <;> simp [alphaC, betaC]
        have hm_le : ((alphaC s * d₁ + betaC s : ℕ) : ℝ) ≤ 10 * (d₁ : ℝ) := by
          have : alphaC s * d₁ + betaC s ≤ 10 * d₁ := by
            simp only [mem_insert, mem_singleton] at hs
            rcases hs with rfl | rfl | rfl <;> simp [alphaC, betaC] <;> omega
          exact_mod_cast this
        have hper_d2 : ∀ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter
              (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂),
            ((cellG t h s d₁ d₂).card : ℝ) ≤
              8 * (Y : ℝ) * (d₁ : ℝ) ^ (-(3 / 2 : ℝ)) + 1 := by
          intro d₂ hd₂
          dsimp only [cellG]; split_ifs
          · have hd2_pos : 0 < d₂ :=
              Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1) hm_pos
            have hsub : cell t h s d₁ d₂ ⊆ (Ioc Y (2 * Y)).filter
                (fun p => h ≤ 2 * p ∧ d₁ ∣ 2 * p - h ∧ d₂ ∣ 2 * p - h + s) := fun p hp => by
              simp only [cell, mem_filter] at hp ⊢
              exact ⟨hp.1, hp.2.2.2⟩
            exact (by exact_mod_cast card_le_card hsub : ((cell t h s d₁ d₂).card : ℝ) ≤ _).trans
              (card_medium_ap_le Y d₁ d₂ h s hd1_pos hd2_pos (mem_filter.mp hd₂).2.2
                (mem_filter.mp hd₂).2.1)
          · rw [card_empty, Nat.cast_zero]; positivity
        have h10_8 : (10 : ℝ) ^ (1 / 8 : ℝ) ≤ 4 := by
          calc (10 : ℝ) ^ (1 / 8 : ℝ) ≤ (16 : ℝ) ^ (1 / 2 : ℝ) :=
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans
                  (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num))
            _ = 4 := by
                rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by norm_num)]; norm_num
        have hcD0 : 0 ≤ cDiv := by unfold cDiv; positivity
        have hdiv_cnt : (((alphaC s * d₁ + betaC s).divisors.filter
              (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂)).card : ℝ) ≤
            4 * cDiv * (d₁ : ℝ) ^ (1 / 8 : ℝ) :=
          calc _ ≤ ((alphaC s * d₁ + betaC s).divisors.card : ℝ) := by
                exact_mod_cast card_le_card (filter_subset _ _)
            _ ≤ cDiv * ((alphaC s * d₁ + betaC s : ℕ) : ℝ) ^ (1 / 8 : ℝ) :=
                card_divisors_le_rpow hm_pos
            _ ≤ cDiv * (10 * (d₁ : ℝ)) ^ (1 / 8 : ℝ) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm_le (by norm_num)) hcD0
            _ = cDiv * (10 : ℝ) ^ (1 / 8 : ℝ) * (d₁ : ℝ) ^ (1 / 8 : ℝ) := by
                rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
            _ ≤ 4 * cDiv * (d₁ : ℝ) ^ (1 / 8 : ℝ) :=
                mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        calc _ ≤ ∑ _d₂ ∈ _, (8 * (Y : ℝ) * (d₁ : ℝ) ^ (-(3 / 2 : ℝ)) + 1) := sum_le_sum hper_d2
          _ = _ := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hdiv_cnt (by positivity)
      exact (sum_le_sum hper_d1).trans (med_d1_sum_le hk20)
    have hcD : 0 < cDiv := by unfold cDiv; positivity
    have hs_card : (({2, 3, 4} : Finset ℕ).card : ℝ) ≤ 3 := by
      exact_mod_cast (card_insert_le 2 {3, 4}).trans (Nat.add_le_add_right (card_insert_le 3 {4}) 1)
    have hth_cnt : ∑ t ∈ range Tmax, ((Icc 27 (32 + 4 * t)).card : ℝ) ≤
        30 * ((k : ℝ) + 1) ^ 3 := by
      calc ∑ t ∈ range Tmax, ((Icc 27 (32 + 4 * t)).card : ℝ)
          ≤ ∑ _t ∈ range Tmax, (10 * ((k : ℝ) + 1)) := sum_le_sum fun t ht => by
            rw [mem_range] at ht; rw [Nat.card_Icc]
            have : 32 + 4 * t + 1 - 27 ≤ 10 * (k + 1) := by dsimp only [Tmax] at ht; omega
            exact_mod_cast this
        _ = (Tmax : ℝ) * (10 * ((k : ℝ) + 1)) := by simp [nsmul_eq_mul]
        _ ≤ (2 * ((k : ℝ) + 1)) * (10 * ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_right
            (by dsimp only [Tmax]; push_cast; linarith) (by positivity)
        _ ≤ 30 * ((k : ℝ) + 1) ^ 3 := by
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            nlinarith [sq_nonneg ((k : ℝ) + 1)]
    have hstepA : (∑ t ∈ range Tmax, ∑ h ∈ Icc 27 (32 + 4 * t), ∑ s ∈ ({2, 3, 4} : Finset ℕ),
        ∑ d₁ ∈ Ioc Nsmall Nbig,
          ∑ d₂ ∈ (alphaC s * d₁ + betaC s).divisors.filter
              (fun d₂ => d₁ ≤ d₂ ^ 2 ∧ d₁ * d₂ ≤ 4 * Nat.lcm d₁ d₂),
            ((cellG t h s d₁ d₂).card : ℝ)) ≤
        (∑ t ∈ range Tmax, ((Icc 27 (32 + 4 * t)).card : ℝ)) *
          (6000 * cDiv * (2 : ℝ) ^ ((77 / 80 : ℝ) * k)) := by
      calc _ ≤ ∑ t ∈ range Tmax, ∑ _h ∈ Icc 27 (32 + 4 * t),
              3 * (2000 * cDiv * (2 : ℝ) ^ ((77 / 80 : ℝ) * k)) :=
            sum_le_sum fun t _ => sum_le_sum fun h _ =>
              (sum_le_sum (hinner_m t h)).trans (by
                simp only [sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right hs_card (by positivity))
        _ = _ := by simp only [sum_const, nsmul_eq_mul, ← sum_mul]; ring
    have hstepB : (∑ t ∈ range Tmax, ((Icc 27 (32 + 4 * t)).card : ℝ)) *
          (6000 * cDiv * (2 : ℝ) ^ ((77 / 80 : ℝ) * k)) ≤
        Cmed * ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by
      have h1 := mul_le_mul_of_nonneg_right hth_cnt
        (show 0 ≤ 6000 * cDiv * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) by positivity)
      have h2 : (30 * ((k : ℝ) + 1) ^ 3) * (6000 * cDiv * (2 : ℝ) ^ ((77 / 80 : ℝ) * k)) ≤
          (200000 * cDiv) * ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by
        have hfac_nn : 0 ≤ cDiv * ((k : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((77 / 80 : ℝ) * k) := by
          positivity
        linarith
      exact h1.trans h2
    exact (hstepA.trans hstepB).trans hk_med
  rw [hY2]
  have hBad_eq : (((Ioc Y (2 * Y)).filter
      (fun p : ℕ => p.Prime ∧ (p : ZMod q) = -1 ∧ 2 * p ≤ a381466 (2 * p))).card : ℝ) =
      (Bad.card : ℝ) :=
    congrArg (fun S : Finset ℕ => (S.card : ℝ)) (ext fun p => by simp only [Bad, mem_filter])
  rw [hBad_eq]
  exact (hBad_le.trans (add_le_add hSmall_le hMed_le)).trans_eq (by ring)

theorem infinite_good_primes :
    {p : ℕ | p.Prime ∧ a381466 (2 * p) < 2 * p}.Infinite := by
  by_contra hfin
  replace hfin : {p : ℕ | p.Prime ∧ a381466 (2 * p) < 2 * p}.Finite := Set.not_infinite.mp hfin
  obtain ⟨D, hD, hDtail⟩ := exists_good_D
  obtain ⟨K₀, hK₀1, hdyad⟩ := dyadic_bad_primes_bound hD hDtail
  set q := D.factorial / 2
  have hfac_gt : 40 < D.factorial := by
    have : (5 : ℕ).factorial ≤ D.factorial := Nat.factorial_le (by omega)
    norm_num [Nat.factorial] at this; omega
  have hq_ge2 : 2 ≤ q := by dsimp only [q]; omega
  have : NeZero q := ⟨by omega⟩
  let a : ZMod q := -1
  have ha : IsUnit a := ⟨⟨-1, -1, by ring, by ring⟩, rfl⟩
  -- Pick `K₁ ≥ K₀` so that all elements of the finite good set are `≤ 2 ^ K₁`.
  obtain ⟨M₀, hM₀⟩ := hfin.bddAbove
  let K₁ : ℕ := max (M₀ + 1) K₀
  have hM₀_lt : M₀ < 2 ^ K₁ :=
    lt_of_le_of_lt (by have := le_max_left (M₀ + 1) K₀; omega : M₀ ≤ K₁)
      (Nat.lt_pow_self one_lt_two)
  have hK₀_le : K₀ ≤ K₁ := le_max_right _ _
  -- Hence every prime `p > 2 ^ K₁` with `(p : ZMod q) = -1` satisfies `2 * p ≤ a381466 (2 * p)`!
  have hall_bad : ∀ p : ℕ, 2 ^ K₁ < p → p.Prime → (p : ZMod q) = a →
      2 * p ≤ a381466 (2 * p) := by
    intro p hp hpp hpa
    by_contra hlt
    push Not at hlt
    have hle : p ≤ M₀ := hM₀ ⟨hpp, hlt⟩
    omega
  -- Compare Dirichlet's simple-pole lower bound `(q.totient)⁻¹ / (x - 1) - C₁`
  -- with our dyadic upper bound `(1 / (4 * q.totient)) / (1 - 2 ^ (-(x - 1))) + C₂` as `x → 1⁺`!
  open ArithmeticFunction in
  obtain ⟨C₁, hC₁⟩ := vonMangoldt.LSeries_residueClass_lower_bound ha
  have hnonp := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  let C_np : ℝ := ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / n
  let C_init : ℝ := ∑ n ∈ range (2 ^ K₁ + 1), ArithmeticFunction.vonMangoldt.residueClass a n
  have hupper : ∀ x ∈ Set.Ioc (1 : ℝ) 2,
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x ≤
        C_init + C_np + ((4 * (q.totient : ℝ))⁻¹) / (1 - (2 : ℝ) ^ (-(x - 1))) := by
    intro x hx
    have h1x : 1 < x := hx.1
    set f : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x
    have hf_nn : ∀ n, 0 ≤ f n := fun n =>
      div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity)
    have hr_pos : 0 < (2 : ℝ) ^ (-(x - 1)) := by positivity
    have hr_lt1 : (2 : ℝ) ^ (-(x - 1)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hfin_le : ∀ N : ℕ, ∑ n ∈ range N, f n ≤
        C_init + C_np + ((4 * (q.totient : ℝ))⁻¹) / (1 - (2 : ℝ) ^ (-(x - 1))) := by
      intro N
      -- Split `range N` into `≤ 2 ^ K₁`, non-primes `> 2 ^ K₁`, and primes in `Ioc (2^k) (2^(k+1))` for `K₁ ≤ k < K₁ + N`.
      have h1 : ∑ n ∈ (range N).filter (· ≤ 2 ^ K₁), f n ≤ C_init := by
        calc _ ≤ ∑ n ∈ (range N).filter (· ≤ 2 ^ K₁),
                ArithmeticFunction.vonMangoldt.residueClass a n := sum_le_sum fun n _ => by
              rcases n.eq_zero_or_pos with rfl | hn
              · simp [f]
              · exact div_le_self (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)
                  (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
          _ ≤ C_init := sum_le_sum_of_subset_of_nonneg
              (fun n hn => mem_range.mpr (by have := (mem_filter.mp hn).2; omega))
              fun n _ _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
      have h2 : ∑ n ∈ (range N).filter (fun n => 2 ^ K₁ < n ∧ ¬n.Prime), f n ≤ C_np := by
        let gnp : ℕ → ℝ := fun n =>
          (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / n
        calc _ ≤ ∑ n ∈ (range N).filter (fun n => 2 ^ K₁ < n ∧ ¬n.Prime), gnp n :=
              sum_le_sum fun n hn => by
                obtain ⟨_, hgt, hnp⟩ := mem_filter.mp hn
                have hn1 : 1 ≤ n := by omega
                simp only [f, gnp, hnp, ↓reduceIte]
                refine div_le_div_of_nonneg_left
                  (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity) ?_
                conv_lhs => rw [← Real.rpow_one (n : ℝ)]
                exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) h1x.le
          _ ≤ C_np := hnonp.sum_le_tsum _ fun n _ =>
              div_nonneg (by split_ifs; exacts [le_rfl,
                ArithmeticFunction.vonMangoldt.residueClass_nonneg a n]) (Nat.cast_nonneg n)
      have h3 : ∑ n ∈ (range N).filter (fun n => 2 ^ K₁ < n ∧ n.Prime), f n ≤
          ((4 * (q.totient : ℝ))⁻¹) / (1 - (2 : ℝ) ^ (-(x - 1))) := by
        let Pset := (range N).filter (fun n => 2 ^ K₁ < n ∧ n.Prime)
        -- Every `p ∈ Pset` with `(p : ZMod q) = a` lies in `Bad k` for a unique `k ∈ Ico K₁ (K₁ + N)`.
        have hdyad_k : ∀ k : ℕ, K₁ ≤ k →
            ∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun p : ℕ => p.Prime), f p ≤
              (4 * (q.totient : ℝ))⁻¹ * ((2 : ℝ) ^ (-(x - 1))) ^ k := by
          intro k hk
          let Bk := (Ioc (2 ^ k) (2 ^ (k + 1))).filter
            (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a ∧ 2 * p ≤ a381466 (2 * p))
          have hsupp : ∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun p : ℕ => p.Prime), f p =
              ∑ p ∈ Bk, f p := by
            symm
            refine sum_subset (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩)
              fun p hp hnot => ?_
            obtain ⟨hIoc, hpp⟩ := mem_filter.mp hp
            by_cases hpa : (p : ZMod q) = a
            · exfalso; apply hnot
              have hgt : 2 ^ K₁ < p := lt_of_le_of_lt (Nat.pow_le_pow_right two_pos hk)
                (mem_Ioc.mp hIoc).1
              exact mem_filter.mpr ⟨hIoc, hpp, hpa, hall_bad p hgt hpp hpa⟩
            · simp [f, ArithmeticFunction.vonMangoldt.residueClass, hpa]
          have hterm_le : ∀ p ∈ Bk, f p ≤
              Real.log ((2 : ℝ) ^ (k + 1)) * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (-(x - 1))) ^ k := by
            intro p hp
            obtain ⟨hIoc, hpp, hpa, _⟩ := mem_filter.mp hp
            rw [mem_Ioc] at hIoc
            have hrc : ArithmeticFunction.vonMangoldt.residueClass a p = Real.log p := by
              simp [ArithmeticFunction.vonMangoldt.residueClass, hpa,
                ArithmeticFunction.vonMangoldt_apply_prime hpp]
            have hlog_le : Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
              Real.log_le_log (Nat.cast_pos.mpr hpp.pos) (by exact_mod_cast hIoc.2)
            have hpow_ge : ((2 : ℝ) ^ k) ^ x ≤ (p : ℝ) ^ x :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hIoc.1.le) (by linarith)
            have hpow_id : (((2 : ℝ) ^ k) ^ x)⁻¹ =
                ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (-(x - 1))) ^ k := by
              have e1 : (((2 : ℝ) ^ k) ^ x)⁻¹ = (2 : ℝ) ^ (-(k : ℝ) * x) := by
                rw [← Real.rpow_neg (by positivity), ← Real.rpow_natCast (2 : ℝ),
                  ← Real.rpow_mul (by norm_num)]; congr 1; ring
              have e2 : ((2 : ℝ) ^ k)⁻¹ = (2 : ℝ) ^ (-(k : ℝ)) := by
                rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num)]
              have e3 : ((2 : ℝ) ^ (-(x - 1))) ^ k = (2 : ℝ) ^ (-(x - 1) * (k : ℝ)) := by
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(x - 1))), ← Real.rpow_mul (by norm_num)]
              rw [e1, e2, e3, ← Real.rpow_add (by norm_num)]; congr 1; ring
            rw [show f p = ArithmeticFunction.vonMangoldt.residueClass a p / (p : ℝ) ^ x from rfl,
              hrc, div_eq_mul_inv, mul_assoc, ← hpow_id]
            exact mul_le_mul hlog_le
              (inv_anti₀ (by positivity) hpow_ge) (by positivity)
              (Real.log_nonneg (by exact_mod_cast (Nat.one_le_pow (k + 1) 2 two_pos)))
          have hlog_pos : 0 < Real.log ((2 : ℝ) ^ (k + 1)) :=
            Real.log_pos (by exact_mod_cast (Nat.one_lt_pow (by omega) one_lt_two))
          have hqt_pos : (0 : ℝ) < q.totient :=
            Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
          rw [hsupp]
          calc ∑ p ∈ Bk, f p
              ≤ ∑ _p ∈ Bk, Real.log ((2 : ℝ) ^ (k + 1)) * ((2 : ℝ) ^ k)⁻¹ *
                  ((2 : ℝ) ^ (-(x - 1))) ^ k := sum_le_sum hterm_le
            _ = (Bk.card : ℝ) * (Real.log ((2 : ℝ) ^ (k + 1)) * ((2 : ℝ) ^ k)⁻¹ *
                  ((2 : ℝ) ^ (-(x - 1))) ^ k) := by simp [nsmul_eq_mul]
            _ ≤ ((1 / 4 : ℝ) * (2 : ℝ) ^ k / ((q.totient : ℝ) * Real.log ((2 : ℝ) ^ (k + 1)))) *
                  (Real.log ((2 : ℝ) ^ (k + 1)) * ((2 : ℝ) ^ k)⁻¹ *
                    ((2 : ℝ) ^ (-(x - 1))) ^ k) :=
                mul_le_mul_of_nonneg_right (hdyad k (hK₀_le.trans hk)) (by positivity)
            _ = (4 * (q.totient : ℝ))⁻¹ * ((2 : ℝ) ^ (-(x - 1))) ^ k := by
                have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
                field_simp [hqt_pos.ne', hlog_pos.ne', h2k]
        have hPsub : Pset ⊆ (Ico K₁ (K₁ + N)).biUnion
            (fun k => (Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun p : ℕ => p.Prime)) := by
          intro p hp
          obtain ⟨hpN, hgt, hpp⟩ := mem_filter.mp hp
          rw [mem_range] at hpN
          let k := Nat.log 2 (p - 1)
          have hk_le : 2 ^ k ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
          have hk_gt : p - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two (p - 1)
          have hK1_le : K₁ ≤ k := by
            by_contra hlt
            have : 2 ^ (k + 1) ≤ 2 ^ K₁ := Nat.pow_le_pow_right two_pos (by omega)
            omega
          have hk_ub : k < K₁ + N := by
            have : k < 2 ^ k := Nat.lt_pow_self one_lt_two
            omega
          exact mem_biUnion.mpr ⟨k, mem_Ico.mpr ⟨hK1_le, hk_ub⟩,
            mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hpp⟩⟩
        calc ∑ p ∈ Pset, f p
            ≤ ∑ p ∈ (Ico K₁ (K₁ + N)).biUnion
                (fun k => (Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun p : ℕ => p.Prime)), f p :=
              sum_le_sum_of_subset_of_nonneg hPsub fun p _ _ => hf_nn p
          _ ≤ ∑ k ∈ Ico K₁ (K₁ + N),
                ∑ p ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun p : ℕ => p.Prime), f p := by
              have hbu_sum : ∀ (I : Finset ℕ) (G : ℕ → Finset ℕ),
                  ∑ p ∈ I.biUnion G, f p ≤ ∑ k ∈ I, ∑ p ∈ G k, f p := by
                intro I G; classical
                induction I using Finset.induction_on with
                | empty => simp
                | @insert k I hk ih =>
                  rw [biUnion_insert, sum_insert hk]
                  have hun : ∑ p ∈ G k ∪ I.biUnion G, f p ≤
                      ∑ p ∈ G k, f p + ∑ p ∈ I.biUnion G, f p := by
                    have h := sum_union_inter (s₁ := G k) (s₂ := I.biUnion G) (f := f)
                    have hnn : 0 ≤ ∑ p ∈ G k ∩ I.biUnion G, f p :=
                      sum_nonneg fun p _ => hf_nn p
                    linarith
                  linarith
              exact hbu_sum _ _
          _ ≤ ∑ k ∈ Ico K₁ (K₁ + N),
                (4 * (q.totient : ℝ))⁻¹ * ((2 : ℝ) ^ (-(x - 1))) ^ k :=
              sum_le_sum fun k hk => hdyad_k k (mem_Ico.mp hk).1
          _ ≤ ∑ k ∈ range (K₁ + N),
                (4 * (q.totient : ℝ))⁻¹ * ((2 : ℝ) ^ (-(x - 1))) ^ k :=
              sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
                fun _ _ _ => by positivity
          _ = (4 * (q.totient : ℝ))⁻¹ * ∑ k ∈ range (K₁ + N), ((2 : ℝ) ^ (-(x - 1))) ^ k := by
              rw [← mul_sum]
          _ ≤ (4 * (q.totient : ℝ))⁻¹ * (1 - (2 : ℝ) ^ (-(x - 1)))⁻¹ := by
              exact mul_le_mul_of_nonneg_left (geom_sum_le_inv hr_pos.le hr_lt1 (K₁ + N))
                (by positivity)
          _ = _ := by rw [div_eq_mul_inv]
      -- Partition `range N` into the three pieces!
      have hpart : ∑ n ∈ range N, f n =
          (∑ n ∈ (range N).filter (· ≤ 2 ^ K₁), f n) +
          (∑ n ∈ (range N).filter (fun n => 2 ^ K₁ < n ∧ ¬n.Prime), f n) +
          (∑ n ∈ (range N).filter (fun n => 2 ^ K₁ < n ∧ n.Prime), f n) := by
        rw [← sum_filter_add_sum_filter_not (range N) (· ≤ 2 ^ K₁)]
        have hrest : (range N).filter (fun n => ¬n ≤ 2 ^ K₁) =
            (range N).filter (fun n => 2 ^ K₁ < n) :=
          filter_congr fun n _ => not_le
        rw [hrest, ← sum_filter_add_sum_filter_not ((range N).filter (fun n => 2 ^ K₁ < n)) Nat.Prime]
        simp only [filter_filter]; ring
      linarith
    have hsum : Summable f :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt
        ((ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt
          (by exact_mod_cast h1x))
    exact hsum.tsum_le_of_sum_range_le hfin_le
  -- Bound `1 / (1 - 2 ^ (-(x - 1))) ≤ 2 / (x - 1)` for small `x - 1 > 0`!
  -- Using `exp (-u) ≤ 1 / (1 + u)`: `1 - 2 ^ (-t) = 1 - exp (-t * log 2) ≥ t * log 2 / (1 + t * log 2) ≥ t / 2`
  -- for `0 < t ≤ (2 * log 2 - 1) / log 2` (note `log 2 > 0.69 > 0.6` so `2 * log 2 - 1 > 0.38`)!
  have hlog2 : (3 / 5 : ℝ) < Real.log 2 := by
    have hlt2 : Real.exp (3 / 5 : ℝ) < 2 := by
      have hm15 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
      have hm35 : (64 / 125 : ℝ) ≤ Real.exp (-(3 / 5 : ℝ)) := by
        calc (64 / 125 : ℝ) = (4 / 5 : ℝ) ^ 3 := by norm_num
          _ ≤ (Real.exp (-(1 / 5 : ℝ))) ^ 3 := pow_le_pow_left₀ (by norm_num) hm15 3
          _ = Real.exp (-(3 / 5 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
      have hprod : Real.exp (3 / 5 : ℝ) * Real.exp (-(3 / 5 : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hexp_pos : 0 < Real.exp (3 / 5 : ℝ) := Real.exp_pos _
      nlinarith
    calc (3 / 5 : ℝ) = Real.log (Real.exp (3 / 5 : ℝ)) := (Real.log_exp _).symm
      _ < Real.log 2 := Real.log_lt_log (Real.exp_pos _) hlt2
  have hgeom_ub : ∀ x : ℝ, 1 < x → x ≤ 1 + 1 / (5 * Real.log 2) →
      (1 - (2 : ℝ) ^ (-(x - 1)))⁻¹ ≤ 2 / (x - 1) := by
    intro x hx1 hx2
    set t := x - 1
    have ht_pos : 0 < t := by linarith
    have htl : t * Real.log 2 ≤ 1 / 5 := by
      have : 0 < Real.log 2 := by linarith
      have h1 := mul_le_mul_of_nonneg_right (show t ≤ 1 / (5 * Real.log 2) by linarith) this.le
      have h2 : 1 / (5 * Real.log 2) * Real.log 2 = 1 / 5 := by field_simp [this.ne']
      linarith
    have hexp_le : (2 : ℝ) ^ (-t) ≤ (1 + t * Real.log 2)⁻¹ := by
      rw [Real.rpow_def_of_pos two_pos, show Real.log 2 * -t = -(t * Real.log 2) by ring,
        Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (t * Real.log 2)])
    have h1sub : t / 2 ≤ 1 - (2 : ℝ) ^ (-t) := by
      have hden : 0 < 1 + t * Real.log 2 := by positivity
      have h1 : 1 - (1 + t * Real.log 2)⁻¹ = t * Real.log 2 / (1 + t * Real.log 2) := by
        field_simp [hden.ne']; ring
      have h2 : t / 2 ≤ t * Real.log 2 / (1 + t * Real.log 2) := by
        rw [div_le_div_iff₀ two_pos hden]; nlinarith
      linarith
    rw [show 2 / t = (t / 2)⁻¹ by field_simp [ht_pos.ne']]
    exact inv_anti₀ (by positivity) h1sub
  -- Pick `x ∈ (1, 2]` close enough to `1` to force `(1 / (2 * q.totient)) / (x - 1) ≤ C_init + C_np + C₁`!
  let Ctot : ℝ := max 1 (C_init + C_np + C₁)
  have hCtot : 0 < Ctot := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hqt_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  let t0 : ℝ := min (1 / 2) (min (1 / (5 * Real.log 2)) ((4 * (q.totient : ℝ) * Ctot)⁻¹))
  have ht0_pos : 0 < t0 := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hx_mem : 1 + t0 ∈ Set.Ioc (1 : ℝ) 2 :=
    ⟨by linarith, by have := min_le_left (1 / 2) (min (1 / (5 * Real.log 2)) ((4 * (q.totient : ℝ) * Ctot)⁻¹)); linarith⟩
  have hlow := hC₁ hx_mem
  have hup := hupper (1 + t0) hx_mem
  have hg := hgeom_ub (1 + t0) hx_mem.1 (by
    have : t0 ≤ 1 / (5 * Real.log 2) :=
      (min_le_right _ _).trans (min_le_left _ _)
    linarith)
  have hcomb : (q.totient : ℝ)⁻¹ / t0 - C₁ ≤
      C_init + C_np + (4 * (q.totient : ℝ))⁻¹ * (2 / t0) := by
    have hsub : 1 + t0 - 1 = t0 := by ring
    rw [hsub] at hlow hup hg
    have : (4 * (q.totient : ℝ))⁻¹ / (1 - (2 : ℝ) ^ (-t0)) ≤
        (4 * (q.totient : ℝ))⁻¹ * (2 / t0) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hg (by positivity)
    linarith
  have hhalf : (2 * (q.totient : ℝ))⁻¹ / t0 ≤ Ctot := by
    have hC_le : C_init + C_np + C₁ ≤ Ctot := le_max_right _ _
    have hdiff : (q.totient : ℝ)⁻¹ / t0 - (4 * (q.totient : ℝ))⁻¹ * (2 / t0) =
        (2 * (q.totient : ℝ))⁻¹ / t0 := by
      field_simp [hqt_pos.ne', ht0_pos.ne']; ring
    linarith
  have ht0_ub : t0 ≤ (4 * (q.totient : ℝ) * Ctot)⁻¹ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hmul : (2 * (q.totient : ℝ))⁻¹ ≤ Ctot * t0 := (div_le_iff₀ ht0_pos).mp hhalf
  have hmul2 : Ctot * t0 ≤ (4 * (q.totient : ℝ))⁻¹ :=
    calc Ctot * t0 ≤ Ctot * (4 * (q.totient : ℝ) * Ctot)⁻¹ :=
          mul_le_mul_of_nonneg_left ht0_ub hCtot.le
      _ = (4 * (q.totient : ℝ))⁻¹ := by field_simp [hCtot.ne', hqt_pos.ne']
  have hcontra : (2 * (q.totient : ℝ))⁻¹ ≤ (4 * (q.totient : ℝ))⁻¹ := hmul.trans hmul2
  rw [inv_le_inv₀ (by positivity) (by positivity)] at hcontra
  linarith

end OEISA396081

theorem OMA.solution : type_of% @OMA.S_oeis_a396081.main :=
  OEISA396081.infinite_good_primes
