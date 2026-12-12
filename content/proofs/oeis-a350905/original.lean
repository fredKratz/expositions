import OMAStatements.S_oeis_a350905
import Mathlib

/-! Disproof at the composite `k = (3 ^ m + 1) / 2`, `m = 1064655718296975200` (found by
@minilozio). The one numerical input is `3 ^ m = 1` modulo `4 * m * (m - 1)`.

Write `3 ^ m = 2 * L + 1` and `3 ^ (m - 1) = 2 * w + 1`, so `k = L + 1` and `k - 2 = 3 * w`.
Then `4 * (L + 1) * L = 3 ^ (2 * m) - 1` and `2 * w = 3 ^ (m - 1) - 1` both divide `3 ^ L - 1`,
because `2 * m` and `m - 1` divide `L`; as `w` is coprime to `(L + 1) * L`, the product
`6 * choose k 3 = k * (k - 1) * (k - 2)` divides `3 ^ k - 3`. -/

namespace OMA.D350905

theorem six (n : ℕ) : 6 * (n + 2).choose 3 = (n + 2) * (n + 1) * n := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  linarith

/-- If `6 * c` divides `n` then `c` divides `choose n 2` and `choose (n + 1) 3`. -/
theorem ch (c j : ℕ) : ∀ n, n = 6 * c * j → c ∣ n.choose 2 ∧ c ∣ (n + 1).choose 3
  | 0, _ => ⟨by simp, by simp [Nat.choose]⟩
  | s + 1, h => by
    have h2 := Nat.add_one_mul_choose_eq s 1
    rw [Nat.choose_one_right] at h2
    exact ⟨⟨3 * j * s, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by
      rw [mul_comm, ← h2, h]; ring)⟩, ⟨(s + 2) * j * s,
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 6) ((six s).trans (by rw [h]; ring))⟩⟩

theorem key (H : type_of% @OMA.S_oeis_a350905.main) (m t M : ℕ) (ht : 0 < t) (hm : m = 5 * t)
    (hM : M = 4 * m * (m - 1)) (h : (3 : ZMod M) ^ m = 1) : False := by
  have h1 (n : ℕ) : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff (3 ^ m - 1) M).1 (by
    rw [Nat.cast_sub (h1 m)]; push_cast; rw [h, sub_self])
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * m * (m - 1) * c := ⟨_, rfl⟩
  have haL : 3 ^ m = 2 * L + 1 := by
    have := h1 m
    rw [hM] at hc
    rw [hL]
    linarith [Nat.sub_add_cancel this]
  obtain ⟨w, hw⟩ := Odd.pow (n := m - 1) (by decide : Odd 3)
  obtain ⟨v, hv⟩ := Odd.pow (n := t) (by decide : Odd 3)
  have hp : 3 ^ m = 3 ^ (m - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hLw : L = 3 * w + 1 := by omega
  have d1 : (L + 1) * L ∣ 3 ^ L - 1 := by
    have := Nat.pow_sub_one_dvd_pow_sub_one (x := 3) (m := 2 * m) (k := L)
      ⟨(m - 1) * c, by rw [hL]; ring⟩
    rw [mul_comm 2 m, pow_mul, haL, show (2 * L + 1) ^ 2 - 1 = 4 * ((L + 1) * L) from
        Nat.sub_eq_of_eq_add (by ring)] at this
    exact (Dvd.intro_left 4 rfl).trans this
  have d2 : w ∣ 3 ^ L - 1 := by
    have := Nat.pow_sub_one_dvd_pow_sub_one (x := 3) (m := m - 1) (k := L)
      ⟨2 * m * c, by rw [hL]; ring⟩
    rw [hw, Nat.add_sub_cancel] at this
    exact (Dvd.intro_left 2 rfl).trans this
  have hodd : Odd w := ⟨w / 2, by rw [hL] at hLw; have := Nat.mul_assoc 2 (m * (m - 1)) c; grind⟩
  have cLw : Nat.Coprime L w := by
    rw [hLw, add_comm]
    exact (Nat.coprime_add_mul_right_left 1 w 3).mpr (Nat.coprime_one_left w)
  have cKw : Nat.Coprime (L + 1) w := by
    rw [show L + 1 = 2 + 3 * w by omega]
    exact (Nat.coprime_add_mul_right_left 2 w 3).mpr (Nat.coprime_two_left.mpr hodd)
  obtain ⟨j, hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (cKw.mul_left cLw) d1 d2
  have h6 := six (3 * w)
  rw [← show L + 1 = 3 * w + 2 by omega, ← hLw] at h6
  have hX : 3 ^ (L + 1) - 3 = 6 * (L + 1).choose 3 * j := by
    have := h1 L
    rw [pow_succ, h6]
    linarith [Nat.sub_add_cancel this, Nat.sub_add_cancel (show 3 ≤ 3 ^ L * 3 by omega)]
  have hc2 := ch _ _ _ hX
  rw [show 3 ^ (L + 1) - 3 + 1 = 3 ^ (L + 1) - 2 by have := h1 L; rw [pow_succ]; omega] at hc2
  have hd : v + 1 ∣ L + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow (3 ^ t) 1 (by decide : Odd 5)
    rw [← pow_mul, mul_comm, ← hm, one_pow, haL, hv] at this
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).1 (by
      rw [show 2 * (v + 1) = 2 * v + 1 + 1 by ring, show 2 * (L + 1) = 2 * L + 1 + 1 by ring]
      exact this)
  have h3t : 3 ^ 1 ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht
  have hlt : 3 ^ t < 3 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega)
    (H (L + 1) (by omega) hc2.1 hc2.2)

end OMA.D350905

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a350905.main) := fun H =>
  OMA.D350905.key H 1064655718296975200 212931143659395040
    4533967194009792850367703004472259200 (by norm_num) (by norm_num) (by norm_num)
    (by reduce_mod_char)
