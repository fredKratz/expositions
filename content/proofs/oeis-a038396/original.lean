import OMAStatements.S_oeis_a038396
import Mathlib

/-!
# A038396 is never a perfect power

Every term `a n` with `n ≥ 1` is congruent to `2` modulo `4`, while a perfect
power `m ^ k` with `k ≥ 2` is either odd or divisible by `4`.
-/

namespace OMA.A038396Proof

open OMA.S_oeis_a038396

theorem a_succ_succ (n : ℕ) :
    a (n + 2) = 2 * (n + 1 + 1) * 10 ^ (Nat.digits 10 (a (n + 1))).length + a (n + 1) := by
  rw [a]
  intro h
  omega

theorem a_mod (n : ℕ) : a (n + 1) % 4 = 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [a_succ_succ]
    have hL : (Nat.digits 10 (a (n + 1))).length ≠ 0 := by
      rw [ne_eq, List.length_eq_zero_iff, Nat.digits_eq_nil_iff_eq_zero]
      omega
    obtain ⟨L, hLe⟩ := Nat.exists_eq_succ_of_ne_zero hL
    rw [hLe, pow_succ]
    have : 2 * (n + 1 + 1) * (10 ^ L * 10) = 4 * ((n + 1 + 1) * 10 ^ L * 5) := by ring
    rw [this]
    omega

theorem pow_mod_ne (m k : ℕ) (hk : 1 < k) : m ^ k % 4 ≠ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rcases Nat.even_or_odd m with ⟨c, rfl⟩ | hodd
  · have : (c + c) ^ (j + 2) = 4 * (c * c * (c + c) ^ j) := by ring
    rw [this]; omega
  · have h := Nat.odd_iff.mp (hodd.pow (n := j + 2))
    omega

end OMA.A038396Proof

open OMA.A038396Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a038396.main := by
  intro n hn
  rintro ⟨m, k, _, hk, h⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h1 := a_mod j
  rw [h] at h1
  exact pow_mod_ne m k hk h1

