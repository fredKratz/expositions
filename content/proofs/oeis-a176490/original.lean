import OMAStatements.S_oeis_a176490
import Mathlib

namespace OMA.A176490proof

open OMA.S_oeis_a176490

lemma E_zero (n : ℕ) : A008292 n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [A008292, if_pos (Or.inl rfl)]

lemma E_over (n k : ℕ) (h : n < k) : A008292 n k = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [A008292, if_pos (Or.inr h)]

lemma E_step (n k : ℕ) (hk : k < n + 2) : A008292 (n + 2) (k + 1) =
    (k + 1) * A008292 (n + 1) (k + 1) + (n + 2 - k) * A008292 (n + 1) k := by
  rw [A008292, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel,
    show n + 1 + 1 - (k + 1) + 1 = n + 2 - k by omega]

lemma RE (n : ℕ) : ∑ k ∈ Finset.range (n + 1), A008292 (n + 1) (k + 1) = (n + 1).factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_congr rfl fun k hk => E_step n k (Finset.mem_range.mp hk),
      Finset.sum_add_distrib, Finset.sum_range_succ (fun k => (k + 1) * A008292 (n + 1) (k + 1)),
      Finset.sum_range_succ' (fun k => (n + 2 - k) * A008292 (n + 1) k),
      E_over (n + 1) (n + 1 + 1) (by omega), E_zero, mul_zero, mul_zero, add_zero, add_zero,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun k hk => (show (k + 1) * A008292 (n + 1) (k + 1) +
        (n + 2 - (k + 1)) * A008292 (n + 1) (k + 1) = (n + 2) * A008292 (n + 1) (k + 1) by
      rw [← add_mul]; congr 1; have := Finset.mem_range.mp hk; omega),
      ← Finset.mul_sum, ih, Nat.factorial_succ (n + 1)]

lemma B_zero (n : ℕ) : A060187 n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [A060187, if_pos (Or.inl rfl)]

lemma B_over (n k : ℕ) (h : n < k) : A060187 n k = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [A060187, if_pos (Or.inr h)]

lemma B_one (n : ℕ) : A060187 (n + 1) 1 = 1 := by
  rw [A060187, if_neg (by omega), if_pos (Or.inl rfl)]

lemma B_diag (n : ℕ) : A060187 (n + 1) (n + 1) = 1 := by
  rw [A060187, if_neg (by omega), if_pos (Or.inr rfl)]

lemma B_step (n k : ℕ) (hk : k < n + 2) : A060187 (n + 2) (k + 1) =
    (2 * n + 3 - 2 * k) * A060187 (n + 1) k + (2 * k + 1) * A060187 (n + 1) (k + 1) := by
  rw [A060187, if_neg (by omega)]
  split_ifs with h
  · rcases h with h | h
    · obtain rfl : k = 0 := by omega
      rw [B_zero, B_one]; simp
    · obtain rfl : k = n + 1 := by omega
      rw [B_diag, B_over (n + 1) (n + 1 + 1) (by omega)]; omega
  · rw [Nat.add_sub_cancel, show 2 * (n + 1 + 1) - 2 * (k + 1) + 1 = 2 * n + 3 - 2 * k by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

lemma RB (n : ℕ) : ∑ k ∈ Finset.range (n + 1), A060187 (n + 1) (k + 1) = 2 ^ n * n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_congr rfl fun k hk => B_step n k (Finset.mem_range.mp hk),
      Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ (fun k => (2 * k + 1) * _),
      B_over (n + 1) (n + 1 + 1) (by omega), B_zero, mul_zero, mul_zero, add_zero, add_zero,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl fun k hk => (show (2 * n + 3 - 2 * (k + 1)) * A060187 (n + 1) (k + 1) +
        (2 * k + 1) * A060187 (n + 1) (k + 1) = (2 * n + 2) * A060187 (n + 1) (k + 1) by
      rw [← add_mul]; congr 1; have := Finset.mem_range.mp hk; omega),
      ← Finset.mul_sum, ih, Nat.factorial_succ, pow_succ]
    ring

lemma s_eq (n : ℕ) : s n = ((n + 1).factorial : ℤ) + 2 ^ n * n.factorial - (n + 1) := by
  unfold s T
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, RE, RB]
  simp

theorem a176490 : type_of% @OMA.S_oeis_a176490.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega,
    show m + 5 - 5 = m by omega]
  simp only [s_eq, Nat.factorial_succ, pow_succ]
  push_cast
  ring

end OMA.A176490proof

theorem OMA.solution : type_of% @OMA.S_oeis_a176490.main := OMA.A176490proof.a176490
