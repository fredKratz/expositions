import OMAStatements.S_oeis_a092215

/-!
The binary reverse-and-add trajectory from 13290909795 contains twelve
palindromes within 48 steps. The initial value counts as step zero, as in
the OEIS convention used by the statement.

Source: https://oeis.org/A092215
Credit: @RiverMint78
-/

namespace A092215Witness

open OMA.S_oeis_a092215

def times : Finset ℕ := {0, 2, 18, 20, 22, 26, 28, 38, 40, 42, 46, 48}

theorem palindrome_at (t : ℕ) (ht : t ∈ times) : IsPalin2 (revAdd2^[t] 13290909795) := by
  simp only [times, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals unfold IsPalin2
  all_goals decide +kernel

end A092215Witness

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092215.main) := by
  intro h
  exact (by decide : ¬ A092215Witness.times.card ≤ 11)
    (h 13290909795 (by decide) A092215Witness.times A092215Witness.palindrome_at)
