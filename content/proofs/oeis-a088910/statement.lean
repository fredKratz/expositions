import Mathlib

/-!
# OEIS A088910: representations of n as signed sums of squares of distinct primes

Source: https://oeis.org/A088910

Credit: @max-otc

The conjecture: every n ≥ 0 can be written as n = Sum_{i=1..k} e_i * p_i^2 with distinct primes p_i
and e_i in {1, -1}, using at most 5 terms. Equivalently, the minimal number of terms a(n) is ≤ 5 for all n ≥ 0.
Conventions: k ≥ 1 (the data has a(0) = 4, so the empty sum is not used); n ranges over all naturals (offset 0).
-/

namespace OMA.S_oeis_a088910

/-- `Rep n k` holds when `n` is a sum of `k` terms `e_i * p_i^2`, with `p_i` distinct primes and `e_i = ±1`. -/
def Rep (n k : ℕ) : Prop :=
  ∃ p : Fin k → ℕ, Function.Injective p ∧ (∀ i, (p i).Prime) ∧
    ∃ e : Fin k → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧
      ∑ i, e i * ((p i : ℤ) ^ 2) = (n : ℤ)

theorem main : ∀ n : ℕ, ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ Rep n k := by
  sorry

end OMA.S_oeis_a088910
