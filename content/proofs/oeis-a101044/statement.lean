import Mathlib

/-!
# OEIS A101044: primes in order of first appearance in A020483

Source: https://oeis.org/A101044
Credit: Sudharsan Rajendiran

A020483(n) (n ≥ 0) is the least prime `p` such that `p + 2n` is also prime. A101044 lists the primes
in the order in which they first appear in A020483: 2, 3, 5, 7, 13, 19, 11, 31, ... The entry
conjectures that all primes are in this sequence, i.e. every prime occurs as a value of A020483.
We state this.

Conventions: `p` is a value of A020483 at `n` iff `p` is the least element of
`{q | q prime ∧ q + 2n prime}` (`IsLeast`); the prime `2` occurs at `n = 0`.
-/

namespace OMA.S_oeis_a101044

/-- `p` is A020483(n): the least prime `q` such that `q + 2n` is also prime. -/
def IsA020483 (n p : ℕ) : Prop :=
  IsLeast {q : ℕ | q.Prime ∧ (q + 2 * n).Prime} p

theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, IsA020483 n p := by
  sorry

end OMA.S_oeis_a101044
