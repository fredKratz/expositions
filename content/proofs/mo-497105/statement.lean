import Mathlib

/-!
# Is gcd(2^n - 5, 3^n - 7) = 1 for all n?

Source: https://mathoverflow.net/questions/497105
Credit: @jarrettbranch

The question: *Is gcd(2^n - 5, 3^n - 7) = 1 for all n?* It notes: *If q is prime and
q | gcd(2^n - 5, 3^n - 7), then q > 10^5.*

Conventions:
* The numbers `2^n - 5` and `3^n - 7` are integers (negative for small `n`), and `Int.gcd` is the
  nonnegative gcd. For `n = 0` the gcd is `gcd(-4, -6) = 2`, so the question is read for positive
  integers `n`. `main` states the affirmative answer.
-/

namespace OMA.S_mo_497105

/-- The question of mo-497105, in the affirmative: `gcd(2^n - 5, 3^n - 7) = 1` for all `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → Int.gcd ((2 : ℤ) ^ n - 5) ((3 : ℤ) ^ n - 7) = 1 := by
  sorry

end OMA.S_mo_497105
