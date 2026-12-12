import Mathlib

/-!
# A316679: The integer 907 and its infinite growing pattern (when iterating the rule explained in A316650 and hereunder, in the Comment section).

Source: https://oeis.org/A316679
Credit: @sobrien032

Eric Angelini and Jean-Marc Falcoz, July 2018. OEIS revision 15 gives offset `1,1`.
The first term is `a 1 = 907`, and each subsequent term applies the A316650 rule once.
The conjecture ranges over every positive integer seed. The rule uses ordinary
decimal digits and requires a positive digit sum, so zero and negative seeds
are outside its domain.

Divide the seed by its digit sum to get the Euclidean quotient and remainder.
Append the usual decimal representation of the remainder to the quotient, with
no padding and with one digit for a zero remainder, as in the Mathematica code.
For example, `907 = 16 * 56 + 11` gives `5611`, and `5611 = 13 * 431 + 8`
gives `4318`. Orbit indices count applications of the map from step zero.

The conjecture is:
"It is conjectured, when iterating the idea explained in A316650 ("Result when n is divided by the sum of its digits and the resulting integer is concatenated to the remainder"), that all integers will end either on a fixed point (the first ones are listed in A052224) or grow forever (like 907 or 1358)."

Reaching a fixed point means some iterate equals its successor. The A052224
reference gives examples of fixed points. We read "grow forever" as tending to
infinity, meaning eventually exceeding each bound. The 907 and 1358 examples
illustrate that branch and both have decreases in their initial terms. The entry's
description of the repeating zero-insertion pattern for 907 concerns that one orbit.
-/

namespace OMA.S_oeis_a316679

/-- The sum of the decimal digits. -/
def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- One A316650 step. A remainder of zero contributes one decimal digit. -/
def step (n : ℕ) : ℕ :=
  let q := n / digitSum n
  let r := n % digitSum n
  q * 10 ^ max 1 (Nat.digits 10 r).length + r

/-- The term after `k` applications of the rule, starting at `n`. -/
def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => step (orbit n k)

/-- The A316679 term at index `i`, for `i ≥ 1`. -/
def a (i : ℕ) : ℕ := orbit 907 (i - 1)

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃ k : ℕ, orbit n (k + 1) = orbit n k) ∨
    (∀ B : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B < orbit n k) := by
  sorry

end OMA.S_oeis_a316679
