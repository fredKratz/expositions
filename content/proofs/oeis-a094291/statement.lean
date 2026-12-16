import Mathlib

/-!
# A094291: a(n) = maximal value of C(i, j) * C(n-j, n-i) for 0 <= j <= i <= n.

Source: https://oeis.org/A094291
Credit: @Squee451

Data (offset 1): 1, 2, 4, 9, 18, 40, 100, 225, 525, 1225, 3136, 7056, 17640, 44100, 108900, ...

Conjecture (M. F. Hasler, Sep 02 2026, in the entry's comments): "I conjecture that the maximum
value is always reached for i = n-k where k=j or k=j+1, cf. FORMULA."

This statement is that sentence: for every n >= 1 there are j and k with k = j or k = j+1 such
that the pair (i, j) = (n-k, j) is admissible (j <= n-k, i.e. j + k <= n) and
C(n-k, j) * C(n-j, k) equals the maximum a(n). (For example a(5) = 18 = C(3,1) * C(4,2) with
j = 1, k = 2, and a(4) = 9 = C(3,1) * C(3,1) with j = k = 1.)
"Reached" is read as "attained at such a pair", not as "attained only at such pairs".
The entry's formula section contains a stronger conjecture of the same author (bounds on j(n) and
a rule for when j and k increase) and a conjectured limit; they are not part of this statement.
-/

namespace OMA.S_oeis_a094291

/-- The product `C(i, j) * C(n-j, n-i)`. -/
def value (n i j : ℕ) : ℕ := i.choose j * (n - j).choose (n - i)

/-- `a(n)`: the maximum of `value n i j` over `0 ≤ j ≤ i ≤ n`. -/
def a (n : ℕ) : ℕ :=
  (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun p => p.2 ≤ p.1).sup
    fun p => value n p.1 p.2

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ j k : ℕ, (k = j ∨ k = j + 1) ∧ j + k ≤ n ∧ value n (n - k) j = a n := by
  sorry

end OMA.S_oeis_a094291
