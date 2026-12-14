import Mathlib

/-!
# A260310: a composite smaller member of a balanced pair is divisible by 6

Source: https://oeis.org/A260310
Credit: @marcusbuffett

A260310 lists pairs `(x, y)` with `A008472(x) + A008472(y) = A069359(x) + A069359(y)`, where
`A008472(n)` is the sum of the distinct primes dividing `n` and `A069359(n)` is the sum of
`n / p` over those primes. Following the sequence's program, a pair has `x < y`, the two prime
sums differ, and `A008472(y) ≠ A069359(y)`; the pair is written `x, y` (smaller member first).

Conjecture (Robert G. Wilson v, 2015): "when a(2n-1) is composite, it is congruent to 0 (mod 6)",
i.e. whenever the smaller member `x` of a pair is composite, `6 ∣ x`.
-/

namespace OMA.S_oeis_a260310

/-- A008472: the sum of the distinct prime divisors of `n`. -/
def S (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

/-- A069359: the sum of `n / p` over the distinct prime divisors `p` of `n`. -/
def T (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n / p

/-- A balanced pair of the sequence, smaller member first. -/
def IsPair (x y : ℕ) : Prop :=
  x < y ∧ S x + S y = T x + T y ∧ S x ≠ S y ∧ S y ≠ T y

theorem main : ∀ x y : ℕ, IsPair x y → 1 < x → ¬ Nat.Prime x → 6 ∣ x := by
  sorry

end OMA.S_oeis_a260310
