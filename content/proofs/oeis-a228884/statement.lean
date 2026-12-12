import Mathlib

/-!
# OEIS A228884: determinant of the gcd(i-j, n) matrix

Source: https://oeis.org/A228884
Credit: Sudharsan Rajendiran

A228884(n) is the determinant of the `n × n` matrix whose `(i, j)`-entry is `gcd(i - j, n)`
(indices `i, j = 1..n`; offset 0, with `a(0) = 1` the empty determinant). The OEIS entry states two
conjectures:
(i) for every `n ≥ 1`, `a(n)` is positive and divisible by `φ(n)^φ(n) * Sum_{d | n} φ(d) * n / d`,
where `φ` is Euler's totient function;
(ii) for any composite `n`, all prime divisors of `a(n)` are smaller than `n`.

Conventions: the matrix is indexed by `Fin n`, the entry for `i, j` is `Int.gcd (i - j) n` with the
indices shifted to `1..n` (the shift does not change `i - j`); `a(n)` is an integer determinant.
Conjecture (i) is stated for `n ≥ 1` (for `n = 0` the divisor sum is empty). Composite means
`1 < n` and `n` not prime.
-/

namespace OMA.S_oeis_a228884

/-- A228884(n): the determinant of the `n × n` matrix with `(i, j)`-entry `gcd(i - j, n)`. -/
def a (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin n =>
    ((Int.gcd (((i : ℕ) : ℤ) + 1 - (((j : ℕ) : ℤ) + 1)) n : ℕ) : ℤ))

/-- The conjectured divisor `φ(n)^φ(n) * Sum_{d | n} φ(d) * n / d`. -/
def b (n : ℕ) : ℕ :=
  Nat.totient n ^ Nat.totient n * ∑ d ∈ n.divisors, Nat.totient d * (n / d)

theorem main :
    (∀ n : ℕ, 1 ≤ n → 0 < a n ∧ (b n : ℤ) ∣ a n) ∧
      (∀ n : ℕ, 1 < n → ¬ n.Prime → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a n → p < n) := by
  sorry

end OMA.S_oeis_a228884
