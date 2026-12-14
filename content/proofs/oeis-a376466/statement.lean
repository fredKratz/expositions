import Mathlib

/-!
# A376466: a(n) = Sum_{k = 0..n} (-1)^(n+k)*binomial(n, k)*binomial(n+k, k)^2*A108625(n-1, k).

Source: https://oeis.org/A376466
Credit: @JeremyDevs

Formalizes the conjecture recorded in the COMMENTS section of OEIS A376466 (Peter Bala,
Sep 25 2024): the sequence of Apery numbers A005258 satisfies the pair of supercongruences
1) A005258(n*p^r) == A005258(n*p^(r-1)) (mod p^(3*r)) for all primes p >= 5 and all positive
integers n and r and 2) A005258(n*p^r - 1) == A005258(n*p^(r-1) - 1) (mod p^(3*r)) for all
primes p >= 5 and all positive integers n and r. We conjecture that the present sequence
satisfies the same pair of supercongruences.
Note: the conjecture as printed appears to be FALSE: the second supercongruence fails for
p = 5, n = 2, r = 1, since a(9) - a(1) = 18063466831218981 - 3 is congruent to 103, not 0,
modulo 5^3 = 125 (both terms are in the listed data). The theorem states the conjecture as
printed, so the expected resolution is a disproof.

Conventions:
* The sequence has offset 0, as in the OEIS; it is rendered through its name. A108625(n, k) is
  rendered through its FORMULA line T(n, k) = Sum_{i=0..k} C(n, i)^2 * C(n+k-i, k-i) (the
  square array of crystal ball numbers, read with row n and column k). Binomial coefficients
  are `Nat.choose`; the subtraction `n + k - i` is exact since i <= k.
* For n = 0 the index n - 1 is the natural number subtraction 0 - 1 = 0, which gives
  a(0) = T(0, 0) = 1, the listed value (only the k = 0 term occurs, and every reading of
  A108625(-1, 0) gives 1). The values are computed in `ℤ`, with the sign (-1)^(n+k); this
  reproduces the listed data 1, 3, 127, 9435, 866751, ...
* The conjecture is the conjunction of both supercongruences for the present sequence, for all
  primes p >= 5 and all integers n >= 1 and r >= 1, as congruences in `ℤ` (`Int.ModEq`). In the
  second one the indices n*p^r - 1 and n*p^(r-1) - 1 are natural number subtractions, exact
  since n*p^(r-1) >= 1.
-/

namespace OMA.S_oeis_a376466

/-- A108625(n, k) = Sum_{i=0..k} C(n, i)^2 * C(n+k-i, k-i). -/
def T (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), (n.choose i) ^ 2 * (n + k - i).choose (k - i)

/-- A376466(n). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ (n + k) * (n.choose k : ℤ) * ((n + k).choose k : ℤ) ^ 2 * (T (n - 1) k : ℤ)

/-- The conjectured pair of supercongruences. -/
theorem main :
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)]) ∧
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      a (n * p ^ r - 1) ≡ a (n * p ^ (r - 1) - 1) [ZMOD (p : ℤ) ^ (3 * r)]) := by
  sorry

end OMA.S_oeis_a376466
