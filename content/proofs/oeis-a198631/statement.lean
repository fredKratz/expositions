import Mathlib

/-!
# A198631: Numerators of the rational sequence with e.g.f. 1/(1+exp(-x)).

Source: https://oeis.org/A198631
Credit: @marcusbuffett

Conjecture of Werner Schulte, Feb 16 2024 (FORMULA section of the entry):
r(n) = Sum_{k=0..n} A001147(k) * A039755(n, k) * (-1)^k / (k+1) where
r(n) = a(n) / A006519(n+1) = (n!) * ([x^n] (2 / (1 + exp(-x)))), for n >= 0.

Formalization notes:
* r(n) is taken from its e.g.f. description: r(n) = n! * [x^n] (2 / (1 + exp(-x))), computed in
  the ring of formal power series over ℚ. Here exp(-x) is `rescale (-1) (exp ℚ)` and the
  quotient is multiplication by the power series inverse of 1 + exp(-x), whose constant
  coefficient is 2. The middle expression a(n) / A006519(n+1) is the entry's other description
  of the same number r(n) and is not part of what is stated.
* A001147(k) = (2k-1)!! (double factorial of odd numbers, with A001147(0) = 1). It is written
  `Nat.doubleFactorial (2 * k - 1)`; for k = 0 the natural-number subtraction gives 0!! = 1.
* A039755 (B-analogs of Stirling numbers of the second kind) is given by the recurrence of
  the entry: T(n, k) = T(n-1, k-1) + (2k+1) T(n-1, k), with T(0, 0) = 1, T(0, k) = 0 for k > 0
  and T(n, -1) = 0. Its rows begin 1; 1, 1; 1, 4, 1; 1, 13, 9, 1; 1, 40, 58, 16, 1, as in the
  entry.
* The sum and the division by k + 1 are computed in ℚ.
-/

namespace OMA.S_oeis_a198631

open PowerSeries

/-- r(n) = n! * [x^n] (2 / (1 + exp(-x))). -/
noncomputable def r (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * coeff n ((2 : PowerSeries ℚ) * (1 + rescale (-1 : ℚ) (exp ℚ))⁻¹)

/-- The triangle A039755: T(n, k) = T(n-1, k-1) + (2k+1) T(n-1, k), T(0, k) = [k = 0]. -/
def T : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => T n 0
  | n + 1, k + 1 => T n k + (2 * (k + 1) + 1) * T n (k + 1)

/-- Schulte's conjecture on A198631: r(n) = Sum_{k=0..n} A001147(k) * A039755(n, k) *
(-1)^k / (k+1) for every n ≥ 0. -/
theorem main : ∀ n : ℕ,
    r n = ∑ k ∈ Finset.range (n + 1),
      ((Nat.doubleFactorial (2 * k - 1) : ℚ) * (T n k : ℚ) * (-1) ^ k / ((k : ℚ) + 1)) := by
  sorry

end OMA.S_oeis_a198631
