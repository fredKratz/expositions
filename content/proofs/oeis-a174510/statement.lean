import Mathlib

/-!
# A174510: Continued fraction expansion for exp( Sum_{n>=1} 1/(n*A080040(n)) ), where A080040(n) = (1+sqrt(3))^n + (1-sqrt(3))^n.

Source: https://oeis.org/A174510
Credit: @VestigeClub

## The conjecture

OEIS A174510 (offset 0) lists the simple continued fraction
`exp(L) = [1; 1, 3, 1, 9, 13, 1, 37, 51, ...]` of the constant
`exp(L)`, `L = Sum_{n>=1} 1/(n*A080040(n))`.
Its FORMULA section states:

> a(3n-3) = 1, a(3n-2) = A080040(2n-1)/2^(n-1) - 1, a(3n-1) = A080040(2n)/2^n - 1, for n>=1 [conjecture].

## Definitions

* `A080040 n` is OEIS A080040, `(1 + sqrt 3)^n + (1 - sqrt 3)^n`,
  defined as an integer sequence by `a(0) = 2`, `a(1) = 2`, `a(n+2) = 2 a(n+1) + 2 a(n)`.
  Since `1 ± sqrt 3` are the roots of `t^2 - 2t - 2 = 0`, this recurrence gives the exact
  closed form `(1 + sqrt 3)^n + (1 - sqrt 3)^n` (values `2, 2, 8, 20, 56, 152, 416, ...`).
* `x = exp (∑' n : ℕ, 1 / ((n+1) * A080040 (n+1)))` is the constant, with `n ↦ n+1` shifting
  the sum to `n >= 1`.
* `oeisTerm v k` encodes the `k`-th term (OEIS offset 0) of the regular continued fraction
  `GenContFract.of v`: `a(0) = (GenContFract.of v).h` (integer part), and `a(k+1) = b_k`
  for `k >= 0`.
-/

namespace OMA.S_oeis_a174510

/-- OEIS A080040: `a(n) = (1 + sqrt 3)^n + (1 - sqrt 3)^n`, via `a(n+2) = 2 a(n+1) + 2 a(n)`. -/
def A080040 : ℕ → ℤ
  | 0 => 2
  | 1 => 2
  | n + 2 => 2 * A080040 (n + 1) + 2 * A080040 n

/-- The constant `exp (Sum_{n>=1} 1/(n * A080040 n))`. -/
noncomputable def x : ℝ :=
  Real.exp (∑' n : ℕ, 1 / (((n : ℝ) + 1) * (A080040 (n + 1) : ℝ)))

/-- The `k`-th term (OEIS offset 0) of the simple continued fraction of `v`:
`a(0)` is the integer part, `a(k+1)` is the `k`-th partial denominator
of Mathlib's `GenContFract.of v`. -/
noncomputable def oeisTerm (v : ℝ) : ℕ → Option ℝ
  | 0 => some ((GenContFract.of v).h)
  | k + 1 => (GenContFract.of v).partDens.get? k

theorem main : ∀ n : ℕ, 1 ≤ n →
    oeisTerm x (3 * n - 3) = some 1 ∧
    oeisTerm x (3 * n - 2) = some ((A080040 (2 * n - 1) : ℝ) / (2 : ℝ) ^ (n - 1) - 1) ∧
    oeisTerm x (3 * n - 1) = some ((A080040 (2 * n) : ℝ) / (2 : ℝ) ^ n - 1) := by
  sorry

end OMA.S_oeis_a174510
