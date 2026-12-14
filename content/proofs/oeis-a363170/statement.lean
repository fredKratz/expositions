import Mathlib

/-!
# OEIS A363170: powerful abundant numbers not exceeding 10^n

Source: https://oeis.org/A363170
Credit: Sudharsan Rajendiran

A363169 lists the powerful abundant numbers: numbers `k > 1` all of whose prime exponents are at
least 2 and with `sigma(k) > 2k`; A363170(n) counts those not exceeding `10^n`. The entry conjectures
that the asymptotic relative density of the abundant numbers within the powerful numbers exists and
equals `0.507...` (the ratios `a(n)/A118896(n)` for `n = 14..20` are `0.506417...` to `0.507120...`).

Conventions: the relative density is the limit, as `x -> infinity` over the naturals, of the number
of powerful abundant numbers in `[1, x]` divided by the number of powerful numbers `k > 1` in `[1, x]`
(including or excluding `1` does not change the limit). The value `0.507...` is read as a truncated
decimal: the limit `d` satisfies `0.507 <= d < 0.508`.
-/

namespace OMA.S_oeis_a363170

/-- Powerful numbers `k > 1`: every prime factor occurs with exponent at least 2. -/
abbrev Powerful (k : ℕ) : Prop :=
  1 < k ∧ ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p

/-- Powerful abundant numbers (A363169): powerful with `sigma(k) > 2k`. -/
abbrev PowerfulAbundant (k : ℕ) : Prop :=
  Powerful k ∧ 2 * k < (ArithmeticFunction.sigma 1) k

/-- A363170(n): the number of powerful abundant numbers not exceeding `10^n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n)).filter PowerfulAbundant).card

/-- The number of powerful numbers `k > 1` with `k <= x`. -/
def countPowerful (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter Powerful).card

/-- The number of powerful abundant numbers `k <= x`. -/
def countPowerfulAbundant (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter PowerfulAbundant).card

theorem main :
    ∃ d : ℝ,
      Filter.Tendsto (fun x : ℕ => (countPowerfulAbundant x : ℝ) / (countPowerful x : ℝ))
        Filter.atTop (nhds d) ∧
      (507 / 1000 : ℝ) ≤ d ∧ d < 508 / 1000 := by
  sorry

end OMA.S_oeis_a363170
