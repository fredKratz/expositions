import Mathlib

/-!
# Row sums of A129392

Source: https://oeis.org/A129393 and https://oeis.org/A129392

OEIS A129392 is the symmetric integer triangle `T(r, c)` (`r ≥ 0`, `0 ≤ c ≤ 2*r`)
whose edge entries are all `1` (`T(r, 0) = T(r, 2*r) = 1`), which is symmetric about
the central line (`T(r, 2*r - c) = T(r, c)`), and in which every interior entry
satisfies `T(r, c) = T(r, c - 1) + T(r, c + 1) + T(r - 1, c - 1)`.

We prove that such a triangle `T` exists and is unique (taking `T(r, c) = 0` for
`c > 2*r`), and we prove both of Colin Barker's October 7, 2015 conjectures for its
row sums `a(n) = ∑_{c=0..2*n} T(n, c)`:
1. `a(n) = -2*a(n-1) - a(n-2) + 4*a(n-3)` for `n > 2`.
2. `G.f.: (4*x^2 - 7*x - 1) / ((x - 1)*(4*x^2 + 3*x + 1))`,
   written after clearing the denominator (which has constant coefficient `-1`, a unit in `ℤ`).
-/

namespace OMA.S_oeis_a129393

/-- Defining conditions for the OEIS A129392 triangle `T(r, c)` (extended by `0`
for `c > 2 * r`). -/
def IsA129392 (T : ℕ → ℕ → ℤ) : Prop :=
  (∀ r c, 2 * r < c → T r c = 0) ∧
  (∀ r, T r 0 = 1 ∧ T r (2 * r) = 1) ∧
  (∀ r c, c ≤ 2 * r → T r (2 * r - c) = T r c) ∧
  (∀ r c, 1 ≤ r → 1 ≤ c → c < 2 * r →
    T r c = T r (c - 1) + T r (c + 1) + T (r - 1) (c - 1))

/-- Row sums `a(n) = ∑_{c=0..2*n} T(n, c)` of A129392 (OEIS A129393). -/
def rowSum (T : ℕ → ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ c ∈ Finset.range (2 * n + 1), T n c

open PowerSeries

theorem main :
    (∃! T, IsA129392 T) ∧
    ∀ T, IsA129392 T →
      (∀ n : ℕ,
        rowSum T (n + 3) = -2 * rowSum T (n + 2) - rowSum T (n + 1) + 4 * rowSum T n) ∧
      ((X - 1) * (4 * X ^ 2 + 3 * X + 1) : PowerSeries ℤ) * PowerSeries.mk (rowSum T) =
        (4 * X ^ 2 - 7 * X - 1 : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a129393
