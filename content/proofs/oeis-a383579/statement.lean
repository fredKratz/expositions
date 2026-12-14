import Mathlib

/-!
# OEIS A383579: largest t with all of 0..t represented by 3 weights and total coefficient size n

Source: https://oeis.org/A383579
Credit: Sudharsan Rajendiran

A383579(n) is the largest number `t` such that there exist numbers `i, j, k` such that, for all
`m ≤ t`, there exist integers `x, y, z` with `x*i + y*j + z*k = m` and `|x| + |y| + |z| ≤ n`.
It is conjectured in the entry that for `n > 5`,
`a(n) = max_{m=0..n-1} (4n^2 m - 12n m^2 + 8m^3 + 3n^2 - 11n m + 10m^2 - n + 3m)`.
(The further conjectures there on the optimal `i, j, k` refer to an unspecified optimal triple
and are not stated here.)

Conventions: `i, j, k` range over all integers (the entry notes that allowing zero or negative
values does not change the sequence), and `m` ranges over the natural numbers `0..t`. The set of
such `t` contains `0` and is bounded (at most `(2n+1)^3` values are representable), so `sSup` is
its largest element. The maximum on the right is taken over `m ∈ Finset.range n` of the
polynomial in `ℤ`, truncated to `ℕ` with `Int.toNat` termwise; for `n > 5` the term at `m = 0`
equals `3n^2 - n > 0`, so this equals the true maximum.
-/

namespace OMA.S_oeis_a383579

/-- The set of `t` such that some integers `i, j, k` represent every `m ≤ t` as
`x*i + y*j + z*k` with `|x| + |y| + |z| ≤ n`. -/
def S (n : ℕ) : Set ℕ :=
  {t | ∃ i j k : ℤ, ∀ m : ℕ, m ≤ t →
    ∃ x y z : ℤ, x * i + y * j + z * k = m ∧ |x| + |y| + |z| ≤ n}

/-- A383579(n): the largest element of `S n`. -/
noncomputable def a (n : ℕ) : ℕ := sSup (S n)

/-- The conjectured polynomial `4n^2 m - 12n m^2 + 8m^3 + 3n^2 - 11n m + 10m^2 - n + 3m`. -/
def P (n m : ℤ) : ℤ :=
  4 * n ^ 2 * m - 12 * n * m ^ 2 + 8 * m ^ 3 + 3 * n ^ 2 - 11 * n * m + 10 * m ^ 2 - n + 3 * m

theorem main : ∀ n : ℕ, 5 < n →
    a n = (Finset.range n).sup fun m => (P n m).toNat := by
  sorry

end OMA.S_oeis_a383579
