import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A088913: Euclidean-remainder sum for phi over a Fibonacci number

Source: https://oeis.org/A088913
Credit: @rickyrobinett

OEIS A088913 (offset 1). For n >= 1,
a(n) = (Lucas(2n) + Lucas(2n+1) * phi) / kappa(phi / Fibonacci(4n)),
where phi = (1 + sqrt 5) / 2 and kappa(x) is the sum of the successive remainders
in the Euclidean algorithm applied to the pair (1, x).

The remainder sequence is the second component of iterating euclidStep, starting at
the first remainder (index k + 1). The guard p.2 = 0 stops the algorithm at (0, 0),
so a zero remainder contributes nothing further. This matches Bala's table.

Peter Bala, Jul 21 2026, conjectures a(n) = Lucas(6n) - Lucas(2n).
Lucas numbers use Lucas(0) = 2, Lucas(1) = 1. Fibonacci is Nat.fib (fib 0 = 0, fib 1 = 1).
-/

namespace OMA.S_oeis_a088913

/-- Golden ratio. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- Lucas numbers: L(0) = 2, L(1) = 1, L(n+2) = L(n) + L(n+1). -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

/-- One Euclidean step on a pair. A zero divisor terminates at (0, 0). -/
noncomputable def euclidStep (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.2 = 0 then (0, 0) else (p.2, p.1 - (⌊p.1 / p.2⌋ : ℝ) * p.2)

/-- Sum of successive remainders of the Euclidean algorithm on (1, x). -/
noncomputable def kappa (x : ℝ) : ℝ :=
  ∑' k : ℕ, ((euclidStep^[k + 1]) (1, x)).2

/-- OEIS A088913. -/
noncomputable def a (n : ℕ) : ℝ :=
  ((lucas (2 * n) : ℝ) + (lucas (2 * n + 1) : ℝ) * phi) /
    kappa (phi / (Nat.fib (4 * n) : ℝ))

/-- Bala's conjecture: a(n) = Lucas(6n) - Lucas(2n) for every n >= 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = (lucas (6 * n) : ℝ) - (lucas (2 * n) : ℝ) := by
  sorry

end OMA.S_oeis_a088913
