import Mathlib

/-!
# OEIS A251419: domination number of the triangular grid graph TG_n

Source: https://oeis.org/A251419
Credit: Sudharsan Rajendiran

A251419(n) (offset 1) is the domination number of the triangular grid graph `TG_n` having `n`
vertices along each side. Two conjectures are recorded: (Stan Wagon) `a(n) = floor((n^2 + 7n - 23)/14)`
for `n ≥ 14`; and (Andy Huchala, Mar 2024, equivalent to Wagon's) the g.f.
`(x^22 - x^21 - x^19 + 2x^18 - x^17 - x^14 + 2x^13 - 2x^11 + 2x^10 - 2x^9 + x^8 + x^7 - 2x^6 + x^5
- x^3 + x^2 - x) / (x^9 - 2x^8 + x^7 - x^2 + 2x - 1)`. We state both as a conjunction: the first
with natural-number division (floor; `n^2 + 7n ≥ 23` for `n ≥ 14`), the second as an identity of
formal power series over `ℚ` with the denominator multiplied across, using `0` as the coefficient
of `x^0` (the sequence starts at offset 1, matching the factor `x` of the numerator).

Conventions: `TG_n` has vertex set `{(i, j) : 0 ≤ j ≤ i ≤ n - 1}` (row `i` has `i + 1` vertices) and
`(i, j)` is adjacent to `(i, j ± 1)`, `(i ± 1, j)`, `(i + 1, j + 1)` and `(i - 1, j - 1)` (when these
are vertices); this is the triangular lattice cut to a triangle with `n` vertices on each side.
A dominating set is a set `D` of vertices such that every vertex is in `D` or adjacent to a vertex
of `D`; `a n` is the least cardinality of a dominating set.
-/

namespace OMA.S_oeis_a251419

/-- The vertices of `TG_n`. -/
def V (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter fun p => p.2 ≤ p.1

/-- `q` equals `p` or is adjacent to `p` in the triangular grid. -/
def closedAdj (p q : ℕ × ℕ) : Prop :=
  ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) ∈
    ({(0, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (1, 1), (-1, -1)} : Finset (ℤ × ℤ))

/-- `D` is a dominating set of `TG_n`. -/
def IsDom (n : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  D ⊆ V n ∧ ∀ v ∈ V n, ∃ u ∈ D, closedAdj v u

/-- A251419(n): the domination number of `TG_n`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | ∃ D, IsDom n D ∧ D.card = k}

open PowerSeries in
theorem main :
    (∀ n, 14 ≤ n → a n = (n ^ 2 + 7 * n - 23) / 14) ∧
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        (X ^ 9 - 2 * X ^ 8 + X ^ 7 - X ^ 2 + 2 * X - 1) =
      X ^ 22 - X ^ 21 - X ^ 19 + 2 * X ^ 18 - X ^ 17 - X ^ 14 + 2 * X ^ 13 - 2 * X ^ 11 +
        2 * X ^ 10 - 2 * X ^ 9 + X ^ 8 + X ^ 7 - 2 * X ^ 6 + X ^ 5 - X ^ 3 + X ^ 2 - X := by
  sorry

end OMA.S_oeis_a251419
