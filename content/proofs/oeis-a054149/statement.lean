import Mathlib

/-!
# A054149: a diagonal of Kimberling's cumulative triangular array
Source: https://oeis.org/A054149; defining array: https://oeis.org/A054144
Credit: @rgoldman73-dev

Both conjectures of Colin Barker, February 11, 2015.
The array is defined by its original finite-sum rule, not by either
conjectured identity. Column zero is T(n,0)=n. For k>0, exchange the
order of the source's sums: j ranges from 0 to k-1, and i ranges from
n-k+j to n. The entry (n,k) itself contributes zero, its value before
assignment. Every remaining term is in an earlier column. This gives
the well-founded recursion below; entries outside the triangle are zero.
Rational coefficients merely embed these integer finite sums in a field.

a(n)=T(2n-1,n) for n≥1; a(0)=0 gives the absent constant coefficient.
The fourth-order recurrence is asserted for n≥5, when all its indices
are in the source's range. The generating-function product is equivalent
to the quotient because the denominator has constant coefficient 1.
-/

namespace OMA.S_oeis_a054149

noncomputable def T (n : ℕ) : ℕ → ℚ
  | 0 => n
  | k+1 => if k+1 ≤ n then
      ∑ j : Fin (k+1), ∑ i ∈ Finset.Icc (n-(k+1)+j.val) n, T i j.val
    else 0
termination_by k => k

noncomputable def a (n : ℕ) : ℚ := T (2*n-1) n

open PowerSeries in
theorem main :
    ((2*X^2-4*X+1)^2 * mk a = (X*(2*X^3-8*X^2+6*X+1) : PowerSeries ℚ)) ∧
    (∀ n : ℕ, 5 ≤ n → a n = 8*a (n-1)-20*a (n-2)+16*a (n-3)-4*a (n-4)) := by
  sorry

end OMA.S_oeis_a054149
