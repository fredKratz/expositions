import Mathlib

/-!
# A230267: Coins left after packing 5 curves coins patterns into fountain of coins base n.

Source: https://oeis.org/A230267
Credit: @dogaozden

Conjecture (Ralf Stephan, Oct 17 2013): G.f.: x*(x^3 - 2*x^2 + 2*x + 1)/((1-x)*(1-x^2)*(1-x^3)).

Formalization notes:
* The NAME refers to a geometric packing shown in the entry's illustration; the entry's terms are
  produced by the author's Small Basic program (the PROG section), which is the only computational
  definition the entry gives. The sequence is defined here by that program, transcribed literally:
  a[1] = 1, d[2] = 2, and for m = n+1 >= 3,
  d2 = 1 if m mod 3 = m mod 6, else d2 = (m mod 3) + (m mod 6) * (-1)^(m mod 2),
  d[m] = d[m-1] + d2, and a[m] = a[m-1] + d[m] for m >= 2.
  It reproduces the DATA 1, 3, 2, 6, 7, 9, 12, 16, 17, 23, ...
* Values are integers (d can be negative); `d 0`, `d 1` and `a 0` are not used by the program and
  are set to 0. With a(0) = 0, A(x) = Sum_{n >= 0} a(n) x^n = Sum_{n >= 1} a(n) x^n is the
  entry's g.f. (offset 1), and the conjecture is stated as the identity
  A(x) * ((1-x)(1-x^2)(1-x^3)) = x*(x^3 - 2x^2 + 2x + 1) in the ring of formal power series over
  the integers.
-/

namespace OMA.S_oeis_a230267

open PowerSeries

/-- The increment `d2` of the program at index `m`. -/
def d2 (m : ℕ) : ℤ :=
  if m % 3 = m % 6 then 1 else (m % 3 : ℤ) + (m % 6 : ℤ) * (-1) ^ (m % 2)

/-- The program's array `d`: `d[2] = 2`, `d[m] = d[m-1] + d2(m)` for `m ≥ 3`. -/
def d : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | m + 3 => d (m + 2) + d2 (m + 3)

/-- The sequence: `a[1] = 1`, `a[m] = a[m-1] + d[m]` for `m ≥ 2`; `a 0 = 0` (outside the offset). -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | m + 2 => a (m + 1) + d (m + 2)

/-- Stephan's conjectured generating function. -/
theorem main :
    PowerSeries.mk (fun n => a n) * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3)) =
      X * (X ^ 3 - 2 * X ^ 2 + 2 * X + 1) := by
  sorry

end OMA.S_oeis_a230267
