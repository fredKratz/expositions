import Mathlib

/-!
# OEIS A324478: a constant that makes (4n)!/(n!*(n+r)!^3) integral

Source: https://oeis.org/A324478 (OEIS Foundation, CC BY-SA 4.0).

Entry A324478, offset 0: a(n) = (6/((n+1)*(n+2)*(n+3))) * multinomial(4*n;n,n,n,n).
Data: 1, 6, 252, 18480, 1801800, 209513304, 27485041584, 3937652896320, ...

Comment of Peter Bala, Feb 28 2023:
(11!/12)*a(n) is divisible by ((n + 1)*(n + 2)*(n + 3))^2 for all n. More generally, we
conjecture that there is a constant C(r) such that C(r)*(4*n)!/(n!*(n+r)!^3) is an integer for
all n. Calculation suggests that we may take C(r) = (1/8)*(4*r)!/r! for r >= 1.

Formalization notes:
* `main` is the conjunction of the two claims of the comment. The first sentence of the
  comment is the case r = 3 of (2): ((n+1)*(n+2)*(n+3))^2 * n!^3*(n+3)! = n!*(n+3)!^3, and
  11!/2 = 2*C(3), so it follows from (2) and is not stated separately.
* (1) The conjecture proper: for every r there is a nonzero constant. A nonzero rational
  constant with this property exists if and only if a positive integer one does (multiply by
  its denominator and take the absolute value), so C(r) is a positive natural number and
  integrality of C(r)*(4n)!/(n!*(n+r)!^3) is the divisibility n!*(n+r)!^3 | C(r)*(4n)!.
* (2) The suggested value: for r >= 1, (1/8)*(4*r)!/r! is a natural number (8*r! divides
  (4*r)!) and it is such a constant. `(4 * r).factorial / (8 * r.factorial)` is that natural number.
* Checked: for r = 1 the constant is 24/8 = 3, and 3*(4n)!/(n!*(n+1)!^3) is an integer for all
  n < 300; for r = 1..8 the least admissible constant over n < 400 equals (1/8)*(4*r)!/r!.
-/

namespace OMA.S_oeis_a324478

/-- Bala's conjecture on A324478 and the suggested constant C(r) = (1/8)*(4*r)!/r!. -/
theorem main :
    (∀ r : ℕ, ∃ C : ℕ, 0 < C ∧
        ∀ n : ℕ, n.factorial * (n + r).factorial ^ 3 ∣ C * (4 * n).factorial) ∧
    (∀ r : ℕ, 1 ≤ r → 8 * r.factorial ∣ (4 * r).factorial ∧
        ∀ n : ℕ, n.factorial * (n + r).factorial ^ 3 ∣
          (4 * r).factorial / (8 * r.factorial) * (4 * n).factorial) := by
  sorry

end OMA.S_oeis_a324478
