import Mathlib

/-!
# OEIS A226334: Barker's g.f. and recurrence for nondecreasing -2..2 vectors of length n whose dot product with some -2..2 vector is n

Source: https://oeis.org/A226334 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry (R. H. Hardin, Jun 04 2013), offset 1: Number of nondecreasing -2..2 vectors of length n
whose dot product with some other -2..2 vector equals n. Column 2 of A226340.
Data: 2, 14, 23, 67, 100, 202, 281, 479, 636, 971, 1243, 1770, 2205, 2980, ...
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Mar 16 2018:
  G.f.: x*(2 + 12*x + 5*x^2 + 20*x^3 + 13*x^4 + 2*x^5 + 12*x^6 - 2*x^7 + x^9 - 2*x^10 - x^11 + x^12)
        / ((1 - x)^5*(1 + x)^4*(1 + x^2)^2).
  a(n) = a(n-1) + 2*a(n-2) - 2*a(n-3) + a(n-4) - a(n-5) - 4*a(n-6) + 4*a(n-7) + a(n-8) - a(n-9)
         + 2*a(n-10) - 2*a(n-11) - a(n-12) + a(n-13) for n>13.

Formalization notes:
* A -2..2 vector of length n is a function `Fin n → ℤ` with every entry in {-2, ..., 2}
  (`vectors n`). "Nondecreasing" is v(i) ≤ v(j) whenever i ≤ j.
* `a n` counts the nondecreasing vectors v for which some -2..2 vector w of the same length has
  dot product Sum_i v(i)*w(i) = n. "Some other vector" names a second vector; it is not required
  to differ from v. The entry's own data fixes this reading: for n = 1 the only vectors with
  v*w = 1 are v = w = 1 and v = w = -1, and a(1) = 2.
* Offset 1. `main` is the conjunction of both conjectures. The recurrence has negative
  coefficients and is stated in ℤ for n > 13, as in the source; every index it uses is at least
  the offset 1. The g.f. is Sum_{n >= 1} a(n) x^n (the coefficient of x^0 is 0), and the identity
  A(x) = N(x)/D(x) is stated as A(x)*D(x) = N(x) in ℚ[[x]], which is equivalent because D has
  constant term 1.
* Controls (in the proof file): the definition gives a(1..8) = 2, 14, 23, 67, 100, 202, 281, 479,
  as in the entry.
-/

namespace OMA.S_oeis_a226334

/-- The -2..2 vectors of length n. -/
def vectors (n : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => ({-2, -1, 0, 1, 2} : Finset ℤ)

/-- A226334: the number of nondecreasing -2..2 vectors of length n whose dot product with some
-2..2 vector of length n equals n. -/
def a (n : ℕ) : ℕ :=
  ((vectors n).filter fun v =>
    (∀ i j : Fin n, i ≤ j → v i ≤ v j) ∧ ∃ w ∈ vectors n, ∑ i, v i * w i = (n : ℤ)).card

open PowerSeries in
/-- Barker's conjectures: the recurrence for n > 13 and the generating function. -/
theorem main :
    (∀ n : ℕ, 13 < n → (a n : ℤ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) + a (n - 4)
      - a (n - 5) - 4 * a (n - 6) + 4 * a (n - 7) + a (n - 8) - a (n - 9) + 2 * a (n - 10)
      - 2 * a (n - 11) - a (n - 12) + a (n - 13)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) ^ 5 * (1 + X) ^ 4 * (1 + X ^ 2) ^ 2) =
      X * (2 + 12 * X + 5 * X ^ 2 + 20 * X ^ 3 + 13 * X ^ 4 + 2 * X ^ 5 + 12 * X ^ 6 - 2 * X ^ 7
        + X ^ 9 - 2 * X ^ 10 - X ^ 11 + X ^ 12) := by
  sorry

end OMA.S_oeis_a226334
