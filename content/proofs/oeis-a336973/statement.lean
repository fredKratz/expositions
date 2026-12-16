import Mathlib

/-!
# A336973: Sum of the smallest and largest sides of integer-sided triangles.

Source: https://oeis.org/A336973
Name: Sum of the smallest and largest side lengths of all distinct
integer-sided triangles with perimeter `n`.

Definition.  A triangle is a triple `(x, y, z)` of positive integers with
`x ≤ y ≤ z`, `x + y > z` (the triangle inequality) and `x + y + z = n`.  The
ordering makes each congruence class of integer-sided triangles with perimeter
`n` appear exactly once.  Then `a(n)` is the sum over all such triangles of
`x + z`, the smallest plus the largest side length.

Conjecture (Colin Barker, Aug 10 2020): for `n > 15`,

    a(n) = -a(n-1) + 2*a(n-3) + 4*a(n-4) + 2*a(n-5) - a(n-6)
           - 5*a(n-7) - 5*a(n-8) - a(n-9) + 2*a(n-10) + 4*a(n-11)
           + 2*a(n-12) - a(n-14) - a(n-15).

The same comment gives the generating function

    Sum_{n >= 1} a(n) * x^n
      = x^3 * (2 + 2*x + 3*x^2 + 3*x^3 + 5*x^4 + 4*x^5 + 4*x^6)
        / ((1 - x)^4 * (1 + x)^3 * (1 + x^2)^2 * (1 + x + x^2)^2).

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The counting definition was simulated independently for `1 <= n <= 40` and
reproduces the listed terms (`0, 0, 2, 0, 3, 4, 9, 5, 17, ...`), and the
recurrence above was checked for `16 <= n <= 40`; expanding the stated
generating function reproduces the same terms.  The body stays `sorry`; a
person reviews the translation before merging.
-/

noncomputable section

open scoped Classical

namespace OMA.S_oeis_a336973

/-- The condition for `(x, y, z)` to be an integer-sided triangle of perimeter
`n`, with sides written in nondecreasing order. -/
def isTriangle (n x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ x + y > z

/-- All distinct integer-sided triangles of perimeter `n`, represented by their
sides in nondecreasing order. -/
def triangles (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (((Finset.range (n + 1)).product ((Finset.range (n + 1)).product
    (Finset.range (n + 1)))).filter
      fun t => isTriangle n t.1 t.2.1 t.2.2)

/-- `a(n)`: the sum of the smallest and largest side lengths over all distinct
integer-sided triangles with perimeter `n`. -/
def a336973 (n : ℕ) : ℕ := (triangles n).sum fun t => t.1 + t.2.2

theorem main :
    ∀ n : ℕ, 15 < n →
      (a336973 n : ℤ) =
        -(a336973 (n - 1) : ℤ) + 2 * (a336973 (n - 3) : ℤ) +
          4 * (a336973 (n - 4) : ℤ) + 2 * (a336973 (n - 5) : ℤ) -
          (a336973 (n - 6) : ℤ) - 5 * (a336973 (n - 7) : ℤ) -
          5 * (a336973 (n - 8) : ℤ) - (a336973 (n - 9) : ℤ) +
          2 * (a336973 (n - 10) : ℤ) + 4 * (a336973 (n - 11) : ℤ) +
          2 * (a336973 (n - 12) : ℤ) - (a336973 (n - 14) : ℤ) -
          (a336973 (n - 15) : ℤ) := by
  sorry

end OMA.S_oeis_a336973
