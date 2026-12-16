import Mathlib

/-!
# OEIS A298801: conjectured g.f. and recurrence for the fourth column of the triangle A296339

Source: https://oeis.org/A298801 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A298801 (offset 0): Fourth column of triangular array in A296339.
A296339 (offset 0, a triangle read by rows): On an infinite 60-degree sector of hexagonal graph
paper, fill in cells by antidiagonals so that each contains the least nonnegative integer such
that no line of edge-adjacent cells contains a repeated term.

The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Feb 03 2018:
  G.f.: (4 - x + 3*x^2 - 10*x^3 + 2*x^4 - 2*x^5 + 9*x^6 + 3*x^7 + 2*x^8 - 8*x^9 - 3*x^10
        + 4*x^11) / ((1 - x)^2*(1 + x + x^2)).
  a(n) = a(n-1) + a(n-3) - a(n-4) for n>11.

Formalization notes:
* `T s c` is the entry of A296339 in row (antidiagonal) `s` at position `c`, for `0 ≤ c ≤ s`,
  rows and positions counted from 0, as in the entry's triangle
  `0; 1, 2; 2, 0, 1; 3, 1, 2, 4; ...`. The cells are filled antidiagonal by antidiagonal and,
  inside an antidiagonal, by increasing `c`; so the cells filled before `(s, c)` are the cells
  `(s', c')` of the sector (`c' ≤ s'`) with `s' < s`, or `s' = s` and `c' < c`.
* In these coordinates the three lines of edge-adjacent hexagonal cells through the cell
  `(s, c)` are: its antidiagonal (`s' = s`), its column (`c' = c`) and its diagonal
  (`s' - c' = s - c`, written `s' + c = s + c'`). This is the reading of the entry's own comment
  (the cells directly above, to the North-West and to the South-West) and of its Mathematica
  program, which keeps one mask per column `c`, one per `s - c` and one for the current
  antidiagonal.
* `T s c` is the least natural number (`sInf` of a set of naturals, the set is never empty)
  different from the entries of all earlier cells on these three lines: the greedy rule
  "least nonnegative integer such that no line contains a repeated term". The definition is by
  well-founded recursion on `(s, c)` in lexicographic order, that is, in the order of filling.
* The fourth column is `c = 3`; its first cell is in row 3 (`T 3 3 = 4`, the entry's `a(0)`), so
  with the entry's offset 0, `a n = T (n + 3) 3`.
* The g.f. is stated as an identity of formal power series over ℚ for `Sum_{n>=0} a(n) x^n`,
  multiplied out by the denominator `(1 - x)^2*(1 + x + x^2)`. The recurrence is stated in ℤ
  (it has a minus sign) for all `n > 11`, the entry's range.
* Controls proved in the proof file from this definition: the entry's first listed terms
  `a(0..14) = 4, 3, 6, 0, 1, 2, 5, 9, 12, 7, 8, 15, 10, 11, 18`.
-/

namespace OMA.S_oeis_a298801

/-- The triangle A296339: `T s c` is the entry in antidiagonal `s` at position `c` (`c ≤ s`),
the least natural number different from every earlier-filled entry on the antidiagonal, the
column and the diagonal through the cell `(s, c)`. -/
noncomputable def T (s c : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ s' c' : ℕ, c' ≤ s' → (s' < s ∨ (s' = s ∧ c' < c)) →
    (s' = s ∨ c' = c ∨ s' + c = s + c') → T s' c' ≠ m}
termination_by (s, c)
decreasing_by
  simp_wf
  omega

/-- A298801(n), offset 0: the fourth column (`c = 3`) of the triangle, read downwards from its
first cell in row 3. -/
noncomputable def a (n : ℕ) : ℕ := T (n + 3) 3

/-- Colin Barker's conjectured g.f. and recurrence for A298801. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℚ)) *
        ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      (4 - PowerSeries.X + 3 * PowerSeries.X ^ 2 - 10 * PowerSeries.X ^ 3 +
        2 * PowerSeries.X ^ 4 - 2 * PowerSeries.X ^ 5 + 9 * PowerSeries.X ^ 6 +
        3 * PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 8 - 8 * PowerSeries.X ^ 9 -
        3 * PowerSeries.X ^ 10 + 4 * PowerSeries.X ^ 11) ∧
    ∀ n : ℕ, 11 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4) := by
  sorry

end OMA.S_oeis_a298801
