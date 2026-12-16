import Mathlib

/-!
# OEIS A224002: Barker's g.f. and recurrence for the number of 4 X n 0..2 arrays with antidiagonals unimodal and rows and diagonals nondecreasing

Source: https://oeis.org/A224002 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A224002: Number of 4 X n 0..2 arrays with antidiagonals unimodal and rows and diagonals nondecreasing.
(R. H. Hardin, Mar 30 2013; offset 1; data 81, 793, 2980, 7927, 17929, 36845, 71061, 130767, ...)
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Aug 25 2018: G.f.: x*(81 + 64*x - 1241*x^2 + 2851*x^3 - 2540*x^4 + 248*x^5 + 1398*x^6 - 1380*x^7 + 796*x^8 - 347*x^9 + 88*x^10 - x^11 - 3*x^12) / (1 - x)^9. a(n) = 9*a(n-1) - 36*a(n-2) + 84*a(n-3) - 126*a(n-4) + 126*a(n-5) - 84*a(n-6) + 36*a(n-7) - 9*a(n-8) + a(n-9) for n>13.

Formalization notes:
* An array with 4 rows and n columns, entries in 0..2, is given by its columns:
  `x : Fin n → Fin 4 → Fin 3`, where `x j i` is the entry in row `i` (0..3, top to bottom) and
  column `j` (0..n-1, left to right).
* Rows nondecreasing: x(i, j) <= x(i, j+1). Diagonals nondecreasing: x(i, j) <= x(i+1, j+1)
  (a diagonal runs from top left to bottom right). Both are stated for neighbouring cells, which
  is the same as for the whole row or diagonal (`RowsDiagsNondecreasing`).
* The antidiagonal number d consists of the cells (i, j) with i + j = d. It is unimodal when its
  entries, read from left to right, are nondecreasing up to some column m and nonincreasing from
  column m on (`AntidiagonalsUnimodal`; m is any natural number, so a monotone antidiagonal is
  unimodal, and reading in the other direction gives the same notion).
* a(n) is the number of such arrays (`a`); the entry has offset 1.
* The g.f. is the one of Sum_{n >= 1} a(n) x^n, stated over the integers with the denominator
  cleared: (Sum_{n >= 1} a(n) x^n) * (1 - x)^9 = x * (numerator).
* The recurrence is stated in the integers for every n > 13, as in the entry.
* The proof file proves the entry's first listed terms a(1) = 81, a(2) = 793, a(3) = 2980, ...
  from this definition as controls.
-/

namespace OMA.S_oeis_a224002

/-- Rows and diagonals are nondecreasing: for neighbouring columns `j`, `j' = j + 1`, every entry
of column `j` is at most the entry to its right and at most the entry below that one. -/
def RowsDiagsNondecreasing {n : ℕ} (x : Fin n → Fin 4 → Fin 3) : Prop :=
  ∀ j j' : Fin n, (j' : ℕ) = j + 1 →
    (∀ i : Fin 4, x j i ≤ x j' i) ∧ (∀ i i' : Fin 4, (i' : ℕ) = i + 1 → x j i ≤ x j' i')

/-- Every antidiagonal is unimodal: on the antidiagonal `d` (the cells with row + column = `d`),
read from left to right, the entries are nondecreasing up to some column `m` and nonincreasing
from column `m` on. -/
def AntidiagonalsUnimodal {n : ℕ} (x : Fin n → Fin 4 → Fin 3) : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, ∀ (j j' : Fin n) (i i' : Fin 4),
    (i : ℕ) + j = d → (i' : ℕ) + j' = d → (j : ℕ) ≤ j' →
      ((j' : ℕ) ≤ m → x j i ≤ x j' i') ∧ (m ≤ (j : ℕ) → x j' i' ≤ x j i)

/-- a(n): the number of 4 X n arrays with entries in 0..2 whose antidiagonals are unimodal and
whose rows and diagonals are nondecreasing. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin n → Fin 4 → Fin 3 // RowsDiagsNondecreasing x ∧ AntidiagonalsUnimodal x}

open PowerSeries in
/-- Barker's conjectures: the g.f. (denominator cleared) and the recurrence for n > 13. -/
theorem main :
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) * (1 - X) ^ 9 =
      X * (81 + 64 * X - 1241 * X ^ 2 + 2851 * X ^ 3 - 2540 * X ^ 4 + 248 * X ^ 5 + 1398 * X ^ 6
        - 1380 * X ^ 7 + 796 * X ^ 8 - 347 * X ^ 9 + 88 * X ^ 10 - X ^ 11 - 3 * X ^ 12)) ∧
    (∀ n : ℕ, 13 < n → (a n : ℤ) = 9 * (a (n - 1) : ℤ) - 36 * (a (n - 2) : ℤ) + 84 * (a (n - 3) : ℤ)
      - 126 * (a (n - 4) : ℤ) + 126 * (a (n - 5) : ℤ) - 84 * (a (n - 6) : ℤ) + 36 * (a (n - 7) : ℤ)
      - 9 * (a (n - 8) : ℤ) + (a (n - 9) : ℤ)) := by
  sorry

end OMA.S_oeis_a224002
