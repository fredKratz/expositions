import Mathlib

/-!
# OEIS A220031: Hardin's sextic formula and Barker's g.f. and recurrence for the number of n X 7 arrays of minima over horizontal and diagonal neighbours of sorted 0..1 arrays

Source: https://oeis.org/A220031 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A220031: Number of n X 7 arrays of the minimum value of corresponding elements and their
horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing
rows and nonincreasing columns, 0..1 n X 7 array. (R. H. Hardin, Dec 03 2012; column 7 of
A220032; offset 1; data 7, 18, 55, 137, 302, 613, 1165, 2094, ...)

The conjectures, as the entry gives them:
* "Empirical: a(n) = (1/720)*n^6 + (7/240)*n^5 + (11/144)*n^4 + (25/48)*n^3 + (263/90)*n^2 +
  (29/20)*n - 4 for n>2." (Hardin)
* Conjectures from Colin Barker, Jul 30 2018:
  "G.f.: x*(7 - 31*x + 76*x^2 - 115*x^3 + 113*x^4 - 66*x^5 + 17*x^6 + x^7 - x^8) / (1 - x)^7."
  "a(n) = 7*a(n-1) - 21*a(n-2) + 35*a(n-3) - 35*a(n-4) + 21*a(n-5) - 7*a(n-6) + a(n-7) for
  n>9."

Formalization notes:
* Offset 1, as in the entry. `a 0` (the empty array, counted once) is used nowhere: the formula
  is stated for n > 2, the g.f. has coefficient 0 at x^0, and the recurrence for n > 9 involves
  a(n-7), ..., a(n) with n - 7 ≥ 3.
* A 0..1 n X 7 array is `A : Fin n → Fin 7 → Fin 2`: `A i j` is the entry in row `i` (counted
  from the top) and column `j` (counted from the left), with 0 < 1. All arrays are distinct
  objects (no identification up to symmetry).
* "Sorted with lexicographically nondecreasing rows and nonincreasing columns" (`Sorted`): going
  down, the rows (words read left to right) are nondecreasing in the lexicographic order,
  `Monotone (fun i => toLex (A i))`; going right, the columns (words read top to bottom) are
  nonincreasing in the lexicographic order, `Antitone (fun j => toLex (fun i => A i j))`. `toLex`
  is Mathlib's `Pi.Lex` order: the first position where two words differ decides.
* "Horizontal or diagonal neighbors" (`IsNbr`): at the cell `(i, j)` the cells taken are the
  cell itself, `(i, j + 1)` and `(i, j - 1)` (horizontal), and `(i + 1, j + 1)` and
  `(i - 1, j - 1)` (the two neighbours on the diagonal through the cell that runs from the top
  left to the bottom right), as far as they lie inside the array. The entry's wording does not
  say which diagonal is meant; its data and examples decide it: with this diagonal an
  exhaustive enumeration of the definitions below gives 7, 18, 55, 137, 302 for n = 1..5, the
  entry's terms, a transfer-automaton count of the same definition gives all 68 terms of the
  entry's b-file, and the three 3 X 7 arrays shown in the entry are all obtained, while the
  other diagonal gives 7, 13, 49, 140, ... and both diagonals together give 7, 8, 34, 105, ...
  (and lexicographically nondecreasing columns give 7, 29, 250, 2472, ...).
* The array of minima of `A` has at each cell the minimum of `A` over these cells (`minNbr`; a
  `Finset.inf` over a set that contains the cell itself). `a n` is the number of distinct arrays
  of minima obtained from the sorted 0..1 n X 7 arrays ("random" = ranging over all of them).
* Hardin's formula is stated in `ℚ` for every n > 2, the range the entry gives (it fails at
  n = 1 and n = 2, where it gives 1 and 17 while a(1) = 7 and a(2) = 18).
* The g.f. is the ordinary generating function Sum_{n>=1} a(n) x^n, as an identity of formal
  power series over `ℚ` with the denominator `(1 - x)^7` multiplied out; the coefficient of x^0
  is 0 because the offset is 1.
* The recurrence is stated in `ℤ` for every n > 9, the range the entry gives.
* Controls proved in the proof file from these definitions: a(1), ..., a(9) = 7, 18, 55, 137,
  302, 613, 1165, 2094, 3587.
-/

namespace OMA.S_oeis_a220031

/-- Rows (read left to right) lexicographically nondecreasing from top to bottom, and columns
(read top to bottom) lexicographically nonincreasing from left to right. -/
def Sorted {n : ℕ} (A : Fin n → Fin 7 → Fin 2) : Prop :=
  Monotone (fun i => toLex (A i)) ∧ Antitone (fun j => toLex (fun i => A i j))

/-- `q` is the cell `p` itself, a horizontal neighbour of `p`, or a diagonal neighbour of `p`:
the offset (rows, columns) from `p` to `q` is `(0, 0)`, `(0, 1)`, `(0, -1)`, `(1, 1)` or
`(-1, -1)`. -/
def IsNbr {n : ℕ} (p q : Fin n × Fin 7) : Prop :=
  ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) ∈
    ({(0, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ))

/-- The minimum of `A` over the cell `p` and its horizontal and diagonal neighbours that lie
inside the array. -/
noncomputable def minNbr {n : ℕ} (A : Fin n → Fin 7 → Fin 2) (p : Fin n × Fin 7) : Fin 2 := by
  classical
  exact (Finset.univ.filter (fun q => IsNbr p q)).inf (fun q => A q.1 q.2)

/-- A220031(n): the number of distinct arrays of minima `fun i j => minNbr A (i, j)`, where `A`
ranges over the sorted n X 7 arrays with entries in 0..1. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun A : Fin n → Fin 7 → Fin 2 => Sorted A)).image
    (fun A => fun i j => minNbr A (i, j))).card

open PowerSeries in
/-- Hardin's empirical formula
`a(n) = n^6/720 + 7 n^5/240 + 11 n^4/144 + 25 n^3/48 + 263 n^2/90 + 29 n/20 - 4` for `n > 2`,
Barker's generating function
`x(7 - 31*x + 76*x^2 - 115*x^3 + 113*x^4 - 66*x^5 + 17*x^6 + x^7 - x^8)/(1 - x)^7`, and Barker's
recurrence `a(n) = 7a(n-1) - 21a(n-2) + 35a(n-3) - 35a(n-4) + 21a(n-5) - 7a(n-6) + a(n-7)` for
`n > 9`. -/
theorem main :
    (∀ n : ℕ, 2 < n →
      (a n : ℚ) = (1 / 720) * (n : ℚ) ^ 6 + (7 / 240) * (n : ℚ) ^ 5 + (11 / 144) * (n : ℚ) ^ 4 +
        (25 / 48) * (n : ℚ) ^ 3 + (263 / 90) * (n : ℚ) ^ 2 + (29 / 20) * (n : ℚ) - 4) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 7 =
        X * (7 - 31 * X + 76 * X ^ 2 - 115 * X ^ 3 + 113 * X ^ 4 - 66 * X ^ 5 + 17 * X ^ 6 +
          X ^ 7 - X ^ 8) ∧
    (∀ n : ℕ, 9 < n → (a n : ℤ) = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) -
      35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) := by
  sorry

end OMA.S_oeis_a220031
