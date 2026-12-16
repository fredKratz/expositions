import Mathlib

/-!
# OEIS A220030: Hardin's quintic formula and Barker's g.f. and recurrence for the number of n X 6 arrays of minima over horizontal and diagonal neighbours of sorted 0..1 arrays

Source: https://oeis.org/A220030 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A220030: Number of n X 6 arrays of the minimum value of corresponding elements and their
horizontal or diagonal neighbors in a random, but sorted with lexicographically nondecreasing
rows and nonincreasing columns, 0..1 n X 6 array. (R. H. Hardin, Dec 03 2012; column 6 of
A220032; offset 1; data 6, 15, 42, 95, 192, 358, 626, 1038, ...)

The conjectures, as the entry gives them:
* "Empirical: a(n) = (1/120)*n^5 + (1/8)*n^4 + (5/24)*n^3 + (15/8)*n^2 + (227/60)*n - 4 for
  n>1." (Hardin)
* Conjectures from Colin Barker, Jul 30 2018:
  "G.f.: x*(3 - 6*x + 6*x^2 - 2*x^3)*(2 - 3*x + 4*x^2 - 2*x^3) / (1 - x)^6."
  "a(n) = 6*a(n-1) - 15*a(n-2) + 20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6) for n>7."

Formalization notes:
* Offset 1, as in the entry. `a 0` (the empty array, counted once) is used nowhere: the formula
  is stated for n > 1, the g.f. has coefficient 0 at x^0, and the recurrence for n > 7 involves
  a(n-6), ..., a(n) with n - 6 ≥ 2.
* A 0..1 n X 6 array is `A : Fin n → Fin 6 → Fin 2`: `A i j` is the entry in row `i` (counted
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
  exhaustive enumeration of the definitions below gives 6, 15, 42, 95, 192, 358, 626 for
  n = 1..7, the entry's terms, a transfer-automaton count of the same definition gives all 210
  terms of the entry's b-file, and the four 3 X 6 arrays shown in the entry are all obtained,
  while the other diagonal gives 6, 11, 36, 91, ... and both diagonals together give
  6, 7, 26, 71, ... (and lexicographically nondecreasing columns give 6, 23, 142, 972, ...).
* The array of minima of `A` has at each cell the minimum of `A` over these cells (`minNbr`; a
  `Finset.inf` over a set that contains the cell itself). `a n` is the number of distinct arrays
  of minima obtained from the sorted 0..1 n X 6 arrays ("random" = ranging over all of them).
* Hardin's formula is stated in `ℚ` for every n > 1, the range the entry gives (it fails at
  n = 1, where it gives 2 and a(1) = 6).
* The g.f. is the ordinary generating function Sum_{n>=1} a(n) x^n, as an identity of formal
  power series over `ℚ` with the denominator `(1 - x)^6` multiplied out and the numerator kept
  in the entry's factored form; the coefficient of x^0 is 0 because the offset is 1.
* The recurrence is stated in `ℤ` for every n > 7, the range the entry gives.
* Controls proved in the proof file from these definitions: a(1), ..., a(7) = 6, 15, 42, 95,
  192, 358, 626.
-/

namespace OMA.S_oeis_a220030

/-- Rows (read left to right) lexicographically nondecreasing from top to bottom, and columns
(read top to bottom) lexicographically nonincreasing from left to right. -/
def Sorted {n : ℕ} (A : Fin n → Fin 6 → Fin 2) : Prop :=
  Monotone (fun i => toLex (A i)) ∧ Antitone (fun j => toLex (fun i => A i j))

/-- `q` is the cell `p` itself, a horizontal neighbour of `p`, or a diagonal neighbour of `p`:
the offset (rows, columns) from `p` to `q` is `(0, 0)`, `(0, 1)`, `(0, -1)`, `(1, 1)` or
`(-1, -1)`. -/
def IsNbr {n : ℕ} (p q : Fin n × Fin 6) : Prop :=
  ((q.1 : ℤ) - p.1, (q.2 : ℤ) - p.2) ∈
    ({(0, 0), (0, 1), (0, -1), (1, 1), (-1, -1)} : Finset (ℤ × ℤ))

/-- The minimum of `A` over the cell `p` and its horizontal and diagonal neighbours that lie
inside the array. -/
noncomputable def minNbr {n : ℕ} (A : Fin n → Fin 6 → Fin 2) (p : Fin n × Fin 6) : Fin 2 := by
  classical
  exact (Finset.univ.filter (fun q => IsNbr p q)).inf (fun q => A q.1 q.2)

/-- A220030(n): the number of distinct arrays of minima `fun i j => minNbr A (i, j)`, where `A`
ranges over the sorted n X 6 arrays with entries in 0..1. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun A : Fin n → Fin 6 → Fin 2 => Sorted A)).image
    (fun A => fun i j => minNbr A (i, j))).card

open PowerSeries in
/-- Hardin's empirical formula
`a(n) = n^5/120 + n^4/8 + 5 n^3/24 + 15 n^2/8 + 227 n/60 - 4` for `n > 1`, Barker's generating
function `x(3 - 6x + 6x^2 - 2x^3)(2 - 3x + 4x^2 - 2x^3)/(1 - x)^6`, and Barker's recurrence
`a(n) = 6a(n-1) - 15a(n-2) + 20a(n-3) - 15a(n-4) + 6a(n-5) - a(n-6)` for `n > 7`. -/
theorem main :
    (∀ n : ℕ, 1 < n →
      (a n : ℚ) = (1 / 120) * (n : ℚ) ^ 5 + (1 / 8) * (n : ℚ) ^ 4 + (5 / 24) * (n : ℚ) ^ 3 +
        (15 / 8) * (n : ℚ) ^ 2 + (227 / 60) * (n : ℚ) - 4) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 6 =
        X * (3 - 6 * X + 6 * X ^ 2 - 2 * X ^ 3) * (2 - 3 * X + 4 * X ^ 2 - 2 * X ^ 3) ∧
    (∀ n : ℕ, 7 < n → (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) -
      15 * a (n - 4) + 6 * a (n - 5) - a (n - 6)) := by
  sorry

end OMA.S_oeis_a220030
