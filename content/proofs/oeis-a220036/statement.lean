import Mathlib

/-!
# OEIS A220036: Hardin's formula and Barker's g.f. and recurrence for the number of 6 X n arrays of minima of each element and its horizontal and diagonal neighbours in a sorted 0..1 6 X n array

Source: https://oeis.org/A220036 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A220036 (R. H. Hardin, Dec 03 2012), offset 1: "Number of 6 X n arrays of the minimum value
of corresponding elements and their horizontal or diagonal neighbors in a random, but sorted with
lexicographically nondecreasing rows and nonincreasing columns, 0..1 6 X n array." It is row 6 of
A220032.

The conjectures, as the entry gives them:
* R. H. Hardin, in the entry he created:
  "Empirical: a(n) = (1/120)*n^5 - (1/12)*n^4 + (47/24)*n^3 - (23/12)*n^2 + (1771/30)*n - 323
  for n>8."
* Conjectures from Colin Barker, Jul 30 2018:
  "G.f.: x*(7 - 30*x + 61*x^2 - 45*x^3 - 26*x^4 + 59*x^5 - 35*x^6 + 3*x^7 + 24*x^8 - 21*x^9
  + 3*x^10 + x^11 - x^12 + x^13) / (1 - x)^6." and
  "a(n) = 6*a(n-1) - 15*a(n-2) + 20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6) for n>14."

Formalization notes:
* Offset 1, as in the entry (data: 7, 12, 28, 83, 187, 358, 613, 962, 1426, ...). The value `a 0`
  (the empty array, counted once) is never used: every claim below is about n ≥ 1 only.
* A 6 X n 0..1 array is a function `A : Fin 6 → Fin n → Fin 2`; `A i j` is the entry in row `i`
  (top to bottom) and column `j` (left to right), with the order 0 < 1 on entries. Arrays are
  labelled: they are not identified up to symmetry.
* "Sorted with lexicographically nondecreasing rows and nonincreasing columns" means that the
  rows, each read left to right as a word, are in lexicographically nondecreasing order from top
  to bottom, `Monotone (fun i => toLex (A i))`, and that the columns, each read top to bottom as
  a word, are in lexicographically nonincreasing order from left to right,
  `Antitone (fun j => toLex (fun i => A i j))`. Here `toLex` gives `Fin k → Fin 2` Mathlib's
  lexicographic order `Pi.Lex`, in which the first differing position decides (the leftmost
  entry of a row, the top entry of a column).
* "The minimum value of corresponding elements and their horizontal or diagonal neighbors": the
  entry at `(i, j)` of the new array is the minimum of `A i j` and of the entries of `A` at those
  of the cells `(i, j - 1)`, `(i, j + 1)` (horizontal neighbours), `(i - 1, j - 1)` and
  `(i + 1, j + 1)` (diagonal neighbours) that lie inside the array (a cell on the border has
  fewer neighbours; nothing wraps around). In R. H. Hardin's array sequences "diagonal" and
  "antidiagonal" are different directions (the same family has sequences with "horizontal or
  antidiagonal neighbors"): "diagonal" is the direction of the main diagonal, upper left to lower
  right, so the antidiagonal cells `(i - 1, j + 1)` and `(i + 1, j - 1)` are not neighbours here.
  The minimum is written as the infimum `Finset.inf` in `Fin 2` over this set of cells
  (`Near i j`); the set always contains `(i, j)` itself, so the infimum is the minimum of the
  listed entries.
* `a n` counts the distinct 6 X n arrays obtained this way from some sorted 0..1 6 X n array
  (the "random" array ranges over all sorted arrays).
* This reading matches the entry: an exhaustive enumeration of all 0..1 6 X n arrays, computing
  exactly the definitions below, reproduces the data for n ≤ 3 (7, 12, 28), an enumeration over
  the sorted arrays reproduces it for n ≤ 9, and an automaton count of the same definition gives
  all 155 terms of the b-file (n = 1..155).
* Hardin's formula is stated in `ℚ` for every n > 8, as in the entry.
* The g.f. is the ordinary one, Sum_{n>=1} a(n) x^n, stated as an identity of formal power
  series over `ℚ` with the denominator `(1 - x)^6` cleared (it has constant coefficient 1, so it
  is invertible). The coefficient of x^0 is 0 since the sequence starts at n = 1.
* Barker's recurrence is stated in `ℤ` for every n > 14, as in the entry.
* Controls: the proof file proves a(1), ..., a(14) = 7, 12, 28, 83, 187, 358, 613, 962, 1426,
  2034, 2823, 3839, 5137, 6782 from the definition below.
-/

namespace OMA.S_oeis_a220036

/-- The rows of `A`, read left to right, are in lexicographically nondecreasing order from top
to bottom, and the columns of `A`, read top to bottom, are in lexicographically nonincreasing
order from left to right. -/
def Sorted {n : ℕ} (A : Fin 6 → Fin n → Fin 2) : Prop :=
  Monotone (fun i => toLex (A i)) ∧ Antitone (fun j => toLex (fun i => A i j))

/-- The cell `p` is the cell `(i, j)` itself, one of its horizontal neighbours `(i, j ± 1)`, or
one of its diagonal neighbours `(i - 1, j - 1)` and `(i + 1, j + 1)`. -/
def Near {n : ℕ} (i : Fin 6) (j : Fin n) (p : Fin 6 × Fin n) : Prop :=
  (p.1 = i ∧ p.2 = j) ∨
    (p.1 = i ∧ (p.2.val + 1 = j.val ∨ j.val + 1 = p.2.val)) ∨
    ((p.1.val + 1 = i.val ∧ p.2.val + 1 = j.val) ∨ (i.val + 1 = p.1.val ∧ j.val + 1 = p.2.val))

/-- The minimum of the entry of `A` at `(i, j)` and of the entries of `A` at the horizontal and
diagonal neighbours of `(i, j)` inside the array. -/
noncomputable def nbhdMin {n : ℕ} (A : Fin 6 → Fin n → Fin 2) (i : Fin 6) (j : Fin n) :
    Fin 2 := by
  classical
  exact (Finset.univ.filter (fun p : Fin 6 × Fin n => Near i j p)).inf (fun p => A p.1 p.2)

/-- A220036(n): the number of 6 X n arrays `B` such that, for some sorted 0..1 6 X n array `A`,
every entry `B i j` is the minimum of `A i j` and its horizontal and diagonal neighbours in
`A`. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Fintype.card
    {B : Fin 6 → Fin n → Fin 2 // ∃ A : Fin 6 → Fin n → Fin 2, Sorted A ∧ nbhdMin A = B}

open PowerSeries in
/-- Hardin's formula `a(n) = n^5/120 - n^4/12 + 47*n^3/24 - 23*n^2/12 + 1771*n/30 - 323` for
`n > 8`, Barker's generating function
`x*(7 - 30*x + 61*x^2 - 45*x^3 - 26*x^4 + 59*x^5 - 35*x^6 + 3*x^7 + 24*x^8 - 21*x^9 + 3*x^10
+ x^11 - x^12 + x^13) / (1 - x)^6`, and Barker's recurrence
`a(n) = 6*a(n-1) - 15*a(n-2) + 20*a(n-3) - 15*a(n-4) + 6*a(n-5) - a(n-6)` for `n > 14`. -/
theorem main :
    (∀ n : ℕ, 8 < n →
      (a n : ℚ) = (1 / 120) * (n : ℚ) ^ 5 - (1 / 12) * (n : ℚ) ^ 4 + (47 / 24) * (n : ℚ) ^ 3
        - (23 / 12) * (n : ℚ) ^ 2 + (1771 / 30) * (n : ℚ) - 323) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 6 =
        X * (7 - 30 * X + 61 * X ^ 2 - 45 * X ^ 3 - 26 * X ^ 4 + 59 * X ^ 5 - 35 * X ^ 6
          + 3 * X ^ 7 + 24 * X ^ 8 - 21 * X ^ 9 + 3 * X ^ 10 + X ^ 11 - X ^ 12 + X ^ 13) ∧
    (∀ n : ℕ, 14 < n →
      (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4)
        + 6 * a (n - 5) - a (n - 6)) := by
  sorry

end OMA.S_oeis_a220036
