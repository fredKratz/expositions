import Mathlib

/-!
# A221788: Number of 3 X n arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without 2-loops or left turns.

Source: https://oeis.org/A221788

The sequence is due to R. H. Hardin (Jan 25 2013); it is row 3 of A221787.

Conjectures from Colin Barker, Aug 10 2018, quoted verbatim from the entry:
* "G.f.: x^4*(5 - 16*x + 20*x^2) / ((1 - x)^2*(1 - 6*x + x^2))."
* "a(n) = (408 + sqrt(2)*((10041-7100*sqrt(2))*(3+2*sqrt(2))^n - (3-2*sqrt(2))^n*(10041+7100*sqrt(2))) - 72*(1+n)) / 32 for n>2."

The entry also lists Hardin's "Empirical: a(n) = 8*a(n-1) - 14*a(n-2) + 8*a(n-3) - a(n-4) for n>6."; that recurrence is not
part of this statement, which states Barker's two conjectures only.

Formalization notes:
* Offset 1, as in the entry (data: 0, 0, 0, 5, 24, 142, ...). The value `a 0` (it counts the empty
  array once) is never used: the g.f. has coefficient 0 at x^0, and the closed form is stated
  for n ≥ 3 only.
* The cells of the 3 X n array are the pairs `(i, j)`, `Cell n := Fin 3 × Fin n`: `i` is the row (rows numbered from top to bottom) and `j` the
  column (columns numbered from left to right); the array has 3 rows and n columns. Every cell holds one
  element. A choice of moves is a map `m : Cell n → Cell n`: the element of the cell `c` ends in
  the cell `m c`.
* Offsets are taken as integers, (row offset, column offset) = (`dr c d`, `dc c d`). The allowed
  moves (`Moves`) are the horizontal neighbours `(0, 1)`, `(0, -1)` and the antidiagonal neighbours `(-1, 1)`
  (up-right) and `(1, -1)` (down-left). Only cells inside the array can be reached.
* Every element moves (none stays put), so each cell `d` has an element moving out of it, to
  `m d`. A 2-loop is a pair of elements exchanging their cells: `m (m c) = c`. A left turn is
  an element moving from `c` into `d = m c` while the element of `d` moves out to `e = m d`,
  with the step `d → e` turning counterclockwise relative to the step `c → d` by an angle
  strictly between 0 and 180 degrees, as seen on the array printed with the first row at the
  top. With the column as x-coordinate and minus the row as y-coordinate, this is the condition
  that the cross product of the two steps is positive:
  `dr c d * dc d e - dc c d * dr d e > 0` (`LeftTurn`). Going straight on has cross product 0.
  `Valid m` says that every move is allowed and that there is no 2-loop and no left turn (every
  element moving into a cell is checked against the element moving out of it).
* The occupancy array of `m` gives each cell `x` the number of elements that end in `x`,
  `occ m x = #{c | m c = x}`.
* `a n` is the number of distinct occupancy arrays `occ m` over all valid `m`. Arrays are
  labelled: they are not identified up to symmetry.
* This reading reproduces the data: enumerating all maps `m` with exactly these definitions gives
  0, 0, 0, 5, 24, 142 for n = 1, ..., 6, and a transfer-matrix count of the same definitions gives all 23 listed
  terms.
* The g.f. is the ordinary one, Sum_{n>=1} a(n) x^n, stated as an identity of formal power series
  over `ℚ` with the denominator `(1 - x)^2 (1 - 6x + x^2)` cleared (it has constant coefficient 1, so it is
  invertible). The coefficient of x^0 is 0 since the sequence starts at n = 1.
* the closed form is stated in `ℝ` for every n > 2, as in the entry (it fails for n = 1, 2), with `sqrt` the real square root `Real.sqrt`.
-/

namespace OMA.S_oeis_a221788

/-- The cells of an 3 X n array: `(i, j)` is the cell in row `i` (rows numbered from top to
bottom) and column `j` (columns numbered from left to right). -/
abbrev Cell (n : ℕ) := Fin 3 × Fin n

/-- The row offset from the cell `c` to the cell `d` (positive downwards). -/
def dr {n : ℕ} (c d : Cell n) : ℤ := (d.1 : ℤ) - c.1

/-- The column offset from the cell `c` to the cell `d` (positive to the right). -/
def dc {n : ℕ} (c d : Cell n) : ℤ := (d.2 : ℤ) - c.2

/-- The allowed moves, as offsets (row offset, column offset). -/
def Moves : Finset (ℤ × ℤ) := {(0, 1), (0, -1), (-1, 1), (1, -1)}

/-- The step `d → e` turns left (counterclockwise, as seen on the printed array) relative to the
step `c → d`: in the coordinates (column, minus row) the cross product of the two steps is
positive. -/
def LeftTurn {n : ℕ} (c d e : Cell n) : Prop :=
  0 < dr c d * dc d e - dc c d * dr d e

/-- Every element moves to an allowed cell, and there is no 2-loop and no left turn. -/
def Valid {n : ℕ} (m : Cell n → Cell n) : Prop :=
  (∀ c, (dr c (m c), dc c (m c)) ∈ Moves) ∧ (∀ c, m (m c) ≠ c) ∧
    (∀ c, ¬ LeftTurn c (m c) (m (m c)))

/-- The occupancy array of `m`: the number of elements that end in the cell `x`. -/
def occ {n : ℕ} (m : Cell n → Cell n) (x : Cell n) : ℕ :=
  (Finset.univ.filter (fun c => m c = x)).card

/-- A221788(n): the number of distinct occupancy arrays `occ m`, over all valid choices of
moves `m` on the 3 X n array. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun m : Cell n → Cell n => Valid m)).image occ).card

open PowerSeries in
/-- Barker's conjectures: the generating function
`x^4(5 - 16x + 20x^2)/((1 - x)^2 (1 - 6x + x^2))`, and the closed form
`a(n) = (408 + √2((10041 - 7100√2)(3 + 2√2)^n - (3 - 2√2)^n (10041 + 7100√2)) - 72(1 + n)) / 32`
for `n > 2`. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) ^ 2 * (1 - 6 * X + X ^ 2)) = X ^ 4 * (5 - 16 * X + 20 * X ^ 2) ∧
    (∀ n : ℕ, 2 < n → (a n : ℝ) =
      (408 + Real.sqrt 2 * ((10041 - 7100 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) ^ n -
        (3 - 2 * Real.sqrt 2) ^ n * (10041 + 7100 * Real.sqrt 2)) - 72 * (1 + n)) / 32) := by
  sorry

end OMA.S_oeis_a221788
