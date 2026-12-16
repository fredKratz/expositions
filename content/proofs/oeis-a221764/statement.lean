import Mathlib

/-!
# A221764: Number of n X 3 arrays of occupancy after each element moves to some horizontal or vertical neighbor, without 2-loops or left turns.

Source: https://oeis.org/A221764

The sequence is due to R. H. Hardin (Jan 25 2013); it is column 3 of A221768.

Conjectures from Colin Barker, Aug 10 2018, quoted verbatim from the entry:
* "G.f.: x^2*(3 - 8*x + 6*x^2) / ((1 - x)^2*(1 - 6*x + x^2))."
* "a(n) = (40+sqrt(2)*((81-56*sqrt(2))*(3+2*sqrt(2))^n - (3-2*sqrt(2))^n*(81+56*sqrt(2))) - 8*(1+n)) / 32."

The entry also lists Hardin's "Empirical: a(n) = 8*a(n-1) - 14*a(n-2) + 8*a(n-3) - a(n-4)."; that recurrence is not
part of this statement, which states Barker's two conjectures only.

Formalization notes:
* Offset 1, as in the entry (data: 0, 3, 16, 92, 536, 3125, ...). The value `a 0` (it counts the empty
  array once) is never used: the g.f. has coefficient 0 at x^0, and the closed form is stated
  for n ≥ 1 only.
* The cells of the n X 3 array are the pairs `(i, j)`, `Cell n := Fin n × Fin 3`: `i` is the row (rows numbered from top to bottom) and `j` the
  column (columns numbered from left to right). Every cell holds one
  element. A choice of moves is a map `m : Cell n → Cell n`: the element of the cell `c` ends in
  the cell `m c`.
* Offsets are taken as integers, (row offset, column offset) = (`dr c d`, `dc c d`). The allowed
  moves (`Moves`) are the horizontal neighbours `(0, 1)`, `(0, -1)` and the vertical neighbours `(1, 0)`,
  `(-1, 0)`. Only cells inside the array can be reached.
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
  0, 3, 16 for n = 1, 2, 3, and a transfer-matrix count of the same definitions gives all 21 listed
  terms.
* The g.f. is the ordinary one, Sum_{n>=1} a(n) x^n, stated as an identity of formal power series
  over `ℚ` with the denominator `(1 - x)^2 (1 - 6x + x^2)` cleared (it has constant coefficient 1, so it is
  invertible). The coefficient of x^0 is 0 since the sequence starts at n = 1.
* the closed form is stated in `ℝ` for every n ≥ 1, with `sqrt` the real square root `Real.sqrt`.
-/

namespace OMA.S_oeis_a221764

/-- The cells of an n X 3 array: `(i, j)` is the cell in row `i` (rows numbered from top to
bottom) and column `j` (columns numbered from left to right). -/
abbrev Cell (n : ℕ) := Fin n × Fin 3

/-- The row offset from the cell `c` to the cell `d` (positive downwards). -/
def dr {n : ℕ} (c d : Cell n) : ℤ := (d.1 : ℤ) - c.1

/-- The column offset from the cell `c` to the cell `d` (positive to the right). -/
def dc {n : ℕ} (c d : Cell n) : ℤ := (d.2 : ℤ) - c.2

/-- The allowed moves, as offsets (row offset, column offset). -/
def Moves : Finset (ℤ × ℤ) := {(0, 1), (0, -1), (1, 0), (-1, 0)}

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

/-- A221764(n): the number of distinct occupancy arrays `occ m`, over all valid choices of
moves `m` on the n X 3 array. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun m : Cell n → Cell n => Valid m)).image occ).card

open PowerSeries in
/-- Barker's conjectures: the generating function
`x^2(3 - 8x + 6x^2)/((1 - x)^2 (1 - 6x + x^2))`, and the closed form
`a(n) = (40 + √2((81 - 56√2)(3 + 2√2)^n - (3 - 2√2)^n (81 + 56√2)) - 8(1 + n)) / 32` for `n ≥ 1`. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) ^ 2 * (1 - 6 * X + X ^ 2)) = X ^ 2 * (3 - 8 * X + 6 * X ^ 2) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      (40 + Real.sqrt 2 * ((81 - 56 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) ^ n -
        (3 - 2 * Real.sqrt 2) ^ n * (81 + 56 * Real.sqrt 2)) - 8 * (1 + n)) / 32) := by
  sorry

end OMA.S_oeis_a221764
