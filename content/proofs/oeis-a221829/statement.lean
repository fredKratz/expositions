import Mathlib

/-!
# OEIS A221829: Barker's generating function and closed form

Source: https://oeis.org/A221829 (OEIS Foundation, CC BY-SA 4.0).
Credit: @ceejcake

Entry (R. H. Hardin), offset 1: Number of 2 X n arrays of occupancy after each element moves to
some horizontal, vertical or antidiagonal neighbor, without 2-loops or left turns.
Data: 0, 3, 16, 73, 333, 1519, 6929, 31607, ...
Formula section: Empirical: a(n) = 5*a(n-1) - 2*a(n-2) for n>4.
Conjectures from Colin Barker, Aug 11 2018:
G.f.: x^2*(3 + x - x^2) / (1 - 5*x + 2*x^2).
a(n) = (2^(-4-n)*((5-sqrt(17))^n*(-7+sqrt(17)) + (5+sqrt(17))^n*(7+sqrt(17)))) / sqrt(17)
for n>2.

Formalization notes:
* The board has 2 rows and `n` columns, with one element in every cell. Cells are given by
  (row, column) with rows numbered from the top. The moves are stored column by column:
  `mv j i` is the move of the element in row `i` and column `j`. Each element moves (nobody
  stays) to a neighbouring cell: left `(0, -1)`, right `(0, +1)`, up `(-1, 0)`, down `(+1, 0)`,
  or one of the two antidiagonal steps, up-right `(-1, +1)` and down-left `(+1, -1)`
  (row offset, column offset).
* A choice of moves is valid when every element lands inside the board and, for every element
  A that moves into the cell where an element B starts, the pair is allowed: B's move is not the
  reverse of A's move (no 2-loop), and B does not turn left relative to A, that is
  `dA.row * dB.col - dA.col * dB.row` is not positive (no left turn; this includes 45 degree
  turns involving antidiagonal moves; going straight on and right turns are allowed).
* The occupancy array `occ n mv` gives, for every cell, the number of elements that land there.
  `a n` is the number of distinct occupancy arrays over all valid choices of moves.
  This reading gives a(1) = 0, a(2) = 3, a(3) = 16, a(4) = 73 and reproduces the data of the
  entry.
* The g.f. is Sum_(n >= 1) a(n) x^n (offset 1, so the constant coefficient is 0). Since the
  denominator has constant term 1, the identity is stated as denominator times series equals
  numerator in the formal power series ring over the integers. The closed form is stated in the
  reals for n > 2, with sqrt as `Real.sqrt` and 2^(-4-n) as an integer power.
* `main` is the conjunction of Barker's two conjectures.
-/

namespace OMA.S_oeis_a221829

open PowerSeries

/-- The six moves: horizontal and vertical steps and the two antidiagonal steps. -/
inductive Move
  | left
  | right
  | up
  | down
  | upRight
  | downLeft
  deriving DecidableEq

instance : Fintype Move :=
  Fintype.ofList [.left, .right, .up, .down, .upRight, .downLeft]
    (fun x => by cases x <;> simp)

/-- Row offset of a move (rows are numbered from the top). -/
def Move.dr : Move → ℤ
  | .left => 0
  | .right => 0
  | .up => -1
  | .down => 1
  | .upRight => -1
  | .downLeft => 1

/-- Column offset of a move. -/
def Move.dc : Move → ℤ
  | .left => -1
  | .right => 1
  | .up => 0
  | .down => 0
  | .upRight => 1
  | .downLeft => -1

/-- An element moving by `A` into the starting cell of an element moving by `B` is allowed when
`B` is not the reverse of `A` (no 2-loop) and `B` is not a left turn from `A`. -/
def allowed (A B : Move) : Prop :=
  ¬ (B.dr = -A.dr ∧ B.dc = -A.dc) ∧ A.dr * B.dc - A.dc * B.dr ≤ 0

instance (A B : Move) : Decidable (allowed A B) := by
  unfold allowed; infer_instance

/-- A valid choice of moves on the board with 2 rows and `n` columns; `mv j i` is the move of
the element in row `i` and column `j`. -/
def valid (n : ℕ) (mv : Fin n → Fin 2 → Move) : Prop :=
  (∀ j : Fin n, ∀ i : Fin 2,
    0 ≤ (i : ℤ) + (mv j i).dr ∧ (i : ℤ) + (mv j i).dr < 2 ∧
    0 ≤ (j : ℤ) + (mv j i).dc ∧ (j : ℤ) + (mv j i).dc < n) ∧
  ∀ j : Fin n, ∀ i : Fin 2, ∀ j' : Fin n, ∀ i' : Fin 2,
    (i : ℤ) + (mv j i).dr = i' → (j : ℤ) + (mv j i).dc = j' → allowed (mv j i) (mv j' i')

instance (n : ℕ) : DecidablePred (valid n) := fun mv => by
  unfold valid; infer_instance

/-- The occupancy array: `occ n mv j i` is the number of elements landing in row `i` and
column `j`. -/
def occ (n : ℕ) (mv : Fin n → Fin 2 → Move) (j : Fin n) (i : Fin 2) : ℕ :=
  ∑ j' : Fin n, ∑ i' : Fin 2,
    if (i' : ℤ) + (mv j' i').dr = i ∧ (j' : ℤ) + (mv j' i').dc = j then 1 else 0

/-- A221829(n): the number of distinct occupancy arrays of the board with 2 rows and `n`
columns. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ.filter (valid n)).image (occ n)).card

/-- Barker's conjectures for A221829 (offset 1): the generating function
x^2(3 + x - x^2) / (1 - 5x + 2x^2), and the closed form for n > 2. -/
theorem main :
    (1 - 5 * X + 2 * X ^ 2) * mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      (X ^ 2 * (3 + X - X ^ 2) : PowerSeries ℤ) ∧
    ∀ n : ℕ, 2 < n → (a n : ℝ) =
      (2 : ℝ) ^ (-4 - (n : ℤ)) * ((5 - Real.sqrt 17) ^ n * (-7 + Real.sqrt 17) +
        (5 + Real.sqrt 17) ^ n * (7 + Real.sqrt 17)) / Real.sqrt 17 := by
  sorry

end OMA.S_oeis_a221829
