import Mathlib

/-!
# OEIS A208642: the number of 7 X n 0..1 arrays with new values introduced in row major order and no element equal to more than one of its leftward, upward or right-upward antidiagonal neighbors satisfies Barker's conjectured g.f. and closed form

Source: https://oeis.org/A208642 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A208642: Number of 7 X n 0..1 arrays with new values 0..1 introduced in row major order and no element equal to more than one of its immediate leftward or upward or right-upward antidiagonal neighbors.
Offset 1; data 64, 610, 2552, 7548, 18888, 43284, 94320, 199299, ...
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Jul 05 2018: G.f.: x*(64 + 98*x - 600*x^2 + 402*x^3 + 428*x^4 - 378*x^5 - 144*x^6 + 77*x^7 + 78*x^8 - 8*x^9 - 16*x^10) / ((1 - x)^6*(1 - 2*x)). a(n) = (51480*(-3+2^(1+n)) - 71394*n - 13145*n^2 - 1205*n^3 - 55*n^4 - n^5) / 120 for n>4.

Formalization notes:
* An array is a map x : Fin 7 → Fin n → Fin 2, x i j being the entry in row i and column j (rows numbered
  from the top, columns from the left, entries 0 and 1). `a n` is the number of 7 X n arrays satisfying
  both conditions; it is the entry's a(n) for n ≥ 1 (offset 1).
* The immediate leftward neighbor of x(i,j) is x(i,j-1), its upward neighbor is x(i-1,j) and its
  right-upward antidiagonal neighbor is x(i-1,j+1); a neighbor outside the array does not exist.
  `eqNbrs x i j` is the number of these (at most three) neighbors that lie inside the array and are equal
  to x(i,j). "No element equal to more than one of" them: `Cond x`, the count is at most 1 for every
  element.
* "New values 0..1 introduced in row major order" (`RowMajorNew`): reading the array row by row from the
  top, each row from the left, every value smaller than an entry occurs before that entry. For entries
  0..1 this says that every 1 is preceded by a 0, that is, the first entry x(0,0) is 0.
* The g.f. is stated as the identity A(x) * ((1 - x)^6 * (1 - 2*x)) = x * (64 + 98*x - ... - 16*x^10) of
  formal power series over ℚ, where A(x) = Sum_{n ≥ 1} a(n) x^n (offset 1: the coefficient of x^0 is 0).
  The denominator has constant term 1, so this is the same as A(x) = numerator / denominator.
* The closed form is stated over ℚ for every n > 4, as the entry gives it.
* The entry also lists an empirical recurrence of order 7 (R. H. Hardin); it is not part of Barker's
  conjectures and is not stated here (it follows from the g.f.).
* The proof file proves the listed terms a(1..11) = 64, 610, 2552, 7548, 18888, 43284, 94320, 199299,
  412962, 844943, 1714680 from this definition as controls.
-/

namespace OMA.S_oeis_a208642

open PowerSeries Finset

/-- The values of the array x are introduced in row major order: every value below x(i,j) already
occurs at an earlier position in row major order, in a row i' < i or in row i at a column j' < j. -/
def RowMajorNew {R C K : ℕ} (x : Fin R → Fin C → Fin K) : Prop :=
  ∀ i j, ∀ u : Fin K, u < x i j → ∃ i' j', (i' < i ∨ (i' = i ∧ j' < j)) ∧ x i' j' = u

instance {R C K : ℕ} : DecidablePred (@RowMajorNew R C K) := fun x => by
  unfold RowMajorNew; infer_instance

/-- The number of neighbors of x(i,j), among its leftward neighbor x(i,j-1), its upward neighbor
x(i-1,j) and its right-upward antidiagonal neighbor x(i-1,j+1), that lie inside the array and are
equal to x(i,j). -/
def eqNbrs {R C K : ℕ} (x : Fin R → Fin C → Fin K) (i : Fin R) (j : Fin C) : ℕ :=
  ((univ : Finset (Fin R × Fin C)).filter (fun p =>
    ((p.1 = i ∧ p.2.val + 1 = j.val) ∨ (p.1.val + 1 = i.val ∧ p.2 = j) ∨
      (p.1.val + 1 = i.val ∧ p.2.val = j.val + 1)) ∧ x p.1 p.2 = x i j)).card

/-- No element of x is equal to more than one of its leftward, upward and right-upward antidiagonal
neighbors. -/
def Cond {R C K : ℕ} (x : Fin R → Fin C → Fin K) : Prop :=
  ∀ i j, eqNbrs x i j ≤ 1

instance {R C K : ℕ} : DecidablePred (@Cond R C K) := fun x => by
  unfold Cond; infer_instance

/-- a(n): the number of 7 X n arrays with entries 0..1, with the values introduced in row major order
and no element equal to more than one of its leftward, upward and right-upward antidiagonal neighbors. -/
def a (n : ℕ) : ℕ :=
  ((univ : Finset (Fin 7 → Fin n → Fin 2)).filter (fun x => Cond x ∧ RowMajorNew x)).card

/-- Barker's conjectures: the g.f. and the closed form (n > 4). -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - X) ^ 6 * (1 - 2 * X)) =
      X * (64 + 98 * X - 600 * X ^ 2 + 402 * X ^ 3 + 428 * X ^ 4 - 378 * X ^ 5 - 144 * X ^ 6 + 77 * X ^ 7 + 78 * X ^ 8 - 8 * X ^ 9 - 16 * X ^ 10) ∧
    ∀ n : ℕ, 4 < n → (a n : ℚ) = (51480 * (-3 + 2 ^ (1 + n)) - 71394 * n - 13145 * n ^ 2 - 1205 * n ^ 3 - 55 * n ^ 4 - n ^ 5) / 120 := by
  sorry

end OMA.S_oeis_a208642
