import Mathlib

/-!
# A250883: Number of (6+1) X (n+1) 0..3 arrays with nondecreasing x(i,j)-x(i,j-1) in the i direction and nondecreasing x(i,j)+x(i-1,j) in the j direction.

Source: https://oeis.org/A250883
Credit: @Salofe

Conjectures from Colin Barker, Nov 22 2018 (the entry is by R. H. Hardin, Nov 28 2014; offset 1,
data 155080, 553736, 1350002, 2681528, 4685964, ...):
* "G.f.: 2*x*(77540 - 33292*x + 32769*x^2 - 8192*x^3) / (1 - x)^4."
* "a(n) = 4*a(n-1) - 6*a(n-2) + 4*a(n-3) - a(n-4) for n>4."

Formalization notes:
* An array is `x : Fin 7 → Fin (n + 1) → Fin 4`: `x i j` is the entry x(i,j) in row `i`
  (0..6, seven rows) and column `j` (0..n, n+1 columns), with value 0, 1, 2 or 3. Entries are
  compared as integers. Arrays are counted as labelled objects (no symmetry is factored out).
* Nondecreasing along a line means that each term is at most the next one, so both conditions
  only compare neighbouring rows `i`, `i+1` (`i < 6`) and neighbouring columns `j`, `j+1`
  (`j < n`); in Lean row `i` is `i.castSucc`, row `i+1` is `i.succ`, and likewise for columns.
* "nondecreasing x(i,j)-x(i,j-1) in the i direction": for each column pair (j, j+1), the
  difference between the two columns does not decrease from row i to row i+1:
  x(i,j+1) - x(i,j) ≤ x(i+1,j+1) - x(i+1,j).
* "nondecreasing x(i,j)+x(i-1,j) in the j direction": for each row pair (i, i+1), the sum of
  the two rows does not decrease from column j to column j+1:
  x(i,j) + x(i+1,j) ≤ x(i,j+1) + x(i+1,j+1).
* Offset 1: the sequence starts at n = 1. The recurrence is stated for n > 4 (as in the entry,
  over ℤ), and the generating function is the formal power series Sum_{n ≥ 1} a(n) x^n over ℚ
  (constant coefficient 0; the value `a 0` of the definition is not used there), with the
  division by (1 - x)^4 written as a product.
* `main` is the conjunction of Barker's two conjectures, the problem posed by the site; the
  entry's empirical cubic (by Hardin) is not part of it.
-/

namespace OMA.S_oeis_a250883

/-- The two conditions of the title for an array `x` with 7 rows and `n + 1` columns:
(difference) x(i,j+1) - x(i,j) ≤ x(i+1,j+1) - x(i+1,j) and
(sum) x(i,j) + x(i+1,j) ≤ x(i,j+1) + x(i+1,j+1), for all rows `i < 6` and columns `j < n`. -/
def IsValid (n : ℕ) (x : Fin 7 → Fin (n + 1) → Fin 4) : Prop :=
  (∀ i : Fin 6, ∀ j : Fin n,
      ((x i.castSucc j.succ : ℕ) : ℤ) - (x i.castSucc j.castSucc : ℕ) ≤
        ((x i.succ j.succ : ℕ) : ℤ) - (x i.succ j.castSucc : ℕ)) ∧
    (∀ i : Fin 6, ∀ j : Fin n,
      ((x i.castSucc j.castSucc : ℕ) : ℤ) + (x i.succ j.castSucc : ℕ) ≤
        ((x i.castSucc j.succ : ℕ) : ℤ) + (x i.succ j.succ : ℕ))

/-- a(n): the number of 7 X (n+1) arrays with entries in 0..3 satisfying both conditions. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin 7 → Fin (n + 1) → Fin 4 // IsValid n x}

/-- Barker's generating function and Barker's recurrence. -/
theorem main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - PowerSeries.X) ^ 4 =
      2 * PowerSeries.X * (77540 - 33292 * PowerSeries.X + 32769 * PowerSeries.X ^ 2 -
        8192 * PowerSeries.X ^ 3) ∧
    (∀ n : ℕ, 4 < n →
      (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)) := by
  sorry

end OMA.S_oeis_a250883
