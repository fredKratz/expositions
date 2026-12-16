import Mathlib

/-!
# OEIS A226867: Hardin's empirical degree-11 formula and Barker's conjectured g.f. and recurrence for the number of n X 3 arrays of 2 X 2 determinants of sorted (n+1) X 4 binary arrays

Source: https://oeis.org/A226867 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A226867: Number of n X 3 (-1,0,1) arrays of determinants of 2 X 2 subblocks of some
(n+1) X 4 binary array with rows and columns of the latter in lexicographically nondecreasing
order. Offset 1; data 7, 37, 187, 792, 2866, 9136, 26267, 69311, 170084, 392159, ...

The conjectures, as the entry gives them:
  R. H. Hardin (author of the entry):
    Empirical: a(n) = (1/2217600)*n^11 - (1/403200)*n^10 + (11/48384)*n^9 - (1/1344)*n^8
    + (947/50400)*n^7 + (701/57600)*n^6 - (1447/80640)*n^5 + (7159/2688)*n^4
    - (2391281/302400)*n^3 + (1074793/50400)*n^2 - (204143/9240)*n + 14 for n>1.
  Conjectures from Colin Barker, Sep 06 2018:
    G.f.: x*(7 - 47*x + 205*x^2 - 550*x^3 + 1029*x^4 - 1353*x^5 + 1280*x^6 - 857*x^7 + 409*x^8
    - 136*x^9 + 34*x^10 - 2*x^11 - x^12) / (1 - x)^12.
    a(n) = 12*a(n-1) - 66*a(n-2) + 220*a(n-3) - 495*a(n-4) + 792*a(n-5) - 924*a(n-6)
    + 792*a(n-7) - 495*a(n-8) + 220*a(n-9) - 66*a(n-10) + 12*a(n-11) - a(n-12) for n>13.

Formalization notes:
* Offset 1, as in the entry. `a 0` (one row, hence the empty array of determinants, counted
  once) is never used: the two formulas are stated for the ranges the entry gives (n > 1 and
  n > 13), and the g.f. has coefficient 0 at x^0.
* An (n+1) X 4 binary array is a function `A : Fin (n + 1) → Fin 4 → Fin 2`: `A i j` is the
  entry in row `i` (counted from the top) and column `j` (counted from the left), and `Fin 2`
  carries the order 0 < 1.
* "Rows and columns of the latter in lexicographically nondecreasing order" is read as: the
  rows, each a word read left to right, are in lexicographically nondecreasing order from top to
  bottom (`Monotone (fun i => toLex (A i))`), and the columns, each a word read top to bottom,
  are in lexicographically nondecreasing order from left to right
  (`Monotone (fun j => toLex (fun i => A i j))`). `toLex` puts Mathlib's lexicographic order
  `Pi.Lex` on words: the first position where two words differ decides.
* "Determinants of 2 X 2 subblocks": the 2 X 2 subblocks are the blocks of two adjacent rows
  `i, i + 1` and two adjacent columns `j, j + 1`; there are n X 3 of them, and the array of
  determinants has at `(i, j)` the integer
  `A i j * A (i+1) (j+1) - A i (j+1) * A (i+1) j`, which lies in {-1, 0, 1} (`detArr`, an array
  `Fin n → Fin 3 → ℤ`). Taking the opposite sign for the determinant would not change the count.
* `a n` is the number of distinct n X 3 arrays of determinants obtained from the sorted
  (n+1) X 4 binary arrays ("some ... array" is read as "there is an array"): the cardinality of
  the image of `detArr` on the sorted arrays.
* Check of this reading against the entry: enumerating all 2^(4(n+1)) binary arrays for
  n = 1, 2, 3, 4 and applying these definitions literally gives 7, 37, 187, 792, the entry's
  first four terms.
* Hardin's formula is stated over `ℚ` for all n > 1, Barker's recurrence over `ℤ` for all
  n > 13, both with the entry's ranges.
* The g.f. is the ordinary generating function Sum_{n>=1} a(n)*x^n. It is stated as an identity
  of formal power series over `ℚ` after multiplying both sides by `(1 - x)^12`, which is
  invertible as a power series (constant coefficient 1), so nothing is lost.
* Controls proved in the proof file from the definition `a`: a(1) = 7, a(2) = 37, a(3) = 187,
  a(4) = 792, a(5) = 2866, a(6) = 9136, a(7) = 26267, a(8) = 69311.
-/

namespace OMA.S_oeis_a226867

/-- The rows of `A`, read left to right, are in lexicographically nondecreasing order from top
to bottom, and the columns of `A`, read top to bottom, are in lexicographically nondecreasing
order from left to right. -/
def Sorted {m : ℕ} (A : Fin m → Fin 4 → Fin 2) : Prop :=
  Monotone (fun i => toLex (A i)) ∧ Monotone (fun j => toLex (fun i => A i j))

/-- The n X 3 array of the determinants of the 2 X 2 subblocks of an (n+1) X 4 array: at
`(i, j)` the determinant of the block of the rows `i, i + 1` and the columns `j, j + 1`. -/
def detArr {n : ℕ} (A : Fin (n + 1) → Fin 4 → Fin 2) (i : Fin n) (j : Fin 3) : ℤ :=
  ((A i.castSucc j.castSucc).val : ℤ) * ((A i.succ j.succ).val : ℤ) -
    ((A i.castSucc j.succ).val : ℤ) * ((A i.succ j.castSucc).val : ℤ)

/-- A226867(n): the number of distinct n X 3 arrays of determinants of 2 X 2 subblocks of the
sorted (n+1) X 4 binary arrays. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun A : Fin (n + 1) → Fin 4 → Fin 2 => Sorted A)).image
    (fun A => detArr A)).card

open PowerSeries in
/-- Hardin's empirical formula (n > 1), Barker's g.f., and Barker's recurrence (n > 13). -/
theorem main :
    (∀ n : ℕ, 1 < n →
      (a n : ℚ) = (1 / 2217600) * (n : ℚ) ^ 11 - (1 / 403200) * (n : ℚ) ^ 10 +
        (11 / 48384) * (n : ℚ) ^ 9 - (1 / 1344) * (n : ℚ) ^ 8 + (947 / 50400) * (n : ℚ) ^ 7 +
        (701 / 57600) * (n : ℚ) ^ 6 - (1447 / 80640) * (n : ℚ) ^ 5 +
        (7159 / 2688) * (n : ℚ) ^ 4 - (2391281 / 302400) * (n : ℚ) ^ 3 +
        (1074793 / 50400) * (n : ℚ) ^ 2 - (204143 / 9240) * (n : ℚ) + 14) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 12 =
        X * (7 - 47 * X + 205 * X ^ 2 - 550 * X ^ 3 + 1029 * X ^ 4 - 1353 * X ^ 5 +
          1280 * X ^ 6 - 857 * X ^ 7 + 409 * X ^ 8 - 136 * X ^ 9 + 34 * X ^ 10 - 2 * X ^ 11 -
          X ^ 12) ∧
    (∀ n : ℕ, 13 < n →
      (a n : ℤ) = 12 * a (n - 1) - 66 * a (n - 2) + 220 * a (n - 3) - 495 * a (n - 4) +
        792 * a (n - 5) - 924 * a (n - 6) + 792 * a (n - 7) - 495 * a (n - 8) +
        220 * a (n - 9) - 66 * a (n - 10) + 12 * a (n - 11) - a (n - 12)) := by
  sorry

end OMA.S_oeis_a226867
