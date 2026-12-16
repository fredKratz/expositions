import Mathlib

/-!
# A225895: Number of n X 3 binary arrays whose sum with another n X 3 binary array containing no more than a single 1 has rows and columns in lexicographically nondecreasing order.

Source: https://oeis.org/A225895 (OEIS Foundation, CC BY-SA 4.0)
Credit: @marcusbuffett

Entry A225895 (R. H. Hardin), offset 1.
Data: 7, 33, 145, 545, 1770, 5052, 12910, 30055, 64701, 130387, ...
Formula section:
  Empirical: a(n) = (1/3360)*n^8 + (3/560)*n^7 + (5/144)*n^6 + (7/120)*n^5 + (761/1440)*n^4 + (81/80)*n^3 + (122/63)*n^2 + (89/210)*n + 3.
  Conjectures from Colin Barker, Sep 05 2018: (Start)
  G.f.: x*(7 - 30*x + 100*x^2 - 160*x^3 + 195*x^4 - 162*x^5 + 82*x^6 - 23*x^7 + 3*x^8) / (1 - x)^9.
  a(n) = 9*a(n-1) - 36*a(n-2) + 84*a(n-3) - 126*a(n-4) + 126*a(n-5) - 84*a(n-6) + 36*a(n-7) - 9*a(n-8) + a(n-9) for n>9.
  (End)

Formalization notes (the same reading as the merged statements of the n X 2 members of this
family, A225894 and A225976, by @Volkopat):
* An n X 3 binary array A is valid when there is another n X 3 binary array B containing no more
  than 1 entry equal to 1 (the sum of all entries of B is at most 1) such that the entrywise
  sum M = A + B, with entries in 0..2, has rows and columns in lexicographically nondecreasing
  order: each row is lexicographically at most the next row, and column 0 is at most column 1,
  which is at most column 2, with columns read from the top row down.
* `lexRow3` is the lexicographic order on rows of length 3 and `lexCol` the lexicographic order on
  columns of length n.
* a n is the number of valid n X 3 binary arrays A (offset 1, with a 0 = 0). This reading
  reproduces all 28 listed terms of the entry: checked by a subset-construction transfer
  evaluation of exactly this definition and by brute force over all pairs (A, B) for n = 1, 2.
* The g.f. is stated as A(x) (1 - x)^9 = N(x) in Q[[x]] with A(x) = Sum_{n >= 0} a(n) x^n, which is
  equivalent to the quotient form because 1 - x is a unit. The recurrence is stated in the
  integers for every n > 9, the range given in the entry.
* `main` is the conjunction of Barker's two conjectures; the empirical polynomial is not part of it.
-/

namespace OMA.S_oeis_a225895

/-- Lexicographic order on rows of length 3. -/
def lexRow3 (a0 a1 a2 b0 b1 b2 : ℕ) : Prop :=
  a0 < b0 ∨ (a0 = b0 ∧ (a1 < b1 ∨ (a1 = b1 ∧ a2 ≤ b2)))

/-- Lexicographic order on columns of length n, read from the top row down. -/
def lexCol (n : ℕ) (f g : Fin n → ℕ) : Prop :=
  f = g ∨ ∃ r : Fin n, (∀ j : Fin n, j.1 < r.1 → f j = g j) ∧ f r < g r

/-- The rows and the columns of the n X 3 array M are in lexicographically nondecreasing order. -/
def isLexValid (n : ℕ) (M : Fin n → Fin 3 → ℕ) : Prop :=
  (∀ r : Fin (n - 1), lexRow3 (M ⟨r.1, by omega⟩ 0) (M ⟨r.1, by omega⟩ 1) (M ⟨r.1, by omega⟩ 2)
      (M ⟨r.1 + 1, by omega⟩ 0) (M ⟨r.1 + 1, by omega⟩ 1) (M ⟨r.1 + 1, by omega⟩ 2)) ∧
    lexCol n (fun r => M r 0) (fun r => M r 1) ∧ lexCol n (fun r => M r 1) (fun r => M r 2)

/-- A is valid: its sum with some binary array B containing at most 1 ones is lexicographically
sorted by rows and by columns. -/
def isValid (n : ℕ) (A : Fin n → Fin 3 → Fin 2) : Prop :=
  ∃ B : Fin n → Fin 3 → Fin 2,
    (∑ r : Fin n, ∑ c : Fin 3, (B r c).1) ≤ 1 ∧
    isLexValid n (fun r c => (A r c).1 + (B r c).1)

instance (n : ℕ) (A : Fin n → Fin 3 → Fin 2) : Decidable (isValid n A) := by
  unfold isValid isLexValid lexRow3 lexCol
  infer_instance

/-- A225895(n), with a 0 = 0. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else Fintype.card {A : Fin n → Fin 3 → Fin 2 // isValid n A}

/-- Barker's conjectures: the g.f. and the recurrence. -/
theorem main :
    (PowerSeries.mk fun n => (a n : ℚ)) * (1 - PowerSeries.X) ^ 9 =
      PowerSeries.X * (7 - 30 * PowerSeries.X + 100 * PowerSeries.X ^ 2 - 160 * PowerSeries.X ^ 3 + 195 * PowerSeries.X ^ 4 - 162 * PowerSeries.X ^ 5 + 82 * PowerSeries.X ^ 6 - 23 * PowerSeries.X ^ 7 + 3 * PowerSeries.X ^ 8) ∧
    ∀ n : ℕ, 9 < n → (a n : ℤ) = 9 * (a (n - 1) : ℤ) - 36 * (a (n - 2) : ℤ) + 84 * (a (n - 3) : ℤ) - 126 * (a (n - 4) : ℤ) + 126 * (a (n - 5) : ℤ) - 84 * (a (n - 6) : ℤ) + 36 * (a (n - 7) : ℤ) - 9 * (a (n - 8) : ℤ) + (a (n - 9) : ℤ) := by
  sorry

end OMA.S_oeis_a225895
