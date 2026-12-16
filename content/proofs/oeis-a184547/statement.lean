import Mathlib

/-!
# OEIS A184547: the number of (n+2) X 10 binary arrays in which every 3 X 3 subblock has its rows and its columns in lexicographically nondecreasing order satisfies the conjectured g.f., linear recurrence and empirical polynomial formula of the entry

Source: https://oeis.org/A184547 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A184547: Number of (n+2) X 10 binary arrays with each 3 X 3 subblock having rows and columns in lexicographically nondecreasing order.
Offset 1; data 682, 2000, 4837, 10909, 23648, 49489, 99872, 194245, ...
The conjecture, as the entry gives it:
  Conjectures from Colin Barker, Apr 14 2018: G.f.: x*(682 - 5502*x + 20347*x^2 - 44828*x^3 + 64744*x^4 - 63833*x^5 + 43442*x^6 - 20156*x^7 + 6118*x^8 - 1104*x^9 + 91*x^10) / (1 - x)^11. a(n) = 11*a(n-1) - 55*a(n-2) + 165*a(n-3) - 330*a(n-4) + 462*a(n-5) - 462*a(n-6) + 330*a(n-7) - 165*a(n-8) + 55*a(n-9) - 11*a(n-10) + a(n-11) for n>11.
The entry's other formula (R. H. Hardin), also stated here:
  Empirical: a(n) = (1/3628800)*n^10 + (1/48384)*n^9 + (83/120960)*n^8 + (107/8064)*n^7 + (28573/172800)*n^6 + (5323/3840)*n^5 + (1434973/181440)*n^4 + (366371/12096)*n^3 + (2399357/12600)*n^2 + (151541/420)*n + 91.

Formalization notes:
* An array is a map x : Fin (n+2) → Fin 10 → Fin 2 (row i, column j, entries 0 and 1). `a n` counts the
  arrays with n+2 rows and 10 columns that satisfy the condition, so `a n` is the entry's a(n) for n ≥ 1
  (offset 1). `a 0` (two rows, no 3 X 3 subblock) is not a term of the entry and none of the three
  claims below uses it.
* A 3 X 3 subblock is made of three consecutive rows i, i+1, i+2 and three consecutive columns j, j+1, j+2.
  Its rows, read left to right, must be lexicographically nondecreasing from top to bottom, and its
  columns, read top to bottom, lexicographically nondecreasing from left to right (`Lex3` is the
  lexicographic order ≤ on triples of bits, with 0 < 1). Nondecreasing: equal neighbours are allowed.
* The recurrence is stated for every n > 11 (written 12 ≤ n), over ℤ because of the subtractions.
* The g.f. is stated as an identity of formal power series over ℚ for Sum_{n ≥ 1} a(n) x^n: the
  coefficient of x^0 is 0 (offset 1), and division by (1 - x)^11 is multiplication by its inverse.
* The empirical formula is stated for every n ≥ 1, over ℚ.
* The proof file proves the first 11 listed terms a(1..11) = 682, 2000, 4837, 10909, 23648, 49489, 99872, 194245, 364432, 660821, 1160932
  from this definition as controls.
-/

namespace OMA.S_oeis_a184547

/-- Lexicographic order on triples of bits: (a, b, c) ≤ (a', b', c'). -/
def Lex3 (a b c a' b' c' : Fin 2) : Prop :=
  a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c ≤ c')))

/-- Three consecutive rows u, v, w (top to bottom): in each 3 X 3 subblock (columns j, j+1, j+2) the three
rows are lexicographically nondecreasing from top to bottom and the three columns from left to right. -/
def TriOK (u v w : Fin 10 → Fin 2) : Prop :=
  ∀ j j' j'' : Fin 10, (j' : ℕ) = j + 1 → (j'' : ℕ) = j' + 1 →
    Lex3 (u j) (u j') (u j'') (v j) (v j') (v j'') ∧ Lex3 (v j) (v j') (v j'') (w j) (w j') (w j'') ∧
    Lex3 (u j) (v j) (w j) (u j') (v j') (w j') ∧ Lex3 (u j') (v j') (w j') (u j'') (v j'') (w j'')

/-- The condition on an array with L rows: every 3 X 3 subblock (rows i, i+1, i+2) has lexicographically
nondecreasing rows and columns. -/
def Good {L : ℕ} (x : Fin L → Fin 10 → Fin 2) : Prop :=
  ∀ i i' i'' : Fin L, (i' : ℕ) = i + 1 → (i'' : ℕ) = i' + 1 → TriOK (x i) (x i') (x i'')

/-- a(n): the number of such (n+2) X 10 arrays. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {x : Fin (n + 2) → Fin 10 → Fin 2 // Good x}

/-- The conjectured g.f.
x*(682 - 5502*x + 20347*x^2 - 44828*x^3 + 64744*x^4 - 63833*x^5 + 43442*x^6 - 20156*x^7 + 6118*x^8 - 1104*x^9 + 91*x^10) / (1 - x)^11. -/
noncomputable def G : PowerSeries ℚ :=
  (PowerSeries.X * (682 - 5502 * PowerSeries.X + 20347 * PowerSeries.X ^ 2 - 44828 * PowerSeries.X ^ 3 + 64744 * PowerSeries.X ^ 4 - 63833 * PowerSeries.X ^ 5 + 43442 * PowerSeries.X ^ 6 - 20156 * PowerSeries.X ^ 7 + 6118 * PowerSeries.X ^ 8 - 1104 * PowerSeries.X ^ 9 + 91 * PowerSeries.X ^ 10)) * ((1 - PowerSeries.X) ^ 11)⁻¹

/-- The recurrence (n > 11), the g.f. and the empirical polynomial formula (n ≥ 1). -/
theorem main :
    (∀ n : ℕ, 12 ≤ n → (a n : ℤ) = 11 * (a (n - 1) : ℤ) - 55 * (a (n - 2) : ℤ) + 165 * (a (n - 3) : ℤ) - 330 * (a (n - 4) : ℤ) + 462 * (a (n - 5) : ℤ) - 462 * (a (n - 6) : ℤ) + 330 * (a (n - 7) : ℤ) - 165 * (a (n - 8) : ℤ) + 55 * (a (n - 9) : ℤ) - 11 * (a (n - 10) : ℤ) + (a (n - 11) : ℤ)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) = (1 / 3628800) * (n : ℚ) ^ 10 + (1 / 48384) * (n : ℚ) ^ 9 + (83 / 120960) * (n : ℚ) ^ 8 + (107 / 8064) * (n : ℚ) ^ 7 + (28573 / 172800) * (n : ℚ) ^ 6 + (5323 / 3840) * (n : ℚ) ^ 5 + (1434973 / 181440) * (n : ℚ) ^ 4 + (366371 / 12096) * (n : ℚ) ^ 3 + (2399357 / 12600) * (n : ℚ) ^ 2 + (151541 / 420) * (n : ℚ) + 91) := by
  sorry

end OMA.S_oeis_a184547
