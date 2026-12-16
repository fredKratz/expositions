import Mathlib

/-!
# OEIS A165392: Recurrence, generating function, and closed form for slanted 2 X n 1..4 arrays with connected color classes and max same-color degree 2

Source: https://oeis.org/A165392 (OEIS Foundation, CC BY-SA 4.0).
Credit: @VestigeClub

Entry A165392 (R. H. Hardin, Sep 18 2009), offset 2:
Number of slanted 2 X n (i=1..2) X (j=i..n+i-1) 1..4 arrays with all 1s connected, all 2s
connected, all 3s connected, all 4s connected, 1 in the upper left corner, 2 in the upper right
corner, 3 in the lower left corner, 4 in the lower right corner, and with no element having more
than 2 neighbors with the same value.
Data: 1, 9, 33, 65, 101, 146, 199, 260, 329, 406, 491, ...

Formula section conjectures:
* Empirical: a(n) = 3*a(n-1) - 3*a(n-2) + a(n-3) for n >= 9.
* Conjectures from Colin Barker, Feb 26 2018:
  G.f.: x^2*(1 + 6*x + 9*x^2 - 8*x^3 - 4*x^4 + 5*x^5 - x^6) / (1 - x)^3.
  a(n) = 4*n^2 - 7*n - 1 for n > 5.

Formalization notes:
* The slanted 2 X n board has 2 rows (`i : Fin 2`, 0 = top, 1 = bottom) and n cells per row
  (`k : Fin n`), where cell `(i, k)` sits at absolute grid coordinates `(row = i, col = i + k)`.
* Two cells `u, v : Fin 2 × Fin n` are orthogonally adjacent (`Adj u v`) iff their Manhattan
  distance in absolute coordinates equals 1.
* Array entries 1..4 are encoded as `Fin 4` values 0, 1, 2, 3.
* `ClassConnected f c` requires any two cells of color `c` to be connected by a path of
  orthogonally adjacent cells all having color `c`.
* `CornersOK f` places 1, 2, 3, 4 (encoded as 0, 1, 2, 3) at upper left `(0, 0)`, upper right
  `(0, n - 1)`, lower left `(1, 0)`, and lower right `(1, n - 1)`.
* `DegOK f` requires every cell to have at most 2 orthogonally adjacent neighbors of the same
  value.
* `theorem main` states the conjunction of all three conjectures: the empirical recurrence over ℤ
  for `n ≥ 9`, the generating function identity over ℚ (offset 2, coefficients 0 for `n < 2`),
  and Barker's closed form over ℤ for `n > 5`.
-/

namespace OMA.S_oeis_a165392

open PowerSeries

/-- Orthogonal adjacency on the slanted `2 × n` board: cell `(i, k)` lies at `(i, i + k)`. -/
def Adj {n : ℕ} (u v : Fin 2 × Fin n) : Prop :=
  ((u.1 : ℤ) - v.1).natAbs + (((u.1 : ℤ) + u.2) - ((v.1 : ℤ) + v.2)).natAbs = 1

instance {n : ℕ} (u v : Fin 2 × Fin n) : Decidable (Adj u v) := by
  unfold Adj; infer_instance

/-- All cells holding color `c` induce a connected subgraph under `Adj`. -/
def ClassConnected {n : ℕ} (f : Fin 2 × Fin n → Fin 4) (c : Fin 4) : Prop :=
  ∀ u v : Fin 2 × Fin n, f u = c → f v = c →
    Relation.ReflTransGen (fun x y => Adj x y ∧ f x = c ∧ f y = c) u v

/-- Upper left = 1, upper right = 2, lower left = 3, lower right = 4 (encoded as 0, 1, 2, 3). -/
def CornersOK {n : ℕ} (f : Fin 2 × Fin n → Fin 4) : Prop :=
  ∀ u : Fin 2 × Fin n,
    (u.1 = 0 → u.2.val = 0 → f u = 0) ∧
    (u.1 = 0 → u.2.val = n - 1 → f u = 1) ∧
    (u.1 = 1 → u.2.val = 0 → f u = 2) ∧
    (u.1 = 1 → u.2.val = n - 1 → f u = 3)

/-- Number of orthogonal neighbors of `u` having the same color as `u`. -/
def SameNbrs {n : ℕ} (f : Fin 2 × Fin n → Fin 4) (u : Fin 2 × Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin 2 × Fin n)).filter (fun v => Adj u v ∧ f v = f u)).card

/-- No element has more than 2 orthogonal neighbors with the same value. -/
def DegOK {n : ℕ} (f : Fin 2 × Fin n → Fin 4) : Prop :=
  ∀ u : Fin 2 × Fin n, SameNbrs f u ≤ 2

/-- Combined validity predicate for A165392. -/
def IsCounted {n : ℕ} (f : Fin 2 × Fin n → Fin 4) : Prop :=
  (∀ c : Fin 4, ClassConnected f c) ∧ CornersOK f ∧ DegOK f

/-- A165392(n): number of valid slanted `2 × n` 1..4 arrays. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {f : Fin 2 × Fin n → Fin 4 // IsCounted f}

/-- Empirical recurrence and Colin Barker's g.f. and closed form conjectures for A165392. -/
theorem main :
    (∀ n : ℕ, 9 ≤ n →
      (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)) ∧
    PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 3 =
      X ^ 2 * (1 + 6 * X + 9 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4 + 5 * X ^ 5 - X ^ 6) ∧
    (∀ n : ℕ, 5 < n →
      (a n : ℤ) = 4 * (n : ℤ) ^ 2 - 7 * (n : ℤ) - 1) := by
  sorry

end OMA.S_oeis_a165392
