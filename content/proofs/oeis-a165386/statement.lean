import Mathlib

/-!
# OEIS A165386: Recurrence, generating function, and closed form for slanted 3 X n 1..4 arrays with connected color classes

Source: https://oeis.org/A165386 (OEIS Foundation, CC BY-SA 4.0).
Credit: @VestigeClub

Entry A165386 (R. H. Hardin, Sep 18 2009), offset 2:
Number of slanted 3 X n (i=1..3) X (j=i..n+i-1) 1..4 arrays with all 1s connected, all 2s
connected, all 3s connected, all 4s connected, 1 in the upper left corner, 2 in the upper right
corner, 3 in the lower left corner, and 4 in the lower right corner.
Data: 3, 40, 305, 1622, 6868, 25036, 82224, 250208, 718536, ...

Formula section conjectures:
* Empirical: a(n) = 12*a(n-1) - 63*a(n-2) + 190*a(n-3) - 363*a(n-4) + 456*a(n-5) - 377*a(n-6)
  + 198*a(n-7) - 60*a(n-8) + 8*a(n-9) for n >= 13.
* Conjectures from Colin Barker, Feb 26 2018:
  G.f.: x^2*(3 + 4*x + 14*x^2 - 88*x^3 + 108*x^4 + 8*x^5 - 98*x^6 + 60*x^7 + 9*x^8 - 16*x^9
  + 4*x^10) / ((1 - x)^6*(1 - 2*x)^3).
  a(n) = (-314880 + 315315*2^n - (139264 + 79785*2^n)*n + 5*(-5248 + 1323*2^n)*n^2
  - 3280*n^3 - 160*n^4 - 16*n^5) / 240 for n > 3.

Formalization notes:
* The slanted 3 X n board has 3 rows (`i : Fin 3`, 0 = top, 2 = bottom) and n cells per row
  (`k : Fin n`), where cell `(i, k)` sits at absolute grid coordinates `(row = i, col = i + k)`.
* Two cells `u, v : Fin 3 × Fin n` are orthogonally adjacent (`Adj u v`) iff their Manhattan
  distance in absolute coordinates equals 1.
* Array entries 1..4 are encoded as `Fin 4` values 0, 1, 2, 3.
* `ClassConnected f c` requires any two cells of color `c` to be connected by a path of
  orthogonally adjacent cells all having color `c`.
* `CornersOK f` places 1, 2, 3, 4 (encoded as 0, 1, 2, 3) at upper left `(0, 0)`, upper right
  `(0, n - 1)`, lower left `(2, 0)`, and lower right `(2, n - 1)`.
* `theorem main` states the conjunction of all three conjectures: the empirical recurrence over ℤ
  for `n ≥ 13`, the generating function identity over ℚ (offset 2, coefficients 0 for `n < 2`),
  and Barker's closed form over ℚ for `n > 3`.
-/

namespace OMA.S_oeis_a165386

open PowerSeries

/-- Orthogonal adjacency on the slanted `3 × n` board: cell `(i, k)` lies at `(i, i + k)`. -/
def Adj {n : ℕ} (u v : Fin 3 × Fin n) : Prop :=
  ((u.1 : ℤ) - v.1).natAbs + (((u.1 : ℤ) + u.2) - ((v.1 : ℤ) + v.2)).natAbs = 1

instance {n : ℕ} (u v : Fin 3 × Fin n) : Decidable (Adj u v) := by
  unfold Adj; infer_instance

/-- All cells holding color `c` induce a connected subgraph under `Adj`. -/
def ClassConnected {n : ℕ} (f : Fin 3 × Fin n → Fin 4) (c : Fin 4) : Prop :=
  ∀ u v : Fin 3 × Fin n, f u = c → f v = c →
    Relation.ReflTransGen (fun x y => Adj x y ∧ f x = c ∧ f y = c) u v

/-- Upper left = 1, upper right = 2, lower left = 3, lower right = 4 (encoded as 0, 1, 2, 3). -/
def CornersOK {n : ℕ} (f : Fin 3 × Fin n → Fin 4) : Prop :=
  ∀ u : Fin 3 × Fin n,
    (u.1 = 0 → u.2.val = 0 → f u = 0) ∧
    (u.1 = 0 → u.2.val = n - 1 → f u = 1) ∧
    (u.1 = 2 → u.2.val = 0 → f u = 2) ∧
    (u.1 = 2 → u.2.val = n - 1 → f u = 3)

/-- Combined validity predicate for A165386. -/
def IsCounted {n : ℕ} (f : Fin 3 × Fin n → Fin 4) : Prop :=
  (∀ c : Fin 4, ClassConnected f c) ∧ CornersOK f

/-- A165386(n): number of valid slanted `3 × n` 1..4 arrays. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact Fintype.card {f : Fin 3 × Fin n → Fin 4 // IsCounted f}

/-- Empirical recurrence and Colin Barker's g.f. and closed form conjectures for A165386. -/
theorem main :
    (∀ n : ℕ, 13 ≤ n →
      (a n : ℤ) = 12 * a (n - 1) - 63 * a (n - 2) + 190 * a (n - 3) - 363 * a (n - 4) +
        456 * a (n - 5) - 377 * a (n - 6) + 198 * a (n - 7) - 60 * a (n - 8) + 8 * a (n - 9)) ∧
    PowerSeries.mk (fun n => if n < 2 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) ^ 6 * (1 - 2 * X) ^ 3) =
      X ^ 2 * (3 + 4 * X + 14 * X ^ 2 - 88 * X ^ 3 + 108 * X ^ 4 + 8 * X ^ 5 - 98 * X ^ 6 +
        60 * X ^ 7 + 9 * X ^ 8 - 16 * X ^ 9 + 4 * X ^ 10) ∧
    (∀ n : ℕ, 3 < n →
      (a n : ℚ) = (-314880 + 315315 * (2 : ℚ) ^ n - (139264 + 79785 * (2 : ℚ) ^ n) * (n : ℚ) +
        5 * (-5248 + 1323 * (2 : ℚ) ^ n) * (n : ℚ) ^ 2 - 3280 * (n : ℚ) ^ 3 -
        160 * (n : ℚ) ^ 4 - 16 * (n : ℚ) ^ 5) / 240) := by
  sorry

end OMA.S_oeis_a165386
