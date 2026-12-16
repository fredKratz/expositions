import Mathlib

/-!
# OEIS A253492

Source: https://oeis.org/A253492

Number of `(n + 1) × (5 + 1)` `0..2` arrays with every `2 × 2` subblock diagonal minus
antidiagonal sum nondecreasing horizontally, vertically, and NE-to-SW antidiagonally
(offset `1`).

We formalize all empirical and conjectured formulas from OEIS A253492:
1. Empirical recurrence: `a(n) = 6*a(n-1) - 11*a(n-2) + 6*a(n-3)` for `n > 6`.
2. Closed form (empirical and Colin Barker, Dec 15 2018):
   `a(n) = 49*3^(n-1) + 1435*2^(n-1) + 5723` for `n > 3`
   (equivalently `6*a(n) = 34338 + 4305*2^n + 98*3^n` for `n > 3`).
3. Generating function (Colin Barker, Dec 15 2018):
   `G.f.: x*(8501 - 41327*x + 47374*x^2 + 2367*x^3 - 5271*x^4 - 198*x^5) / ((1 - x)*(1 - 2*x)*(1 - 3*x))`,
   written after clearing the denominator (which has constant coefficient `1`).
-/

namespace OMA.S_oeis_a253492

/-- Diagonal minus antidiagonal sum of the `2 × 2` subblock with top-left corner `(i, j)`. -/
def subblockDiff {n : ℕ} (A : Fin (n + 1) → Fin 6 → Fin 3) (i : Fin n) (j : Fin 5) : ℤ :=
  ((A i.castSucc j.castSucc : ℕ) : ℤ) + ((A i.succ j.succ : ℕ) : ℤ) -
    ((A i.castSucc j.succ : ℕ) : ℤ) - ((A i.succ j.castSucc : ℕ) : ℤ)

/-- An `(n + 1) × (5 + 1)` array over `{0, 1, 2}` whose `2 × 2` subblock diagonal minus
antidiagonal sums are nondecreasing horizontally, vertically, and NE-to-SW antidiagonally. -/
def IsValid {n : ℕ} (A : Fin (n + 1) → Fin 6 → Fin 3) : Prop :=
  (∀ (i : Fin n) (j : Fin 4),
    subblockDiff A i j.castSucc ≤ subblockDiff A i j.succ) ∧
  (∀ (i : Fin (n - 1)) (j : Fin 5),
    subblockDiff A ⟨i.val, by omega⟩ j ≤ subblockDiff A ⟨i.val + 1, by omega⟩ j) ∧
  (∀ (i : Fin (n - 1)) (j : Fin 4),
    subblockDiff A ⟨i.val, by omega⟩ j.succ ≤ subblockDiff A ⟨i.val + 1, by omega⟩ j.castSucc)

open Classical in
/-- OEIS A253492(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Fintype.card { A : Fin (n + 1) → Fin 6 → Fin 3 // IsValid A }

/-- Power-series coefficients `0, a(1), a(2), ...` for the offset-1 generating function. -/
noncomputable def aCoeff (n : ℕ) : ℤ :=
  if n = 0 then 0 else (a n : ℤ)

open PowerSeries

theorem main :
    (∀ n : ℕ, n > 6 →
      (a n : ℤ) = 6 * (a (n - 1) : ℤ) - 11 * (a (n - 2) : ℤ) + 6 * (a (n - 3) : ℤ)) ∧
    (∀ n : ℕ, n > 3 →
      a n = 49 * 3 ^ (n - 1) + 1435 * 2 ^ (n - 1) + 5723 ∧
      6 * a n = 34338 + 4305 * 2 ^ n + 98 * 3 ^ n) ∧
    ((1 - X) * (1 - 2 * X) * (1 - 3 * X) : PowerSeries ℤ) * PowerSeries.mk aCoeff =
      (X * (8501 - 41327 * X + 47374 * X ^ 2 + 2367 * X ^ 3 - 5271 * X ^ 4 - 198 * X ^ 5) :
        PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a253492
