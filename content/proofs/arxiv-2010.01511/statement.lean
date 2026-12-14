import Mathlib

/-!
# Lower bounds on conjugates of Pisot numbers

Source: https://arxiv.org/abs/2010.01511
Credit: @max-otc

Claim: for every Pisot number q in (1,2), every conjugate q' of q satisfies |q'| ≥ (√5-1)/2.
For every m ≥ 3 and every Pisot number q in (m, m+1), every conjugate q' satisfies
|q'| ≥ (m+1-√(m^2+2m-3))/2. The statement is the conjunction of these two conjectures.
Conventions: a Pisot number is a real algebraic integer q > 1 whose other conjugates all have modulus < 1.
Conjugates are the complex roots of the minimal polynomial of q over ℚ.
Not stated here: the analogous conjecture for m = 2 (not given precisely in the abstract) and the
conjecture that all these bounds are tight.
-/

namespace OMA.S_arxiv_2010_01511

/-- A Pisot number: a real algebraic integer `q > 1` such that every other complex conjugate has modulus `< 1`. -/
def IsPisot (q : ℝ) : Prop :=
  1 < q ∧ IsIntegral ℤ q ∧
    ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q) = 0 → z ≠ (q : ℂ) → ‖z‖ < 1

theorem main :
    (∀ q : ℝ, IsPisot q → 1 < q → q < 2 →
      ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q) = 0 →
        (Real.sqrt 5 - 1) / 2 ≤ ‖z‖) ∧
    (∀ m : ℕ, 3 ≤ m → ∀ q : ℝ, IsPisot q → (m : ℝ) < q → q < (m : ℝ) + 1 →
      ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ q) = 0 →
        ((m : ℝ) + 1 - Real.sqrt ((m : ℝ) ^ 2 + 2 * m - 3)) / 2 ≤ ‖z‖) := by
  sorry

end OMA.S_arxiv_2010_01511
