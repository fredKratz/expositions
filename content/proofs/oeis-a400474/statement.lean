import Mathlib

/-!
# OEIS A400474: maximum number of interior points with pairwise distinct angles that are multiples of pi/n

Source: https://oeis.org/A400474
Credit: @max-otc

Claim: a(n) is the maximum over triangles ABC in the Euclidean plane of the number of points P strictly inside ABC
such that the angles APB, BPC, CPA are pairwise distinct integer multiples of pi/n.
The conjecture is a(n) = (n^2 - 4n + c)/3 with c = 6, -3, 4, 3, 0, -5 for n mod 6 = 0, 1, 2, 3, 4, 5.
Conventions: offset n ≥ 3. Angles are the unoriented angles in [0, pi]. The maximum is taken as sSup in ℕ
(the set of counts is bounded). The formula is stated as 3 * a n = n^2 - 4n + c in ℤ.
-/

namespace OMA.S_oeis_a400474

/-- The plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- Number of interior points P of triangle ABC with APB, BPC, CPA pairwise distinct integer multiples of pi/n. -/
noncomputable def cnt (n : ℕ) (A B C : Pt) : ℕ :=
  Set.ncard {P : Pt | P ∈ interior (convexHull ℝ {A, B, C}) ∧
    ∃ i j k : ℕ, EuclideanGeometry.angle A P B = i * Real.pi / n ∧
      EuclideanGeometry.angle B P C = j * Real.pi / n ∧
      EuclideanGeometry.angle C P A = k * Real.pi / n ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k}

/-- a n: maximum of the count over all nondegenerate triangles. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ A B C : Pt, AffineIndependent ℝ ![A, B, C] ∧ m = cnt n A B C}

/-- The constant c depending on n mod 6. -/
def c (n : ℕ) : ℤ :=
  match n % 6 with
  | 0 => 6
  | 1 => -3
  | 2 => 4
  | 3 => 3
  | 4 => 0
  | _ => -5

theorem main : ∀ n : ℕ, 3 ≤ n → 3 * (a n : ℤ) = (n : ℤ)^2 - 4 * n + c n := by
  sorry

end OMA.S_oeis_a400474
