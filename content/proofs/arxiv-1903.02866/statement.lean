import Mathlib

/-!
# The covering radius of non-hollow lattice polytopes is at most d/2

Source: https://arxiv.org/abs/1903.02866
(The covering radius and a discrete surface area for non-hollow simplices), Conjecture A
Credit: @faddat

From the abstract: we conjecture a general upper bound of d/2 in dimension d, achieved by
the standard terminal simplices and direct sums of them.

Conjecture A of the paper: let P in R^d be a non-hollow lattice d-polytope. Then
mu(P) <= d/2, with equality if and only if P is obtained by direct sums and/or
translations of simplices of the form S(1_l).

Scope: this statement formalises the upper bound mu(P) <= d/2, which is the bound
announced in the abstract. It does not include the characterisation of the equality case.

Definitions. A lattice d-polytope is the convex hull of finitely many points of Z^d which
is full-dimensional; it is non-hollow if its interior contains a point of Z^d (this
already forces full dimension). The covering radius mu(P) is the least mu >= 0 with
mu P + Z^d = R^d. For a convex body P, the dilates c P + Z^d cover R^d for every
c >= mu(P), so mu(P) <= d/2 holds if and only if (d/2) P + Z^d = R^d.
-/

namespace OMA.S_arxiv_1903_02866

/-- The embedding of `ℤ^d` in `ℝ^d`. -/
def toReal {d : ℕ} (z : Fin d → ℤ) : Fin d → ℝ := fun i => (z i : ℝ)

/-- Conjecture: if `P` is the convex hull of finitely many lattice points of `ℤ^d`
(`d ≥ 1`) and the interior of `P` contains a lattice point, then `(d/2) P + ℤ^d = ℝ^d`. -/
theorem main : ∀ d : ℕ, 0 < d → ∀ V : Finset (Fin d → ℤ),
    (∃ z : Fin d → ℤ, toReal z ∈ interior (convexHull ℝ (toReal '' (V : Set (Fin d → ℤ))))) →
    ∀ x : Fin d → ℝ, ∃ z : Fin d → ℤ, ∃ y ∈ convexHull ℝ (toReal '' (V : Set (Fin d → ℤ))),
      x = ((d : ℝ) / 2) • y + toReal z := by
  sorry

end OMA.S_arxiv_1903_02866
