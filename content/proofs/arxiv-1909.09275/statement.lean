import Mathlib

/-!
# Minimal k for 1/k-geodesics on doubled regular p-gons

Source: https://arxiv.org/abs/1909.09275
Credit: Sudharsan Rajendiran

arXiv 1909.09275 (Closed geodesics on doubled polygons) studies 1/k-geodesics: closed geodesics
that minimize on every subinterval of length L/k, where L is the length of the geodesic. It shows
that every doubled regular n-gon admits a 1/(2n)-geodesic and conjectures that, for the doubled
regular p-gon with p an odd prime, k = 2p is the minimum k for which a 1/k-geodesic exists.

Formalisation conventions:
* The regular p-gon is the convex hull in ℂ of the p-th roots of unity (the claim is scale invariant).
* The doubled polygon is modelled as pairs (z, sheet) with z in the polygon and sheet a Bool, with the
  induced length (pseudo)metric `D`: on the same sheet it is the Euclidean distance (the polygon is
  convex); between sheets it is the infimum over boundary points b of |x - b| + |b - y| (a path must
  cross the boundary, and folding a path onto one sheet does not change its length). Points of the
  boundary on the two sheets are at distance 0, i.e. they are identified.
* A 1/k-geodesic of length L is a map γ : ℝ → doubled polygon, L-periodic up to this identification,
  such that D (γ s) (γ t) = |s - t| whenever |s - t| ≤ L / k (unit speed and minimizing on every
  subinterval of length L / k).
* The conjecture is stated as: 2p is the least positive k admitting a 1/k-geodesic.
-/

namespace OMA.S_arxiv_1909_09275

/-- The j-th vertex of the regular p-gon: a p-th root of unity. -/
noncomputable def vtx (p : ℕ) (j : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * j / p)

/-- The (filled) regular p-gon. -/
def poly (p : ℕ) : Set ℂ := convexHull ℝ (Set.range fun j : Fin p => vtx p j)

/-- Its boundary. -/
def bdry (p : ℕ) : Set ℂ := frontier (poly p)

/-- Points of the doubled polygon: a point of the polygon together with a sheet. -/
abbrev Pt (p : ℕ) := {z : ℂ // z ∈ poly p} × Bool

/-- The length metric of the doubled polygon. -/
noncomputable def D (p : ℕ) (x y : Pt p) : ℝ :=
  if x.2 = y.2 then ‖(x.1 : ℂ) - y.1‖
  else ⨅ b : bdry p, ‖(x.1 : ℂ) - b‖ + ‖(b : ℂ) - y.1‖

/-- γ is a closed 1/k-geodesic of length L on the doubled regular p-gon. -/
def IsKGeod (p k : ℕ) (γ : ℝ → Pt p) (L : ℝ) : Prop :=
  0 < L ∧ (∀ t : ℝ, D p (γ (t + L)) (γ t) = 0) ∧
    ∀ s t : ℝ, |s - t| ≤ L / k → D p (γ s) (γ t) = |s - t|

theorem main :
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      IsLeast {k : ℕ | 0 < k ∧ ∃ (γ : ℝ → Pt p) (L : ℝ), IsKGeod p k γ L} (2 * p) := by
  sorry

end OMA.S_arxiv_1909_09275
