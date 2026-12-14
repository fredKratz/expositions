import Mathlib

/-!
# Integrability under Griffiths semi-positivity on quasi-Kähler flags

The non-integrability exclusion proposed by Galindo and Oliveira,
https://arxiv.org/abs/2506.22672v1, in the abstract and Conjectures 1.9 and 6.7.
This uses the invariant root-space description in Remark 4.13 and
Propositions 4.14, 4.16 and 6.1. In the integrable case the geometric
classification is their Theorem 1.4.

The root data are for a simple factor. The integrability condition is
factorwise for a semisimple group. In each irreducible reduced
crystallographic root system, squared root lengths lie between the
shortest squared length and three times that length. A functional on the
root span, obtained from a generic element of the central torus, cuts
out the Levi roots by its kernel. The positive complementary roots
index the holomorphic tangent basis.
-/

open scoped BigOperators InnerProductSpace

namespace OMA.S_arxiv_2506_22672

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def lengthSquared (a : V) : ℝ := ⟪a, a⟫_ℝ

open Classical in
noncomputable def diagonalFactor (positive : Finset V) (metric : V → ℝ) (a b : V) : ℝ :=
  if a + b ∈ positive then metric b / metric (a + b) else 0

/-- Data at the origin of an invariant flag, in its complex tangent root basis.
    The diagonal formula in the absence of a difference root is Eq. (47). -/
structure Flag where
  roots : Set V
  roots_neg : ∀ a ∈ roots, -a ∈ roots
  shortLengthSquared : ℝ
  short_pos : 0 < shortLengthSquared
  root_bounds : ∀ a ∈ roots,
    shortLengthSquared ≤ lengthSquared a ∧ lengthSquared a ≤ 3 * shortLengthSquared
  centralWeight : V →ₗ[ℝ] ℝ
  positive : Finset V
  positive_roots : ∀ a ∈ positive, a ∈ roots ∧ centralWeight a ≠ 0
  orientation : ∀ a ∈ roots, centralWeight a ≠ 0 → a ∈ positive ∨ -a ∈ positive
  opposite : ∀ a ∈ positive, -a ∉ positive
  metric : V → ℝ
  metric_pos : ∀ a ∈ roots, centralWeight a ≠ 0 → 0 < metric a
  bracketSquare : V → V → ℝ
  bracket_pos : ∀ a ∈ positive, ∀ b ∈ positive,
    a + b ∈ roots → centralWeight (a + b) ≠ 0 → 0 < bracketSquare a b
  curvature : V → V → V → V → ℂ
  curvature_eq : ∀ a ∈ positive, ∀ b ∈ positive,
    a + b ∈ roots → centralWeight (a + b) ≠ 0 → a - b ∉ roots →
    (curvature a a b b).re =
      (diagonalFactor positive metric a b - 1) * bracketSquare a b * metric b

def QuasiKahler (F : Flag (V := V)) : Prop :=
  ∀ a ∈ F.positive, ∀ b ∈ F.positive, a + b ∈ F.positive →
    F.metric (a + b) = F.metric a + F.metric b

def GriffithsSemipositive (F : Flag (V := V)) : Prop :=
  ∀ u v : V → ℂ, 0 ≤
    (∑ a ∈ F.positive, ∑ b ∈ F.positive, ∑ c ∈ F.positive, ∑ d ∈ F.positive,
      F.curvature a b c d * u a * star (u b) * v c * star (v d)).re

def Integrable (F : Flag (V := V)) : Prop :=
  ∀ a ∈ F.positive, ∀ b ∈ F.positive,
    a + b ∈ F.roots → F.centralWeight (a + b) ≠ 0 → a + b ∈ F.positive

theorem main : ∀ F : Flag (V := V),
    QuasiKahler F → GriffithsSemipositive F → Integrable F := by sorry

end OMA.S_arxiv_2506_22672
