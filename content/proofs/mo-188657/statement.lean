import Mathlib

/-!
# Fixed points of finite order isometries of metric spaces

Source: https://mathoverflow.net/questions/188657
Question by Florian, December 2, 2014 (CC BY-SA 3.0).
Formalization credit: @momiji555

The question asks whether a finite-order isometry of a complete uniquely
geodesic metric space has a fixed point. As usual in fixed-point questions,
the space is nonempty. No compactness, properness, curvature, convexity,
or finite-dimensionality assumption is imposed.

A geodesic from x to y is parametrized by distance: it is an isometry from
the closed real interval [0, dist x y], with the specified endpoints.
Uniqueness refers to this parametrization, avoiding reparametrization
ambiguity. Including x = y merely includes the unique constant geodesic.

Finite order is expressed by the existence of a positive iterate equal to
the identity. This also implies surjectivity, so an isometric embedding
satisfying this condition is an isometry onto the whole space.
-/

namespace OMA.S_mo_188657

/-- Every pair of points is joined by exactly one distance-parametrized geodesic. -/
def UniquelyGeodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃! γ : Set.Icc (0 : ℝ) (dist x y) → X,
    Isometry γ ∧
      γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧
      γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y

theorem main :
    ∀ (X : Type*) [MetricSpace X] [CompleteSpace X] [Nonempty X],
      UniquelyGeodesic X → ∀ φ : X → X, Isometry φ →
        (∃ k : ℕ, 0 < k ∧ φ^[k] = id) → ∃ x : X, φ x = x := by
  sorry

end OMA.S_mo_188657