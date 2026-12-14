import Mathlib

/-!
# Riemannian metric on the complexification of a compact linear group
https://mathoverflow.net/questions/164167

The counterexample is the classical compact real form U(2) of GL(2,C).
We include compactness and the real-form decomposition of the matrix Lie algebra.

We use the global triangle comparison formulation of nonnegative curvature.
For a connected homogeneous Riemannian manifold the Riemannian distance is
compatible, complete and minimizing (homogeneity and Hopf-Rinow). By Toponogov,
sectional curvature >= 0 implies the point-to-side comparison below: the
squared distance to a point at fraction t along the opposite side is at least
the Euclidean value, written using Stewart's identity. Any point realizing the
two indicated distances lies on such a side by concatenating minimizing segments.
The result rules out even arbitrary compatible left invariant geodesic distances
satisfying this comparison. The homeomorphism transports the distance to GL(2,C).
-/

open Matrix

namespace OMA.S_mo_164167

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev G := GL (Fin 2) ℂ

theorem main :
    IsCompact (unitaryGroup (Fin 2) ℂ : Set Mat) ∧
    (∀ Z : Mat, ∃! P : Mat × Mat, star P.1 = -P.1 ∧ star P.2 = -P.2 ∧
      Z = P.1 + Complex.I • P.2) ∧
    ∀ (M : Type) [MetricSpace M] (e : G ≃ₜ M),
      (∀ a x y : G, dist (e (a * x)) (e (a * y)) = dist (e x) (e y)) →
      (∀ x y : M, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        ∃ p : M, dist x p = t * dist x y ∧ dist p y = (1 - t) * dist x y) →
      ¬ ∀ x y z p : M, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        dist x p = t * dist x y → dist p y = (1 - t) * dist x y →
        (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
          t * (1 - t) * dist x y ^ 2 ≤ dist z p ^ 2 := by
  sorry

end OMA.S_mo_164167

