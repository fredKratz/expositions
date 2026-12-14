import Mathlib

/-!
# A homogeneous Gömböc of constant width

Source: https://mathoverflow.net/questions/294342 (the case of one stable and one unstable equilibrium).
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The reference point is the volume centroid. At an equilibrium, the plane through the
contact point perpendicular to the radius supports the body. Stability and instability
are local extrema of the boundary distance from the centroid. Width is the difference
of the extreme projections onto a unit direction.
-/

namespace OMA.S_mo_294342

open MeasureTheory
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The centroid of the uniform volume distribution on the body. -/
noncomputable def centroid (K : Set Space) : Space :=
  (volume K).toReal⁻¹ • ∫ x in K, x ∂volume

/-- Distance between the two supporting planes perpendicular to a unit vector. -/
noncomputable def width (K : Set Space) (u : Space) : ℝ :=
  sSup ((fun x => ⟪x, u⟫) '' K) - sInf ((fun x => ⟪x, u⟫) '' K)

/-- Boundary points at which the plane normal to the radius supports the body. -/
def equilibria (K : Set Space) (c : Space) : Set Space :=
  {x | x ∈ frontier K ∧ ∀ y ∈ K, ⟪y - x, x - c⟫ ≤ 0}

theorem main : ∃ (K : Set Space) (w : ℝ), IsCompact K ∧ Convex ℝ K ∧
    (interior K).Nonempty ∧ 0 < w ∧
    (∀ u : Space, ‖u‖ = 1 → width K u = w) ∧
    let c := centroid K
    let radius := fun x => dist x c
    (equilibria K c).Finite ∧
    (∃! x, x ∈ equilibria K c ∧ IsLocalMinOn radius (frontier K) x) ∧
    (∃! x, x ∈ equilibria K c ∧ IsLocalMaxOn radius (frontier K) x) := by
  sorry

end OMA.S_mo_294342
