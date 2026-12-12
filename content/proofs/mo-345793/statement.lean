import Mathlib

/-!
# growth of zeta function

Source: https://mathoverflow.net/questions/345793
Credit: @bufoproover

Consider the Riemann zeta function on ℂ ∖ {1}. Can one give an explicit
equivalent of the maximum of |ζ(s)| over complex numbers s with |s| = r
as the real radius r tends to +∞?

For r > 1, this maximum M(r) is represented by the supremum of the norms
of the zeta values on the complex metric sphere of radius r centered at zero.
The sphere avoids the pole at 1, and the values assigned to M at other radii
do not affect the limit.

For r > 2π, let L = log(r / (2π)) and let θ(r) be the unique root in
(0, π/2), in radians, of L tan θ = π/2 − θ. The angle is unrestricted at
other radii. With Fᵣ(θ) = (L − 1) cos θ + (π/2 − θ) sin θ, the explicit
equivalent is √(r / (2π)) exp(r Fᵣ(θ(r))). Equivalence means that M(r)
divided by this expression tends to 1 as r tends to +∞.
-/

namespace OMA.S_mo_345793

noncomputable def zetaCircleMax (r : ℝ) : ℝ :=
  sSup ((fun s : ℂ => ‖riemannZeta s‖) '' Metric.sphere (0 : ℂ) r)

noncomputable def zetaLogRadius (r : ℝ) : ℝ :=
  Real.log (r / (2 * Real.pi))

noncomputable def zetaEquivalent (r θ : ℝ) : ℝ :=
  Real.sqrt (r / (2 * Real.pi)) *
    Real.exp (r * ((zetaLogRadius r - 1) * Real.cos θ +
      (Real.pi / 2 - θ) * Real.sin θ))

theorem main :
    ∃ θ : ℝ → ℝ,
      (∀ (r : ℝ), 2 * Real.pi < r → ∀ t : ℝ,
        ((t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) ∧
          zetaLogRadius r * Real.tan t = Real.pi / 2 - t) ↔ t = θ r)) ∧
      Filter.Tendsto (fun r : ℝ => zetaCircleMax r / zetaEquivalent r (θ r))
        Filter.atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_mo_345793
