import Mathlib

/-!
# Kolmogorov width for cartesian products

Source: https://mathoverflow.net/questions/233102
Credit: @ssepic

For a bounded operator `T : X → Y` between Banach spaces with unit balls `B_X`, `B_Y`, the
Kolmogorov widths are
`δ_n(T) = inf {δ > 0 : T(B_X) ⊆ δ B_Y + L for a subspace L of Y with dim L ≤ n}`.
Endow `X × X` with the norm `‖(x₁, x₂)‖ = max (‖x₁‖, ‖x₂‖)` and let
`T × T : X × X → Y × Y, (x₁, x₂) ↦ (T x₁, T x₂)`. The trivial estimate is
`δ_{2n}(T × T) ≤ δ_n(T)`. The question: is there a universal constant `c` such that
`δ_{2n}(T × T) ≥ c δ_n(T)` (for all Banach spaces `X`, `Y`, all operators `T` and all `n`)?

Conventions:
* A universal constant is a `c > 0` (with `c = 0` the inequality is empty), independent of
  `X`, `Y`, `T` and `n`; `n` ranges over `ℕ = {0, 1, 2, ...}` as in the source's `ℕ₀`.
* The source does not fix the scalar field; the statement asks for one constant that works
  for all real and all complex Banach spaces (`RCLike 𝕜`). This is equivalent to asking it
  for each of the two fields separately, since the minimum of two constants works for both.
* `B_X`, `B_Y` are the closed unit balls; `δ B_Y + L` is the pointwise sum of sets, with the
  real number `δ` acting through its image `(δ : 𝕜)` in the scalar field.
* `dim L ≤ n` is stated with `Module.rank` (a cardinal), so infinite-dimensional
  subspaces are excluded (unlike `finrank`, which is `0` for them).
* Mathlib's norm on a product `X × X` is the max norm, exactly the source's norm, and
  `T × T` is `T.prodMap T`.
-/

namespace OMA.S_mo_233102

open Pointwise Metric

/-- The `n`-th Kolmogorov width of a bounded operator `T : X → Y`. -/
noncomputable def kolmogorovWidth {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (n : ℕ) (T : X →L[𝕜] Y) :
    ℝ :=
  sInf {δ : ℝ | 0 < δ ∧ ∃ L : Submodule 𝕜 Y, Module.rank 𝕜 L ≤ n ∧
    T '' closedBall (0 : X) 1 ⊆ (δ : 𝕜) • closedBall (0 : Y) 1 + (L : Set Y)}

/-- There is a universal constant `c > 0` with `δ_{2n}(T × T) ≥ c δ_n(T)` for all Banach
spaces `X`, `Y` (real or complex), all bounded operators `T : X → Y` and all `n`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧
      ∀ (𝕜 X Y : Type) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y) (n : ℕ),
        c * kolmogorovWidth n T ≤ kolmogorovWidth (2 * n) (T.prodMap T) := by
  sorry

end OMA.S_mo_233102
