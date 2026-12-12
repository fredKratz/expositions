import Mathlib

/-!
# Failure of the weak Hausdorff-content estimate for the Riesz transform

Daniel Spector, *A Noninequality for the Fractional Gradient*,
arXiv:1906.05541v2, Open Problem 1.6.

We write the ambient Euclidean space as the orthogonal product of a line
and an (n)-dimensional Euclidean space. The Riesz kernel and ball radii use
the Euclidean norm on this product. We omit the positive dimension-dependent
normalizations in the kernel and in the ball costs, which leave both the
completion and the infinite weak quasi-norm unchanged.
-/

namespace OMA.S_arxiv_1906_05541

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

abbrev Transverse (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Ambient (n : ℕ) := ℝ × Transverse n

noncomputable def radiusSquared {n : ℕ} (x : Ambient n) : ℝ :=
  x.1 ^ 2 + ‖x.2‖ ^ 2

noncomputable def ball {n : ℕ} (x : Ambient n) (r : ℝ) : Set (Ambient n) :=
  {y | 0 < r ∧ radiusSquared (y - x) < r ^ 2}

noncomputable def content {n : ℕ} (s : ℝ) (A : Set (Ambient n)) : ℝ≥0∞ :=
  ⨅ (c : {b : ℕ → Ambient n × ℝ≥0 // A ⊆ ⋃ j, ball (b j).1 (b j).2}),
    ∑' j, ((c.val j).2 : ℝ≥0∞) ^ s

noncomputable def choquet {n : ℕ} (s : ℝ) (u : Ambient n → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), content s {x | t < |u x|}

def InContentL1 {n : ℕ} (s : ℝ) (u : Ambient n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : Ambient n → ℝ, Continuous g ∧ HasCompactSupport g ∧
    choquet s (u - g) < ENNReal.ofReal ε

noncomputable def rieszFirstTruncation {n : ℕ} (u : Ambient n → ℝ)
    (x : Ambient n) (ε : ℝ) : ℝ :=
  ∫ z in {z | ε < radiusSquared (z : Ambient n)},
    u (x - z) * (z.1 / radiusSquared z ^ ((n + 2 : ℝ) / 2))
      ∂((volume : Measure ℝ).prod (volume : Measure (Transverse n)))

noncomputable def rieszRestTruncation {n : ℕ} (u : Ambient n → ℝ)
    (x : Ambient n) (ε : ℝ) : Transverse n :=
  ∫ z in {z | ε < radiusSquared (z : Ambient n)},
    (u (x - z) / radiusSquared z ^ ((n + 2 : ℝ) / 2)) • z.2
      ∂((volume : Measure ℝ).prod (volume : Measure (Transverse n)))

/-- The vector principal value, with truncation by squared Euclidean radius.
The value away from points where the principal value exists may be extended arbitrarily. -/
noncomputable def riesz {n : ℕ} (u : Ambient n → ℝ) (x : Ambient n) : Ambient n :=
  limUnder (𝓝[>] 0) (fun ε => (rieszFirstTruncation u x ε, rieszRestTruncation u x ε))

theorem main : ∀ n : ℕ, 0 < n → ∀ β : ℝ, 0 < β → β < 1 →
    ∃ u : Ambient n → ℝ, InContentL1 (n + 1 - β) u ∧
      (⨆ t : ℝ, ⨆ _ : 0 < t,
        ENNReal.ofReal t * content (n + 1 - β) {x | t < Real.sqrt (radiusSquared (riesz u x))}) = ⊤ := by sorry

end OMA.S_arxiv_1906_05541
