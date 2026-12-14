import Mathlib

/-!
# The conjectured sharp jump in linear distortion

Source: https://arxiv.org/abs/2302.01446, the conjecture after Theorem 5.
Credit: @marcusbuffett

The conjectured upper bound in three dimensions multiplies the limiting
essential linear distortion by at most √2. All distortion bounds below
are squared. Equal squared Euclidean distances express the spherical
comparison in the definition of linear distortion.
-/

open Set Filter MeasureTheory Topology

noncomputable section

namespace OMA.S_arxiv_2302_01446

abbrev Space := Fin 3 → ℝ

/-- Squared Euclidean norm in the three Cartesian coordinates. -/
def squareNorm (x : Space) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- The square of the pointwise linear distortion is at most `K`. -/
def distortionLE (f : Space → Space) (x : Space) (K : ℝ) : Prop :=
  ∀ K' > K, ∃ r > 0, ∀ y z : Space,
    dist y x < r → dist z x < r → squareNorm (y - x) = squareNorm (z - x) →
    squareNorm (f y - f x) ≤ K' * squareNorm (f z - f x)

def boundedDistortion (f : Space → Space) : Prop :=
  ∃ K : ℝ, ∀ x, distortionLE f x K

def essentialDistortionLE (f : Space → Space) (K : ℝ) : Prop :=
  ∀ᵐ x ∂(volume : Measure Space), distortionLE f x K

theorem main :
    ∀ (f : ℕ → Space → Space) (A : Space ≃L[ℝ] Space) (b : Space) (K : ℝ),
      0 ≤ K →
      (∀ n, IsOpenEmbedding (f n) ∧ boundedDistortion (f n)) →
      (∀ K' > K, ∀ᶠ n in atTop, essentialDistortionLE (f n) K') →
      TendstoLocallyUniformly f (fun x => A x + b) atTop →
      essentialDistortionLE (fun x => A x + b) (2*K) := by
  sorry

end OMA.S_arxiv_2302_01446
