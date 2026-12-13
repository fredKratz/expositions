import Mathlib

/-!
# The boundary inverse inequality on a disk for a Wendland kernel

Source: https://arxiv.org/abs/1802.05904
Credit: @marcusbuffett

This is the instance of Conjecture A, equation (34), on the disk of radius
two for the Wendland kernel `φ₃,₃` of support radius one. The established native space of this
kernel on the plane is H^{9/2} (Wendland, Scattered Data Approximation, Theorem
10.35). Pairwise center distances at least the fill distance give a
quasi-uniformity bound of two for the mesh ratio in the paper.

The inequality is squared. The boundary norms use the angular coordinate on
the circle, with the periodic Slobodeckij term for the first derivative.
Constant changes from arc-length normalization are absorbed in the proposed
uniform constant.
-/

open MeasureTheory Set Metric

namespace OMA.S_arxiv_1802_05904

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def disk : Set Plane := ball 0 2

def separated (X : Finset Plane) (r : ℝ) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v → r ≤ dist u v

noncomputable def fill (X : Finset Plane) : ℝ :=
  sSup ((fun y : Plane => infDist y (↑X : Set Plane)) '' disk)

noncomputable def kernel (r : ℝ) : ℝ :=
  max (1 - r) 0 ^ 8 * (32 * r ^ 3 + 25 * r ^ 2 + 8 * r + 1)

noncomputable def circle (t : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * Real.cos t, 2 * Real.sin t]

noncomputable def traceCenter (z : Plane) (t : ℝ) : ℝ :=
  kernel (dist (circle t) z)

noncomputable def boundaryTrace (X : Finset Plane) (c : Plane → ℝ) (t : ℝ) : ℝ :=
  ∑ z ∈ X, c z * traceCenter z t

noncomputable def l2Sq (f : ℝ → ℝ) : ℝ :=
  ∫ t in Icc (-Real.pi) Real.pi, f t ^ 2

noncomputable def h32Sq (f : ℝ → ℝ) : ℝ :=
  l2Sq f + l2Sq (deriv f) +
    ∫ t in Icc (-Real.pi) Real.pi, ∫ u in Icc (-Real.pi) Real.pi,
      (deriv f t - deriv f u) ^ 2 / (min |t - u| (2 * Real.pi - |t - u|)) ^ 2

theorem main :
    ∃ A h₀ : ℝ, 0 < A ∧ 0 < h₀ ∧
      ∀ X : Finset Plane, (↑X : Set Plane) ⊆ disk →
        0 < fill X → fill X ≤ h₀ → separated X (fill X) →
        ∀ c : Plane → ℝ,
          h32Sq (boundaryTrace X c) ≤ A * (fill X)⁻¹ ^ 3 * l2Sq (boundaryTrace X c) := by
  sorry

end OMA.S_arxiv_1802_05904
