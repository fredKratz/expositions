import Mathlib

/-! Problem 4.5 of Kwela and Wołoszyn. The distance to the nearest integer is
the tent map. A direction at the boundary is tested when its forward ray
enters or follows the square. The last display is the epsilon-delta
definition of a finite directional derivative from that side. -/
namespace OMA.S_arxiv_1810_03175

noncomputable def tent (x : ℝ) : ℝ := |x - (round x : ℤ)|

noncomputable def takagi (x : ℝ) : ℝ :=
  ∑' n : ℕ, tent (2^n * x) / 2^n

theorem main : ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
    ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) →
    (∃ r > (0:ℝ), ∀ t ∈ Set.Ioo 0 r,
      x+t*a ∈ Set.Icc 0 1 ∧ y+t*b ∈ Set.Icc 0 1) →
    ¬ ∃ L : ℝ, ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ t ∈ Set.Ioo 0 δ,
      |takagi (x+t*a) + takagi (y+t*b) - (takagi x + takagi y) - L*t| ≤ ε*t := by sorry

end OMA.S_arxiv_1810_03175
