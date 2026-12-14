import Mathlib

/-!
# Extremality of constant-width bodies in three dimensions

Section 6 of https://arxiv.org/abs/2501.16940 conjectures that a width-one
body is extreme exactly when almost every outward normal has a principal
radius equal to zero or one.
-/

namespace OMA.S_arxiv_2501_16940

open MeasureTheory

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def support (K : Set Space) (u : Space) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ K, r = inner ℝ u x}

def widthOne (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    ∀ u : Space, ‖u‖ = 1 → support K u + support K (-u) = 1

def combine (t : ℝ) (A B : Set Space) : Set Space :=
  {x | ∃ a ∈ A, ∃ b ∈ B, x = (1 - t) • a + t • b}

def extreme (K : Set Space) : Prop :=
  ∀ (t : ℝ) (A B : Set Space), 0 < t → t < 1 →
    widthOne A → widthOne B → combine t A B = K →
    ∃ z : Space, (fun x : Space => x + z) '' A = B

def boundaryRadius (K : Set Space) (u : Space) : Prop :=
  DifferentiableAt ℝ (fderiv ℝ (support K)) u ∧
    ∃ v : Space, ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
      let q := fderiv ℝ (fderiv ℝ (support K)) u v v
      q = 0 ∨ q = 1

theorem main :
    ∀ K : Set Space, widthOne K →
      (extreme K ↔
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : Space) 1)),
          x ≠ 0 ∧ boundaryRadius K (‖x‖⁻¹ • x)) := by
  sorry

end OMA.S_arxiv_2501_16940
