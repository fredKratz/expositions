import Mathlib

namespace OMA.S_arxiv_2403_02079

open scoped BigOperators Matrix.Norms.Frobenius

private abbrev TangentCoords (p k : ℕ) :=
  Matrix (Fin p) (Fin p) ℝ × Matrix (Fin k) (Fin p) ℝ

private abbrev Frame (p k : ℕ) := Matrix (Fin p ⊕ Fin k) (Fin p) ℝ

private def standardFrame (p k : ℕ) : Frame p k :=
  fun i j => if i = Sum.inl j then 1 else 0

private def isTangent {p k : ℕ} (v : TangentCoords p k) : Prop :=
  v.1.transpose = -v.1

private noncomputable def speed {p k : ℕ} (β : ℝ) (v : TangentCoords p k) : ℝ :=
  Real.sqrt (β * (∑ i, ∑ j, (v.1 i j) ^ 2) + (∑ i, ∑ j, (v.2 i j) ^ 2))

/-- The exponential at the standard frame, from equations (12) and (18).
Here `p` is the frame size and `k` is the codimension. -/
private noncomputable def stiefelExp {p k : ℕ} (β : ℝ) (v : TangentCoords p k) : Frame p k :=
  NormedSpace.exp (Matrix.fromBlocks ((2 * β) • v.1) (-v.2.transpose) v.2 0) *
    standardFrame p k * NormedSpace.exp ((1 - 2 * β) • v.1)

/-- By homogeneity it suffices to use the standard frame. On an open
ball the exponential is a diffeomorphism onto its image exactly when
it is injective and its differential has trivial tangent kernel. -/
private noncomputable def injectivityRadius (p k : ℕ) (β : ℝ) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧
    let ball := {v : TangentCoords p k | isTangent v ∧ speed β v < r}
    Set.InjOn (stiefelExp β) ball ∧
      ∀ v ∈ ball, ∀ w : TangentCoords p k, isTangent w →
        HasDerivAt (fun t : ℝ => stiefelExp β (v + t • w)) (0 : Frame p k) 0 → w = 0}

private noncomputable def firstRoot (β : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ Real.sin t / t + (1 - β) / β * Real.cos t = 0}

/-- Absil and Mataigne, arXiv:2403.02079, Conjecture 8.14
(https://arxiv.org/html/2403.02079).
The upper bounds in equations (34) and (35) give the injectivity radius
of the corresponding beta-metric on the Stiefel manifold. -/
theorem main :
    ∀ (p : ℕ), 2 ≤ p → ∀ β : ℝ, 0 < β →
      injectivityRadius p 1 β = min (Real.sqrt (2 * β) * Real.pi) Real.pi ∧
      ∀ k : ℕ, 2 ≤ k →
        injectivityRadius p k β =
          min (min (Real.sqrt (2 * β) * Real.pi) Real.pi) (firstRoot β * Real.sqrt 2) := by
  sorry

end OMA.S_arxiv_2403_02079
