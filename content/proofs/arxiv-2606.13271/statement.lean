import Mathlib

namespace OMA.S_arxiv_2606_13271

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Interval := Set.Icc (0 : ℝ) 1

private def drawnInPlane {N : Set Plane} (G : SimpleGraph N) : Prop :=
  ∃ arc : ∀ u v : N, G.Adj u v → Interval → Plane,
    (∀ (u v : N) (h : G.Adj u v),
      Topology.IsEmbedding (arc u v h) ∧
      arc u v h ⟨0, by simp⟩ = u.val ∧ arc u v h ⟨1, by simp⟩ = v.val ∧
      Set.range (arc u v h) = Set.range (arc v u h.symm) ∧
      ∀ x : N, x.val ∈ Set.range (arc u v h) → x = u ∨ x = v) ∧
    ∀ (u v a b : N) (h : G.Adj u v) (h' : G.Adj a b),
      s(u, v) ≠ s(a, b) →
      ∀ z ∈ Set.range (arc u v h) ∩ Set.range (arc a b h'),
        (z = u.val ∨ z = v.val) ∧ (z = a.val ∨ z = b.val)

/-- Benjamini's three-fixed-source question (https://arxiv.org/abs/2606.13271).
In the uniform analogue of the two-source theorem, every noncollinear
triple is contained in a 10-net carrying a bounded-degree plane graph.
Distances from the three sources have uniformly bounded additive error.
Each graph edge has unit length in the graph metric. -/
theorem main :
    ∃ D : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p : Fin 3 → Plane, AffineIndependent ℝ p →
        ∃ (N : Set Plane) (G : SimpleGraph N) (s : Fin 3 → N),
          (∀ i, (s i).val = p i) ∧
          (∀ y : Plane, ∃ x : N, dist y x.val ≤ 10) ∧
          G.Connected ∧ (∀ x, (G.neighborSet x).encard ≤ D) ∧ drawnInPlane G ∧
          ∀ (i : Fin 3) (x : N), |(G.dist (s i) x : ℝ) - dist (p i) x.val| ≤ C := by
  sorry

end OMA.S_arxiv_2606_13271
