import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2504_01181

abbrev Embedding := (Fin 3 ⊕ Fin 3) → Fin 2 → ℝ

abbrev EdgeWeights := Fin 3 → Fin 3 → ℝ

/-- The unit direction on edge `ij`, with zero direction if its ends coincide. -/
noncomputable def direction (p : Embedding) (i j : Fin 3) (k : Fin 2) : ℝ :=
  (p (.inl i) k - p (.inr j) k) /
    Real.sqrt (∑ ℓ : Fin 2, (p (.inl i) ℓ - p (.inr j) ℓ) ^ 2)

/-- Squared Euclidean norm of the vector obtained by applying the normalized
rigidity matrix of the embedded complete bipartite graph to edge weights. -/
noncomputable def energy (p : Embedding) (w : EdgeWeights) : ℝ :=
  (∑ i : Fin 3, ∑ k : Fin 2, (∑ j : Fin 3, w i j * direction p i j k) ^ 2) +
  (∑ j : Fin 3, ∑ k : Fin 2, (∑ i : Fin 3, w i j * direction p i j k) ^ 2)

/-- The least eigenvalue of the lower stiffness matrix, by the Rayleigh
principle over unit vectors of edge weights. By Lemma 2.7 of the source
this is the fourth eigenvalue of the full stiffness matrix. -/
noncomputable def lowerEigenvalue (p : Embedding) : ℝ :=
  sInf {r : ℝ | ∃ w : EdgeWeights,
    (∑ i : Fin 3, ∑ j : Fin 3, (w i j) ^ 2) = 1 ∧ r = energy p w}

/-- Conjecture 7.2 of Jung and Lew on the planar algebraic connectivity of
the complete bipartite graph K₃,₃.
Source: https://arxiv.org/html/2504.01181 -/
theorem main :
    ∃ root : ℝ, 0 < root ∧
      176 * root ^ 4 - 200 * root ^ 3 + 47 * root ^ 2 + 18 * root - 9 = 0 ∧
      IsLUB (Set.range lowerEigenvalue) (2 * (1 - root)) := by
  sorry

end OMA.S_arxiv_2504_01181
