import Mathlib
/-! # Metric(s) on Grassmann Manifold and Plucker Embedding
Source: https://mathoverflow.net/questions/208467

The proposed determinant formula is not a tangent-space metric. For every
plane dimension N ≥ 2 and every positive codimension, at the standard plane
with orthonormal frame X = [I;0], there is a nonzero horizontal tangent V
(XᴴV = 0) with det(VᴴV) = 0. Thus it fails positive definiteness.
The row index is a disjoint union for the ambient decomposition ℂᴺ ⊕ ℂᴷ.
-/
namespace OMA.S_mo_208467

def standardFrame (n k : ℕ) :
    Matrix (Fin (n+2) ⊕ Fin (k+1)) (Fin (n+2)) ℂ :=
  Matrix.fromRows 1 0

/-- Horizontal tangent representatives for the Grassmannian at the standard frame. -/
def IsTangent (n k : ℕ)
    (V : Matrix (Fin (n+2) ⊕ Fin (k+1)) (Fin (n+2)) ℂ) : Prop :=
  (standardFrame n k).conjTranspose * V = 0

/-- Failure of positive definiteness of the proposed determinant pairing,
for all nontrivial codimensions and all plane dimensions at least two. -/
theorem main : ∀ n k : ℕ,
    ∃ V : Matrix (Fin (n+2) ⊕ Fin (k+1)) (Fin (n+2)) ℂ,
      IsTangent n k V ∧ V ≠ 0 ∧ (V.conjTranspose * V).det = 0 := by
  sorry
end OMA.S_mo_208467
