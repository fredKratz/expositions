import Mathlib

namespace OMA.S_arxiv_2201_08908

/-- Nonidentity elements of SL₃(ℤ) whose cube is the identity. -/
abbrev Vertex := { A : Matrix (Fin 3) (Fin 3) ℤ // A.det = 1 ∧ A ^ 3 = 1 ∧ A ≠ 1 }

/-- The 334-triangle graph on its nonidentity vertices. The two product orders
are conjugate, so give the same fourth-power test. -/
def triangleGraph : SimpleGraph Vertex where
  Adj A B := A ≠ B ∧ ((A.val * B.val) ^ 4 = 1 ∨ (B.val * A.val) ^ 4 = 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Egge and Polley, arXiv:2201.08908, Conjecture 3.4. -/
theorem main : triangleGraph.chromaticNumber = 4 := by sorry

end OMA.S_arxiv_2201_08908
