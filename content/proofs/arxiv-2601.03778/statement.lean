import Mathlib

namespace OMA.S_arxiv_2601_03778

def Cubic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop := by
  classical
  exact G.IsRegularOfDegree 3

noncomputable def adjacencyCharacteristicPolynomial {n : ℕ} (G : SimpleGraph (Fin n)) :
    Polynomial ℤ := by
  classical
  exact (G.adjMatrix ℤ).charpoly

def HasPerfectMatching {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ mate : Fin n → Fin n, Function.Involutive mate ∧ ∀ v, G.Adj v (mate v)

/-- The negative answer proposed in Section 3 for spectral detection of perfect matchings. -/
theorem main :
    ∃ (n : ℕ) (G H : SimpleGraph (Fin n)),
      Cubic G ∧ Cubic H ∧
      adjacencyCharacteristicPolynomial G = adjacencyCharacteristicPolynomial H ∧
      HasPerfectMatching G ∧ ¬ HasPerfectMatching H := by
  sorry

end OMA.S_arxiv_2601_03778
