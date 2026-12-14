import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Rank

namespace OMA.S_arxiv_2603_29978

def IsProgressionFace {n : ℕ} (k : ℕ) (F : Finset (Fin n)) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ a + k * d < n ∧
    ∀ v ∈ F, ∃ j : Fin (k + 1), v.val = a + j.val * d

noncomputable def faces (n k q : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ.powersetCard q).filter (IsProgressionFace k)

def multiplicationMatrix (n k q : ℕ) :
    Matrix ↥(faces n k (q + 1)) ↥(faces n k q) ℚ :=
  fun B A => if A.val ⊆ B.val then 1 else 0

/-- Rank of multiplication by the sum of all variables on the face bases. -/
def HasWeakLefschetz (n k : ℕ) : Prop :=
  ∀ q : ℕ, (multiplicationMatrix n k q).rank =
    min (faces n k q).card (faces n k (q + 1)).card

/-- The odd and even cases of Conjecture 6.1 in characteristic zero. -/
theorem main :
    ∀ k : ℕ, 3 ≤ k →
      (Odd k → ∃ N : ℕ, k < N ∧ ∀ n ≥ N, ¬ HasWeakLefschetz n k) ∧
      (Even k → ∀ n : ℕ, k < n → HasWeakLefschetz n k) := by
  sorry

end OMA.S_arxiv_2603_29978
