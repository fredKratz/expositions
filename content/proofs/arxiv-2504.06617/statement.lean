import Mathlib

/-!
Trees with prescribed maximum degree and spectral radius, Problem 1 of
Fengming Dong and Ruixue Zhang, https://arxiv.org/abs/2504.06617.
For a connected finite graph its adjacency matrix is nonnegative and
irreducible, so its spectral radius is characterized by a strictly positive
eigenvector (Perron–Frobenius). The neighbor sum is adjacency multiplication.
-/
namespace OMA.S_arxiv_2504_06617

def HasRadius {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : ℝ) : Prop :=
  ∃ f : Fin n → ℝ, (∀ v, 0 < f v) ∧ ∀ v, a * f v = ∑ w ∈ G.neighborFinset v, f w

def TreeRadius (a : ℝ) : Prop :=
  ∃ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    G.IsTree ∧ HasRadius G a

theorem main : ∀ a : ℝ, TreeRadius a → a ≠ 1 → ∀ r : ℕ,
    a^2 / 4 + 1 < r → (r : ℝ) ≤ a^2 →
    ∃ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.IsTree ∧ HasRadius G a ∧ G.maxDegree = r := by sorry

end OMA.S_arxiv_2504_06617
