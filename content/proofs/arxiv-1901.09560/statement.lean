import Mathlib

namespace OMA.S_arxiv_1901_09560

open Filter

/-- Each triangle containing `v` is counted by its other two vertices. -/
noncomputable def triangleDegree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  {e : Fin n × Fin n | e.1 < e.2 ∧ G.Adj v e.1 ∧ G.Adj v e.2 ∧ G.Adj e.1 e.2}.ncard

noncomputable def maxTriangleDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sSup (Set.range (triangleDegree G))

noncomputable def density {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  (G.edgeSet.ncard : ℝ) / (n.choose 2 : ℝ)

noncomputable def minNormalized (ρ : ℝ) (n : ℕ) : ℝ :=
  sInf {t | ∃ G : SimpleGraph (Fin n), ρ ≤ density G ∧
    t = (maxTriangleDegree G : ℝ) / ((n - 1).choose 2 : ℝ)}

noncomputable def tau (ρ : ℝ) : ℝ := liminf (minNormalized ρ) atTop

/-- The two linear branches of the upper bound in Theorem 1.4. -/
noncomputable def predicted (R ρ : ℝ) : ℝ :=
  if ρ ≤ R / (R + 1) - 1 / (3 * R * (R + 1)) then
    (R - 1) * (R - 2) / R^2 + 3 * (R - 1) / R * (ρ - (R - 1) / R)
  else
    R * (R - 1) / (R + 1)^2 - 3 * (R - 1) / (R + 1) * (R / (R + 1) - ρ)

/-- Conjecture 1.5, including the complete graph endpoint.
Source: https://arxiv.org/html/1901.09560 -/
theorem main :
    tau 1 = 1 ∧ ∀ r : ℕ, 0 < r → ∀ ρ : ℝ,
      let R : ℝ := r
      (R - 1) / R ≤ ρ → ρ ≤ R / (R + 1) → tau ρ = predicted R ρ := by
  sorry

end OMA.S_arxiv_1901_09560
