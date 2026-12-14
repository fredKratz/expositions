import Mathlib

namespace OMA.S_arxiv_2401_10743

def harmonicMultiplicity (n j : ℕ) : ℕ :=
  (n + j - 2).choose j + if j = 0 then 0 else (n + j - 3).choose (j - 1)

noncomputable def dirichletBranch (n j : ℕ) (R : ℝ) : ℝ :=
  if n = 2 ∧ j = 0 then (Real.log R)⁻¹
  else
    let p := R ^ (2 * j + (n - 2))
    (((j + (n - 2) : ℕ) : ℝ) * p + (j : ℝ)) / (p - 1)

noncomputable def neumannBranch (n j : ℕ) (R : ℝ) : ℝ :=
  if j = 0 then 0
  else
    let p := R ^ (2 * j + (n - 2))
    let a : ℝ := ((j + (n - 2) : ℕ) : ℝ)
    (j : ℝ) * a * (p - 1) / ((j : ℝ) * p + a)

noncomputable def sharpBound (n k : ℕ) (R : ℝ) : ℝ := by
  classical
  let values := (List.range (k + 1)).flatMap fun j =>
    List.replicate (harmonicMultiplicity n j) (dirichletBranch n j R) ++
    List.replicate (harmonicMultiplicity n j) (neumannBranch n j R)
  let ordered := values.mergeSort (fun a b => decide (a ≤ b))
  exact ordered[k]?.getD 0

/-- Conjecture 8, eventual attainment at a finite positive critical length. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ K : ℕ, ∀ k ≥ K,
      ∃ R : ℝ, 1 < R ∧ ∀ R' : ℝ, 1 < R' → sharpBound n k R' ≤ sharpBound n k R := by
  sorry

end OMA.S_arxiv_2401_10743
