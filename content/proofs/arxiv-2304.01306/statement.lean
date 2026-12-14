import Mathlib

namespace OMA.S_arxiv_2304_01306

open scoped BigOperators

/-- The normalized rigidity matrix of a placement of the complete graph.
Only the column with increasing endpoints represents each edge. -/
private noncomputable def rigidityMatrix {n d : ℕ} (p : Fin n → Fin d → ℝ) :
    Matrix (Fin n × Fin d) (Fin n × Fin n) ℝ :=
  fun (v, j) (u, w) =>
    if u < w then
      let length := Real.sqrt (∑ i : Fin d, (p u i - p w i) ^ 2)
      let direction := (p u j - p w j) / length
      if v = u then direction else if v = w then -direction else 0
    else 0

/-- The stiffness eigenvalue of ascending index `choose (d + 1) 2 + 1`
in the paper's one-based indexing. Mathlib orders its eigenvalues
in decreasing order. -/
private noncomputable def stiffnessGap {n d : ℕ} (p : Fin n → Fin d → ℝ) : ℝ :=
  let R := rigidityMatrix p
  let m := Fintype.card (Fin n × Fin d)
  let zeroModes := (d + 1).choose 2
  if h : zeroModes < m then
    (Matrix.isHermitian_mul_conjTranspose_self R).eigenvalues₀
      ⟨m - 1 - zeroModes, by omega⟩
  else 0

private noncomputable def completeConnectivity (n d : ℕ) : ℝ :=
  sSup {a | ∃ p : Fin n → Fin d → ℝ,
    affineSpan ℝ (Set.range p) = ⊤ ∧ stiffnessGap p = a}

/-- Lew, Nevo, Peled and Raz, arXiv:2304.01306, Conjecture 3.6
(https://arxiv.org/html/2304.01306).
The d-dimensional algebraic connectivity of the complete graph is
`1` up to order `2*d`, and `n/(2*d)` from that order onward. -/
theorem main :
    ∀ (d n : ℕ), 3 ≤ d → d + 1 ≤ n →
      completeConnectivity n d = if n ≤ 2 * d then 1 else (n : ℝ) / (2 * d) := by
  sorry

end OMA.S_arxiv_2304_01306
