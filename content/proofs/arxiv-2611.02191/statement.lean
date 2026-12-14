import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2611_02191

abbrev Adjacency (n : ℕ) := Fin n → Fin n → Bool

def HasDirectedDegrees {n : ℕ} (d : Fin n → ℕ) (A : Adjacency n) : Prop :=
  (∀ i : Fin n, A i i = false) ∧
  ∀ i : Fin n,
    (Finset.univ.filter fun j : Fin n => A i j = true).card = d i ∧
    (Finset.univ.filter fun j : Fin n => A j i = true).card = d i

abbrev Digraphs {n : ℕ} (d : Fin n → ℕ) :=
  {A : Adjacency n // HasDirectedDegrees d A}

abbrev Graphs {n : ℕ} (d : Fin n → ℕ) :=
  {A : Adjacency n // HasDirectedDegrees d A ∧ (∀ i j : Fin n, A i j = A j i)}

noncomputable def edgeCount {n : ℕ} (d : Fin n → ℕ) : ℝ :=
  ((∑ i : Fin n, d i : ℕ) : ℝ) / 2

/-- Conjecture 1.1 on simple graph and loopless digraph enumeration. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 0 < n → ∀ d : Fin n → ℕ,
        (∀ i, 0 < d i) → Nonempty (Graphs d) →
        Real.sqrt (Nat.card (Digraphs d) : ℝ) *
          Real.exp (-C * (n : ℝ) * Real.log (2 + edgeCount d / (n : ℝ))) ≤
          (Nat.card (Graphs d) : ℝ) := by
  sorry

end OMA.S_arxiv_2611_02191
