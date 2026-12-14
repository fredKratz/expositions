import Mathlib

open Filter

namespace OMA.S_arxiv_2201_08767

noncomputable def upperDensity (A : Set ℕ) : ℝ := by
  classical
  exact limsup (fun n : ℕ =>
    ((((Finset.Icc 1 n).filter fun v => v ∈ A).card : ℕ) : ℝ) / (n : ℝ)) atTop

/-- Day and Lo's Conjecture 1.5 for complete bipartite graphs on the positive integers. -/
theorem main :
    ∀ (k : ℕ), 0 < k → ∀ (V W : Set ℕ),
      V.Infinite → W.Infinite → Disjoint V W → V ∪ W = Set.Ioi 0 →
      ∀ color : V → W → Fin k,
        ∃ (c : Fin k) (path : ℕ ↪ ℕ),
          (∀ i : ℕ,
            (∃ (u : V) (v : W),
              path i = u.val ∧ path (i + 1) = v.val ∧ color u v = c) ∨
            (∃ (u : V) (v : W),
              path i = v.val ∧ path (i + 1) = u.val ∧ color u v = c)) ∧
          (1 : ℝ) / (k : ℝ) ≤ upperDensity (Set.range path) := by
  sorry

end OMA.S_arxiv_2201_08767
