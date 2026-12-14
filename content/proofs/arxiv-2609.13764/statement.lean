import Mathlib

namespace OMA.S_arxiv_2609_13764

def HasBoxed2143 {n : ℕ} (word : Equiv.Perm (Fin n)) : Prop :=
  ∃ positions : Fin 4 → Fin n, StrictMono positions ∧
    word (positions 1) < word (positions 0) ∧
    word (positions 0) < word (positions 3) ∧
    word (positions 3) < word (positions 2) ∧
    ∀ j : Fin n,
      positions 0 ≤ j → j ≤ positions 3 →
      word (positions 1) ≤ word j → word j ≤ word (positions 2) →
        j ∈ Set.range positions

noncomputable def avoidanceCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun word : Equiv.Perm (Fin n) => ¬ HasBoxed2143 word).card

/-- Factorial growth of boxed 2143 avoidance, Conjecture 7.5. -/
theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c * (n : ℝ) * Real.log (n : ℝ) ≤ Real.log (avoidanceCount n : ℝ) ∧
        Real.log (avoidanceCount n : ℝ) ≤ C * (n : ℝ) * Real.log (n : ℝ) := by
  sorry

end OMA.S_arxiv_2609_13764
