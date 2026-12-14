import Mathlib

namespace OMA.S_arxiv_2503_11734

open scoped BigOperators

private noncomputable def walk (ξ : ℝ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 n, if Even (⌊2 * (j : ℝ) * ξ⌋ : ℤ) then 1 else -1

private def isRecord (ξ : ℝ) (n : ℕ) : Prop :=
  ∀ m < n, walk ξ m ≠ walk ξ n

/-- Ostrowski digits in least-significant-first order. The partial
denominator at index `i` is the usual continued-fraction term
`a_{i+1}`, since Mathlib stores `a₀` separately. -/
private def represents (ξ : ℝ) (digits : List ℕ) (n : ℕ) : Prop :=
  let frac := GenContFract.of ξ
  digits.getLast? ≠ some 0 ∧
    (∑ i : Fin digits.length, (digits.get i : ℝ) * frac.dens i.val) = (n : ℝ) ∧
    ∀ i : Fin digits.length,
      let digit := (digits.get i : ℝ)
      let bound := (frac.partDens.get? i.val).getD 0
      if i.val = 0 then digit < bound
      else digit ≤ bound ∧
        (digit = bound → digits[i.val - 1]? = some 0)

/-- Bruin and Fokkink, arXiv:2503.11734, Conjecture 7.
For every quadratic irrational rotation, a finite automaton reading
Ostrowski digits recognizes the record indices of the walk. -/
theorem main :
    ∀ ξ : ℝ, Irrational ξ → (minpoly ℚ ξ).natDegree = 2 →
      ∃ alphabet states : ℕ, ∃ M : DFA (Fin alphabet) (Fin states),
        (∀ n : ℕ, ∃ w : List (Fin alphabet), represents ξ (w.map Fin.val) n) ∧
        (∀ (n : ℕ) (w : List (Fin alphabet)), represents ξ (w.map Fin.val) n →
          (w ∈ M.accepts ↔ isRecord ξ n)) := by
  sorry

end OMA.S_arxiv_2503_11734
