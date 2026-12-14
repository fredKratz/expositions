import Mathlib

namespace OMA.S_arxiv_2504_21204

open scoped BigOperators
open Finset

/-- The root of unity used in (5.10) of arXiv:2504.21204. -/
noncomputable def root (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n)

/-- The sum of a power and its inverse. -/
noncomputable def pair (z : ℂ) (j : ℕ) : ℂ := z ^ j + (z ^ j)⁻¹

/-- The contribution indexed by a nonzero exponent of the odd-order generator. -/
noncomputable def mixedTerm (k r t s q : ℕ) : ℂ :=
  ∑ l ∈ range (2 ^ k),
    ((-1 : ℂ) ^ (t * l) * root (2 ^ k) ^ (l * s) * pair (root (2 * r + 1)) (t * q) - 2) /
      (pair (root (2 ^ k)) l - (-1 : ℂ) ^ l * pair (root (2 * r + 1)) q)

/-- The APS invariant for the rank-two representation with parameters `t,s`,
given by Proposition 5.16. The three sums match the three classes of elements
in (5.11). -/
noncomputable def apsInvariant (k r t s : ℕ) : ℂ :=
  ((∑ l ∈ Ico 1 (2 ^ k),
      ((-1 : ℂ) ^ (t * l) * 2 * root (2 ^ k) ^ (l * s) - 2) /
        (pair (root (2 ^ k)) l - (-1 : ℂ) ^ l * 2)) +
    (∑ q ∈ Ico 1 (2 * r + 1), mixedTerm k r t s q) -
    (∑ _q ∈ range (2 * r + 1), ∑ l ∈ range (2 ^ k), 2 / pair (root (2 ^ (k + 1))) (2*l+1))) /
    ((2 : ℂ) ^ (k + 1) * (2 * (r : ℂ) + 1))

/-- Conjecture 5.18 of Arciniega-Nevárez, Cisneros-Molina and Romano-Velázquez
(arXiv:2504.21204). The first invariant agrees for equal `s` and equal parity
of `t` by Proposition 5.12. The parameter ranges are the irreducible
representatives in §3.3 and the group range is presentation (6). -/
theorem main : ∀ k r s t₁ t₂ : ℕ, 1 < k → 1 ≤ r → s < 2 ^ (k - 1) →
    1 ≤ t₁ → t₁ ≤ 2 * r → 1 ≤ t₂ → t₂ ≤ 2 * r → t₁ % 2 = t₂ % 2 →
    apsInvariant k r t₁ s = apsInvariant k r t₂ s → t₁ = t₂ := by sorry

end OMA.S_arxiv_2504_21204
