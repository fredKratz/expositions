import Mathlib

/-!
Conjecture 9.1 of arXiv:2210.12251, tested on spoke graphs whose output is
the full binary shift. A regular spoke has an initial return with m ≥ 1 zeros
and increases the gap by d ≥ 1 on each traversal of its cycle. The only
degenerate spoke is the loop at the central state.

For a spoke with parameters (m,d), choose it at the central state with
probability b * 2^(-(m+1)) / (1 - 2^(-d)), and continue around its cycle
with probability 2^(-d) per traversal. Thus its contribution to the
probability of a return with n zeros is b * 2^(-(n+1)) if the gap belongs
to that spoke. The hypotheses assert that these transitions are stochastic
and give the fair-coin return distribution. The finite irreducible chain
has a stationary law. Returns to the central state regenerate, so the
stationary output is the fair Bernoulli process, the maximal-entropy
measure of the full binary shift. This gives P3 in the paper. The conclusion
is precisely the characterization of P2 by Theorem 8.1.
-/

namespace OMA.S_arxiv_2210_12251

def residue {k : ℕ} (m d : Fin k → ℕ) (i : Fin k) (n : ℕ) : Prop :=
  n % d i = m i % d i

noncomputable def half : ℚ := 1 / 2

open scoped BigOperators

theorem main : ∀ (k : ℕ) (m d : Fin k → ℕ) (b : Fin k → ℚ),
    (∀ i, 0 < m i ∧ 0 < d i ∧ 0 < b i) →
    (∑ i, b i * half ^ (m i + 1) / (1 - half ^ d i)) = half →
    (∀ n : ℕ, 0 < n →
      (∑ i, if n % d i = m i % d i ∧ m i ≤ n then b i else 0) = 1) →
    ∃ W : Finset (Fin k), ∀ n : ℕ,
      (W.filter (fun i => n % d i = m i % d i)).card =
        if ∃ i, n % d i = m i % d i then 1 else 0 := by
  sorry

end OMA.S_arxiv_2210_12251
