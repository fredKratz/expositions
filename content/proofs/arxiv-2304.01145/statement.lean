import Mathlib

open Filter

namespace OMA.S_arxiv_2304_01145

/-- Draws from a universe of `n` coupons, with `r` coupons per draw. -/
abbrev Draw (n r : ℕ) := {S : Finset (Fin n) // S.card = r}

/-- A walk with a uniform first draw and one replacement at each step has
equiprobable positive-length histories. This counts exactly the histories
that have missed at least one `s`-subset after `t` draws. -/
noncomputable def unfinishedHistoryCount (n r s t : ℕ) : ℕ :=
  Nat.card {history : Fin t → Draw n r //
    (∀ i j : Fin t, j.val = i.val + 1 →
      ((history i).val \ (history j).val).card = 1) ∧
    ∃ coupon : Draw n s, ∀ i, ¬ coupon.val ⊆ (history i).val}

/-- For `n > r ≥ s ≥ 1`, the expectation is the sum of the tail probabilities.
There are `n.choose r` first draws and `r * (n - r)` choices at each later step. -/
noncomputable def expectedCoverTime (n r s : ℕ) : ℝ :=
  1 + ∑' t : ℕ, (unfinishedHistoryCount n r s (t + 1) : ℝ) /
    ((n.choose r : ℝ) * ((r * (n - r) : ℕ) : ℝ) ^ t)

/-- Conjecture 2.4 of Athreya, Mukherjee and Mukherjee for the random walk
on `r`-subsets. Theorem 2.5 of the same paper proves the case `s = r`.
Source: https://arxiv.org/html/2304.01145 -/
theorem main :
    ∀ r s : ℕ, 1 ≤ s → s ≤ r →
      Tendsto (fun n : ℕ => expectedCoverTime n r s /
        (((r : ℝ) / s) * (n.choose s : ℝ) * Real.log (n.choose s : ℝ) /
          (r.choose s : ℝ))) atTop (nhds 1) := by
  sorry

end OMA.S_arxiv_2304_01145
