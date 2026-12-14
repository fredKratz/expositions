import Mathlib

/-!
# The proposed maximum of a sum of two binomial tails

Source: https://mathoverflow.net/questions/271471, Oliver (2017).
The edited conjecture assumes an even number of trials. Both tail inequalities
include equality; this matters when the common threshold is an integer.
-/
namespace OMA.S_mo_271471

/-- Probability of exactly j successes in n independent trials with
success probability p. The caller restricts j to the support 0,...,n. -/
def mass (n j : ℕ) (p : ℝ) : ℝ := n.choose j * p^j * (1-p)^(n-j)

/-- Sum of the upper tail at parameter p and the lower tail at parameter p+d.
The two binomial variables are independent in the question; only their
marginals occur in the sum. -/
noncomputable def score (n : ℕ) (p d : ℝ) : ℝ :=
  let t := (p+d/2)*n
  (∑ j ∈ Finset.range (n+1), if t ≤ j then mass n j p else 0) +
    ∑ j ∈ Finset.range (n+1), if (j:ℝ) ≤ t then mass n j (p+d) else 0

theorem main : ∀ n : ℕ, Even n → ∀ d : ℝ, 0 < d → d < 1 →
    ∀ p : ℝ, 0 < p → p < 1-d → score n p d ≤ score n ((1-d)/2) d := by
  sorry

end OMA.S_mo_271471
