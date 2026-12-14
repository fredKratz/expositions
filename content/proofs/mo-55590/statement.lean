import Mathlib

/-!
# Turán inequality for multivariate power sums

Source: https://mathoverflow.net/questions/55590
Credit: @marcusbuffett

The concrete question takes Pₙ to be the sum of the nth powers and A(n) = (n+2)/(n+1).
-/

namespace OMA.S_mo_55590

def powerSum {k : ℕ} (x : Fin k → ℝ) (n : ℕ) : ℝ := ∑ i, x i ^ n

theorem main : ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → ℝ), (∀ i, 0 < x i) →
    ∀ n : ℕ, 1 < n → powerSum x (n + 1) * powerSum x (n - 1) <
      ((n : ℝ) + 2) / (n + 1) * powerSum x n ^ 2 := by sorry

end OMA.S_mo_55590
