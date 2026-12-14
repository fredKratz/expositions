import Mathlib

namespace OMA.S_arxiv_2610_21627

def growthPeriod (p q r : ℕ) : ℕ :=
  Nat.gcd p q * r ^ 2 + Nat.gcd p r * q ^ 2 + Nat.gcd q r * p ^ 2 + p * q * r

def GrowthSequence (p q r : ℕ) (k : ℕ → ℤ) : Prop :=
  let lag := p + q + r
  (∀ n : ℕ, 1 ≤ n → n < lag → k n = 0) ∧ k lag = 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      k (n + lag) =
        max (k (n + p) + k (n + (lag - p)))
          (max (k (n + q) + k (n + (lag - q)))
            (k (n + r) + k (n + (lag - r)))) - k n

/-- Exact periodic correction to the quadratic Gale–Robinson growth sequence. -/
theorem main :
    ∀ (p q r : ℕ), 1 ≤ p → p < q → q < r → Nat.gcd (Nat.gcd p q) r = 1 →
      ∀ k : ℕ → ℤ, GrowthSequence p q r k →
        let period := growthPeriod p q r
        ∀ n : ℕ, 1 ≤ n →
          2 * (period : ℤ) * k (n + period) - ((n + period : ℕ) : ℤ) ^ 2 =
            2 * (period : ℤ) * k n - (n : ℤ) ^ 2 := by
  sorry

end OMA.S_arxiv_2610_21627
