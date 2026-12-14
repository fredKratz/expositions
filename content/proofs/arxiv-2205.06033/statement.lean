import Mathlib

/-! Question 11 of arXiv:2205.06033. The multiplicities in E may be zero,
as stipulated in section 6. The eventual bound may depend on L, s and V. -/
namespace OMA.S_arxiv_2205_06033

def Ipart (L s : ℕ) (V : Finset ℕ) {N : ℕ} (p : Nat.Partition N) : Prop :=
  s ∈ p.parts ∧ ∀ k ∈ p.parts, s ≤ k ∧ k ≤ L + s ∧ k ∉ V

def Epart (L s : ℕ) (V : Finset ℕ) {N : ℕ} (p : Nat.Partition N) : Prop :=
  p.parts ≠ 0 ∧ (∀ k ∈ p.parts, s < k ∧ k ≤ L + s) ∧
    ∀ k ∈ V, ∃ r : ℕ, p.parts.count k = r ^ (V.card - 1)

theorem main : ∀ (L s : ℕ) (V : Finset ℕ), 0 < L → 0 < s →
    V ⊆ Finset.Icc (s+1) (L+s) → 2 ≤ V.card → ∃ M : ℕ, ∀ N ≥ M,
    Nat.card {p : Nat.Partition N // Ipart L s V p} ≤
      Nat.card {p : Nat.Partition N // Epart L s V p} := by sorry

end OMA.S_arxiv_2205_06033
