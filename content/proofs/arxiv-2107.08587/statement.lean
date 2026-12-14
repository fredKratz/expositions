import Mathlib

/-!
# Minimal Tr ε² of relative units of norm 1 in the cyclotomic Z_2-extension

Source: https://arxiv.org/abs/2107.08587
Credit: @max-otc

Conjecture: for every n ≥ 1, min { Tr ε² : ε ∈ RE_n^+ \ {±1} } = 2^n (1 + 8 c_n),
with c_1 = 2 and c_n = 2 * round(2^n / 5) for n ≥ 2.
Conventions: B_n = Q(cos(π/2^(n+1))) inside ℝ, B_0 = ℚ. RE_n^+ is the set of units of the ring
of integers of B_n whose relative norm to B_(n-1) is 1. The relative norm is the product of σ ε
over the automorphisms σ of B_n fixing B_(n-1). Tr is the absolute trace B_n → ℚ.
-/

namespace OMA.S_arxiv_2107_08587

open Real

/-- The field B_n = Q(cos(π / 2^(n+1))) as a subfield of ℝ. -/
noncomputable def B (n : ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {Real.cos (π / 2 ^ (n + 1))}

/-- The constant c_n: c_1 = 2, and c_n = 2 * round(2^n / 5) for n ≥ 2. -/
noncomputable def c (n : ℕ) : ℤ :=
  if n = 1 then 2 else 2 * round ((2 : ℚ) ^ n / 5)

/-- ε ∈ B_n is a unit of the ring of integers, with relative norm to B_(n-1) equal to 1. -/
def IsREPlus (n : ℕ) (ε : B n) : Prop :=
  IsIntegral ℤ (ε : ℝ) ∧ IsIntegral ℤ ((ε⁻¹ : B n) : ℝ) ∧
  ∏ᶠ σ ∈ {σ : B n ≃ₐ[ℚ] B n | ∀ x : B n, (x : ℝ) ∈ B (n - 1) → σ x = x}, σ ε = 1

theorem main : ∀ n : ℕ, 1 ≤ n →
    IsLeast {t : ℚ | ∃ ε : B n, IsREPlus n ε ∧ ε ≠ 1 ∧ ε ≠ -1 ∧
      t = Algebra.trace ℚ (B n) (ε ^ 2)}
      ((2 : ℚ) ^ n * (1 + 8 * (c n : ℚ))) := by
  sorry

end OMA.S_arxiv_2107_08587
