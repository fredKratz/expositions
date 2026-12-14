import Mathlib

/-! MathOverflow 82440. Both the rational and integral versions ask for
infinitely many cubes in sequence with strictly positive square differences. -/
namespace OMA.S_mo_82440

theorem main :
    (∃ u : ℕ → ℚ, ∀ n, ∃ d : ℚ, 0 < d ∧ u (n+1)^3 - u n^3 = d^2) ∧
    (∃ u : ℕ → ℤ, ∀ n, ∃ d : ℤ, 0 < d ∧ u (n+1)^3 - u n^3 = d^2) := by sorry

end OMA.S_mo_82440
