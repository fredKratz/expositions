import Mathlib

/-!
# A combinatorial number game

Source: https://mathoverflow.net/questions/315018
Credit: @marcusbuffett

A position records the last number written. Reaching the target ends play,
so the next player loses there. Below the target, a winning move adds one
of the current number's nonzero decimal digits and leaves a losing position.
The recursion terminates because every move increases the number. Alice
is next to move after the prescribed opening writes of 1 and 2.
-/
namespace OMA.S_mo_315018

def winning (target k : ℕ) : Prop :=
  if h : k < target then
    ∃ d ∈ Nat.digits 10 k, ∃ _ : 0 < d, ¬ winning target (k + d)
  else False
termination_by target - k
decreasing_by omega

theorem main : ∀ target : ℕ, 36 < target → ¬ winning target 2 := by sorry

end OMA.S_mo_315018
