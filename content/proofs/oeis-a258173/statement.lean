import Mathlib

/-!
# Products of the heights of the peaks of Dyck paths

Sources: https://oeis.org/A258173 and https://oeis.org/A371567.

walk counts the total weight of every completion from a given height,
with u upsteps remaining. It must end at height zero, so the number of
remaining downsteps is u+h. A downstep is available only at positive
height. When it immediately follows an upstep, the intervening peak has
height h and its weight is multiplied in exactly once. The empty path
has weight one. Initially there are n upsteps, the height is zero and
the flag is false, so the total ranges over all Dyck paths of semilength n.

The comparison array is defined independently by its initial row and
by the recurrence in the title of A371567. Column zero is shifted by
one in the conjecture.
-/

namespace OMA.S_oeis_a258173

def walk : ℕ → ℕ → Bool → ℕ
  | 0,0,_ => 1
  | u+1,0,_ => walk u 1 true
  | 0,h+1,b => (if b then h+1 else 1) * walk 0 h false
  | u+1,h+1,b => walk u (h+2) true + (if b then h+1 else 1) * walk (u+1) h false
termination_by u h _ => 2*u+h
decreasing_by all_goals omega

def a (n : ℕ) : ℕ := walk n 0 false

def table : ℕ → ℕ → ℕ
  | 0,k => k+1
  | n+1,k => table n (k+1) + (k+1) * ∑ j ∈ Finset.range (k+1), table n j

theorem main : a 0 = 1 ∧ ∀ n : ℕ, 0 < n → a n = table (n-1) 0 := by
  sorry

end OMA.S_oeis_a258173
