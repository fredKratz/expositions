import Mathlib

/-!
# A192416: Forming the sequence of squarefree numbers

Source: https://oeis.org/A192416
Credit: @Aryan-Poonacha

Indices start at zero here, so index zero denotes the first term in OEIS.
-/

namespace OMA.S_oeis_a192416

/-- The forming transformation of A191612. After the first term, take
the unique multiple of the gap lying above the previous input term
and at most the current input term. -/
def forming (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => b 0
  | n + 1 => b (n + 1) - b (n + 1) % (b (n + 1) - b n)

/-- A192416 is the image of the increasing squarefree numbers under forming. -/
noncomputable def a : ℕ → ℕ := forming (Nat.nth Squarefree)

/-- A191612 calls a sequence totally formed when it is fixed by forming:
it then also belongs to its own inverse image under forming. -/
theorem main : forming a = a := by
  sorry

end OMA.S_oeis_a192416
