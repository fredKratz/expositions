import Mathlib

/-!
# Dates satisfying a polynomial congruence

For positive Gregorian dates, the equation reduces to a single residue test on the month times the year. The final clause gives three valid dates in the same month.

Source: https://mathoverflow.net/questions/270237
Credit: @marcusbuffett
-/

namespace OMA.S_mo_270237

def validDate (d m y : ℕ) : Prop :=
  0 < y ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧
    d ≤ (if m = 2 then
            if 400 ∣ y ∨ (4 ∣ y ∧ ¬ 100 ∣ y) then 29 else 28
          else if m ∈ [4, 6, 9, 11] then 30 else 31)

def equation (d m y : ℕ) : Prop := d^2 % 2 + (m*y + d^3) % 4 = 2

theorem main :
    (∀ d m y : ℕ, validDate d m y →
      (equation d m y ↔ (m*y) % 4 = if d % 4 = 1 then 0 else 2)) ∧
    (∀ d ∈ [1, 5, 9], validDate d 1 2024 ∧ equation d 1 2024) := by sorry

end OMA.S_mo_270237
