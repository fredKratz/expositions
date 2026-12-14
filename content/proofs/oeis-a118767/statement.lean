import Mathlib

/-!
Fixed points of the decimal edit-distance permutation A118763.

Sources: https://oeis.org/A118767 and https://oeis.org/A118763
Credit: @arod19

A118764 is the inverse of A118763, and A118765 and A118766 are their
respective squares. Every fixed point of A118763 therefore appears in A118767.
The conjecture is read as the existence of a fixed point strictly above 10^8.
-/

namespace OMA.S_oeis_a118767

/-- Decimal digits in reading order, including the single digit for zero. -/
def decimalDigits (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits 10 n).reverse

/-- Exactly one insertion, deletion, or substitution of a digit. -/
def OneEdit (xs ys : List ℕ) : Prop :=
  ∃ stem tail : List ℕ, ∃ d : ℕ,
    (xs = stem ++ tail ∧ ys = stem ++ (d :: tail)) ∨
    (xs = stem ++ (d :: tail) ∧ ys = stem ++ tail) ∨
    (∃ e : ℕ, d ≠ e ∧ xs = stem ++ (d :: tail) ∧ ys = stem ++ (e :: tail))

/-- The entries from index zero through index n follow the rule of A118763. -/
def GreedyPrefix (a : ℕ → ℕ) (n : ℕ) : Prop :=
  a 0 = 0 ∧ ∀ j < n,
    IsLeast {k : ℕ | (∀ i ≤ j, a i ≠ k) ∧ OneEdit (decimalDigits (a j)) (decimalDigits k)}
      (a (j + 1))

theorem main : ∃ n : ℕ, 10 ^ 8 < n ∧ ∃ a : ℕ → ℕ, GreedyPrefix a n ∧ a n = n := by
  sorry

end OMA.S_oeis_a118767
