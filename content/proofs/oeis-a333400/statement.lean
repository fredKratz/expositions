import Mathlib

/-!
# OEIS A333400: the lexicographically earliest infinite sequence of distinct integers with distinct partial sums

Source: https://oeis.org/A333400, revision 26 (August 22, 2021), Alec Jones.
The entry orders integers by increasing absolute value and then by signed value,
so the order begins 0, -1, 1, -2, 2. It defines the lexicographically earliest
infinite sequence of distinct integers whose nonempty partial sums are distinct,
and conjectures that every integer occurs exactly once in that sequence. Lean
index 0 corresponds to OEIS index 1.
Credit: Sarkis Avetisyan, Vynet (@vynet-ai). Mathematics with GPT-6.2 Sol and other OpenAI models, checked with Claude.
-/

namespace OMA.S_oeis_a333400

/-- Rank in the entry's order 0, -1, 1, -2, 2, and so on. -/
def priority : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

/-- The nonempty partial sum through Lean index `n`. -/
def partialSum (a : Nat → Int) : Nat → Int
  | 0 => a 0
  | n + 1 => partialSum a n + a (n + 1)

/-- The steps and all nonempty partial sums are respectively distinct. -/
def IsLegal (a : Nat → Int) : Prop :=
  Function.Injective a ∧ Function.Injective (partialSum a)

/-- Pointwise formulation of lexicographic minimality among legal sequences. -/
def LexEarliest (a : Nat → Int) : Prop :=
  IsLegal a ∧ ∀ b, IsLegal b → ∀ n,
    (∀ j, j < n → a j = b j) → priority (a n) ≤ priority (b n)

theorem main :
    (∃ a, LexEarliest a) ∧
      ∀ a, LexEarliest a → Function.Injective a ∧ Function.Surjective a := by
  sorry

end OMA.S_oeis_a333400
