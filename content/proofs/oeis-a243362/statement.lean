import Mathlib

/-!
# OEIS A243362

Jaroslav Krizek's two conjectures appear in https://oeis.org/A243362.
The digit rule is defined in https://oeis.org/A243361 (OEIS Foundation, CC BY-SA 4.0).
A positive integer belongs to the sequence when each of the nine nonzero decimal digits occurs
exactly once among its positive divisors, after all zeros have been omitted.

The first conjecture says that infinitely many integers belong to the sequence.
The second says that exactly its first three terms are composite. The source gives these
three values explicitly. The sequence is listed in increasing order.
-/

namespace OMA.S_oeis_a243362

/-- Membership in the sequence. -/
def IsTerm (n : ℕ) : Prop :=
  0 < n ∧ ∀ d : Fin 9, (∑ k ∈ n.divisors, (Nat.digits 10 k).count (d.val + 1)) = 1

/-- Both conjectures from the OEIS entry, in source order. -/
theorem main :
    Set.Infinite {n : ℕ | IsTerm n} ∧
    {n : ℕ | IsTerm n ∧ 1 < n ∧ ¬ n.Prime} = {54023, 54203, 500407} := by
  sorry

end OMA.S_oeis_a243362
