import Mathlib

/-! The sequence has positive indices and values. Extending it at zero by
a(0)=0 lets us state the permutation and involution on ℕ. A decimal place is
included only if it lies within the written representation of the number. -/
namespace OMA.S_oeis_a380671
def share (n m : ℕ) : Prop := ∃ k : Fin (n+1), ∃ j : Fin (m+1),
  10^(k:ℕ) ≤ n ∧ 10^(j:ℕ) ≤ m ∧ n/10^(k:ℕ)%10=m/10^(j:ℕ)%10

def eligible (n m : ℕ) : Prop := 0 < m ∧ n.Coprime m ∧ share n m
noncomputable def pick (n : ℕ) (used : List ℕ) : ℕ :=
  sInf {m | eligible n m ∧ m ∉ used}
noncomputable def used : ℕ→List ℕ
  | 0 => []
  | n+1 => (pick (n+1) (used n)) :: used n
noncomputable def a : ℕ→ℕ
  | 0 => 0
  | n+1 => pick (n+1) (used n)

/-- An entirely explicit upper bound on the location of a violation of 100. -/
def cutoff := Nat.factorial 102 * (10^200+1)

/-- The original conjunction in the OEIS comment. -/
def Statement : Prop :=
  Function.Bijective a ∧ (∀ i : ℕ, 0 < i → Nat.dist i (a i) < 100)

theorem main : Statement := by sorry
end OMA.S_oeis_a380671
