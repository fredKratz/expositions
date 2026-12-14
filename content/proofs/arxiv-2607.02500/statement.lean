import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Chain
import Mathlib.SetTheory.Cardinal.NatCard

namespace OMA.S_arxiv_2607_02500

/-- An ω-indexed linear sum of infinite co-well-founded blocks. -/
def HasForbiddenSum {P : Type} (r : P → P → Prop) (C : Set P) : Prop :=
  ∃ B : ℕ → Set P,
    C = ⋃ i, B i ∧
    (∀ i, (B i).Infinite ∧
      ¬ ∃ f : ℕ → P, (∀ j, f j ∈ B i) ∧ (∀ j, r (f j) (f (j + 1)))) ∧
    ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, r x y

def Vacillating (P : Type) [PartialOrder P] : Prop :=
  ∀ C : Set P, IsChain (· ≤ ·) C →
    (∀ x ∉ C, ∀ y ∈ C, ∀ z ∈ C, y < x → x < z → ¬ IsChain (· ≤ ·) (insert x C)) →
    ¬ HasForbiddenSum (· < ·) C ∧ ¬ HasForbiddenSum (fun x y => y < x) C

/-- Question 9.4 on disjoint chains in countable vacillating FAC posets. -/
theorem main :
    ∀ (P : Type) [PartialOrder P] [Countable P],
      (∀ A : Set P, IsAntichain (· ≤ ·) A → A.Finite) →
      Vacillating P → ∀ k : ℕ, 2 ≤ k →
      ∃ C : Fin k → Set P,
        (∀ i, IsChain (· ≤ ·) (C i)) ∧
        (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
        ∃ partition : Setoid P, ∀ q : Quotient partition,
          let A : Set P := {x | Quotient.mk partition x = q}
          IsAntichain (· ≤ ·) A ∧
            Nat.card {i : Fin k // (A ∩ C i).Nonempty} = min A.ncard k := by
  sorry

end OMA.S_arxiv_2607_02500
