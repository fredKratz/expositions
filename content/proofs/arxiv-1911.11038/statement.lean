import Mathlib

namespace OMA.S_arxiv_1911_11038

private def isSubpartition (μ large : Finset ℕ) : Prop :=
  ∀ x ∈ μ, (μ.filter (fun y => x ≤ y)).card ≤ (large.filter (fun y => x ≤ y)).card

private noncomputable def subpartitionCount (N : ℕ) (large : Finset ℕ) : ℕ :=
  {μ : Finset ℕ | μ ⊆ Finset.Icc 1 N ∧ isSubpartition μ large}.ncard

private def partitionOf (N v : ℕ) (large : Finset ℕ) : Prop :=
  large ⊆ Finset.Icc 1 N ∧ (∑ x ∈ large, x) = v

private def isExtremalShape (N : ℕ) (large : Finset ℕ) : Prop :=
  (∃ i ≤ N, large = (Finset.Icc 1 N).erase i) ∨
  (∃ j k : ℕ, 0 < j ∧ j ≤ N ∧ k < j ∧
    large = Finset.Icc j N ∪ (if k = 0 then ∅ else {k}))

/-- Nicklasson, Conjecture B.1 (https://arxiv.org/abs/1911.11038), the
partition formulation of Conjecture 3.4. Among the strict partitions in
the specified size range, a lex or reverse-lex shape minimizes the
number of strict subpartitions. A zero omitted or appended part
represents the corresponding shape without a change to its positive parts. -/
theorem main :
    ∀ N v : ℕ, 0 < N → 0 < v → N.choose 2 ≤ v → v ≤ (N + 1).choose 2 →
      ∃ large : Finset ℕ, partitionOf N v large ∧ isExtremalShape N large ∧
        ∀ μ : Finset ℕ, partitionOf N v μ →
          subpartitionCount N large ≤ subpartitionCount N μ := by
  sorry

end OMA.S_arxiv_1911_11038
