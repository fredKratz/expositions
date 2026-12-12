import Mathlib

/-!
# The Schur degree of additive sets, Conjecture 5.6

Source: https://arxiv.org/abs/2006.01502 (v1, 2 Jun 2020)
Authors: Shalom Eliahou and Maria Pastora Revuelta.

Conjecture 5.6: "Let n ≥ 2. Then L(n) = S(n − 1) + 1. That is, every sequence A in N+ of
length |A| = S(n − 1) + 1 and average µ(A) ≤ n satisfies sdeg(Â) ≥ n."

Definitions from the paper.
* A subset of an abelian group is sumfree if it contains no elements x, y, z with x + y = z
  (x = y allowed: Example 5.2 treats {1, 2} and {2, 4} as not sumfree).
* Definition 2.1: sdeg(X) is the smallest n ≥ 1 such that X can be covered by n sumfree
  subsets. For n ≥ 2, sdeg(X) ≥ n means exactly that X cannot be covered by n − 1 sumfree
  subsets of X (a cover by fewer sets can be padded with empty sets). This is `¬ CoverableBy`.
* Notation 2.2: for A = (a_1, ..., a_N), Â is the set of block sums a_k + ... + a_l,
  1 ≤ k ≤ l ≤ N. With 0-based list indices this is the sum of `(A.take j).drop i`, i < j ≤ N.
* Introduction: the Schur number S(m) is the number such that [1, N] can be partitioned into
  m sumfree parts if and only if N ≤ S(m). We take S(m) to be the supremum of the set of N for
  which [1, N] can be covered by m sumfree subsets (covering and partitioning are equivalent,
  as subsets of sumfree sets are sumfree). For m ≥ 1 this set is a nonempty finite initial
  segment of ℕ by Schur's theorem, so the supremum is its maximum.
* The average µ(A) = σ(A)/|A| ≤ n is written as σ(A) ≤ n |A|.

We state the "That is" form, which is how the authors spell the conjecture out; it is
equivalent to L(n) = S(n − 1) + 1 given the lower bound L(n) ≥ S(n − 1) + 1 of
Proposition 5.3.
-/

namespace OMA.S_arxiv_2006_01502

/-- X is sumfree: there are no x, y, z in X (not necessarily distinct) with x + y = z. -/
def SumFree (X : Set ℕ) : Prop := ∀ x ∈ X, ∀ y ∈ X, x + y ∉ X

/-- X can be covered by m sumfree subsets of X; for m ≥ 1 this says sdeg(X) ≤ m. -/
def CoverableBy (X : Set ℕ) (m : ℕ) : Prop :=
  ∃ C : Fin m → Set ℕ, (∀ i, C i ⊆ X ∧ SumFree (C i)) ∧ X ⊆ ⋃ i, C i

/-- The Schur number S(m): the largest N such that [1, N] is a union of m sumfree sets. -/
noncomputable def schur (m : ℕ) : ℕ := sSup {N : ℕ | CoverableBy (Set.Icc 1 N) m}

/-- Â: the set of block sums a_k + ... + a_l (1 ≤ k ≤ l ≤ |A|) of the sequence A. -/
def blockSums (A : List ℕ) : Set ℕ :=
  {s | ∃ i j, i < j ∧ j ≤ A.length ∧ s = ((A.take j).drop i).sum}

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ A : List ℕ, (∀ a ∈ A, 0 < a) →
    A.length = schur (n - 1) + 1 → A.sum ≤ n * A.length →
    ¬ CoverableBy (blockSums A) (n - 1) := by
  sorry

end OMA.S_arxiv_2006_01502
