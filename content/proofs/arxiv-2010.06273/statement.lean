import Mathlib

namespace OMA.S_arxiv_2010_06273

open Filter
open scoped Topology

private abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

private def sameRelativeOrder {k n : ℕ} (pattern : Perm k) (host : Perm n)
    (positions : Fin k → Fin n) : Prop :=
  ∀ i j, pattern i < pattern j ↔ host (positions i) < host (positions j)

private def avoids (B : (n : ℕ) → Set (Perm n)) {n : ℕ} (host : Perm n) : Prop :=
  ∀ k, ∀ pattern ∈ B k,
    ¬ ∃ positions : Fin k ↪o Fin n, sameRelativeOrder pattern host positions

/-- Keep the position blocks in place. In a skew sum the first position
block receives the larger values, so the two value blocks are exchanged. -/
private def blockSum (skew : Bool) {m n : ℕ} (left : Perm m) (right : Perm n) :
    Perm (m + n) :=
  let split := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm
  let blocks := Equiv.sumCongr left right
  if skew then
    (split.trans blocks).trans ((Equiv.sumComm (Fin m) (Fin n)).trans
      (finSumFinEquiv.trans (Equiv.cast (congrArg Fin (Nat.add_comm n m)))))
  else
    (split.trans blocks).trans split.symm

private def closedUnder (B : (n : ℕ) → Set (Perm n)) (skew : Bool) : Prop :=
  ∀ {m n : ℕ} (left : Perm m) (right : Perm n),
    avoids B left → avoids B right → avoids B (blockSum skew left right)

private def window {k n : ℕ} (start : ℕ) (fits : start + k ≤ n) :
    Fin k → Fin n :=
  fun i => ⟨start + i.val, by have hi := i.isLt; omega⟩

/-- The numerator counts consecutive occurrences by their starting position.
The denominator is the host length as in Remark 1.18. -/
private noncomputable def frequency {k n : ℕ} (pattern : Perm k) (host : Perm n) : ℝ :=
  ({start : ℕ | ∃ fits : start + k ≤ n,
    sameRelativeOrder pattern host (window start fits)}.ncard : ℝ) / n

private def feasibleRegion (B : (n : ℕ) → Set (Perm n)) (k : ℕ) :
    Set (Perm k → ℝ) :=
  {v | (∀ pattern, v pattern ∈ Set.Icc 0 1) ∧
    ∃ (sizes : ℕ → ℕ) (hosts : (t : ℕ) → Perm (sizes t)),
      (∀ t, avoids B (hosts t)) ∧ Tendsto sizes atTop atTop ∧
        ∀ pattern : Perm k,
          Tendsto (fun t => frequency pattern (hosts t)) atTop (𝓝 (v pattern))}

/-- Conjecture 1.13 of https://arxiv.org/abs/2010.06273.
If the permutations avoiding B are closed under direct sum or under
skew sum, their feasible region of consecutive-pattern frequencies is
the convex hull of a finite set. -/
theorem main :
    ∀ (B : (n : ℕ) → Set (Perm n)) (k : ℕ), 1 ≤ k →
      (closedUnder B false ∨ closedUnder B true) →
        ∃ points : Finset (Perm k → ℝ),
          feasibleRegion B k = convexHull ℝ (points : Set (Perm k → ℝ)) := by
  sorry

end OMA.S_arxiv_2010_06273
