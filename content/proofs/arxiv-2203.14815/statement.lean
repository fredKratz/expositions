import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory

namespace OMA.S_arxiv_2203_14815

abbrev Point (n : ℕ) := Fin n → ℝ

def SymmetricConvexBody {n : ℕ} (K : Set (Point n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ ∀ x ∈ K, -x ∈ K

def elementaryPairing {n k : ℕ} (j : ℕ) (x : Fin k → Point n) : ℝ :=
  ∑ l : Fin n, ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∏ i ∈ I, x i l

def lpUnitBall (n j : ℕ) : Set (Point n) :=
  {x | (∑ l : Fin n, |x l| ^ j) ≤ 1}

/-- Kalantzopoulos and Saroglou, Conjecture 1.3. -/
theorem main :
    ∀ (n j k : ℕ), 0 < n → 2 ≤ j → j ≤ k →
      ∀ K : Fin k → Set (Point n), (∀ i, SymmetricConvexBody (K i)) →
      (∀ x : Fin k → Point n, (∀ i, x i ∈ K i) →
        elementaryPairing j x ≤ (Nat.choose k j : ℝ)) →
      (∏ i : Fin k, volume (K i)) ≤ (volume (lpUnitBall n j)) ^ k := by
  sorry

end OMA.S_arxiv_2203_14815
