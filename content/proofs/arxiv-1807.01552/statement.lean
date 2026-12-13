import Mathlib

/-!
Makai and Zemánek, problem preceding Theorem 18 (https://arxiv.org/abs/1807.01552).
The distance between two components is at least the minimum root separation
exactly when every pair of points in those components is at least that far apart.
For a finite list of distinct roots, this says that some pair of different roots
is at most as far apart as the two points.
-/

namespace OMA.S_arxiv_1807_01552

def zeros (r : List ℂ) (A : Type*) [Ring A] [Algebra ℂ A] : Set A :=
  {a | (r.map fun z => a - algebraMap ℂ A z).prod = 0}

def separated {A : Type*} [NormedAddCommGroup A] (r : List ℂ) (s : Set A) : Prop :=
  ∀ a b : s, b ∉ connectedComponent a →
    ∃ u ∈ r, ∃ v ∈ r, u ≠ v ∧ ‖u - v‖ ≤ ‖(a : A) - b‖

theorem main : ∀ r : List ℂ, r.Nodup → 2 ≤ r.length →
    (∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A],
      separated r (zeros r A)) ∧
    ((∀ z ∈ r, z.im = 0) → ∀ (A : Type) [CStarAlgebra A],
      separated r {a : A | a ∈ zeros r A ∧ IsSelfAdjoint a}) := by sorry

end OMA.S_arxiv_1807_01552
