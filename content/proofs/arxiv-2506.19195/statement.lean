import Mathlib

/-!
# Connectivity at infinity of Bieri–Stallings groups

Source: https://arxiv.org/html/2506.19195#S1 (Mihalik, Conjecture 1.2)
Credit: @romechenko

The universal cover of a classifying CW complex is restricted to the
preimage of its finite `(n - 1)`-skeleton. Connectivity at infinity is
expressed in that subspace by extending spheres of dimensions through
`n - 2` to disks outside a prescribed compact set.
-/

namespace OMA.S_arxiv_2506_19195

open Set Topology
open scoped BigOperators

/-- The homomorphism taking both free generators to the generator of ℤ. -/
def exponentSum : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd 1

/-- The sum of exponent sums across all free group factors. -/
def totalExponent (n : ℕ) : (Fin n → FreeGroup (Fin 2)) →* Multiplicative ℤ where
  toFun w := ∏ i, exponentSum (w i)
  map_one' := by simp
  map_mul' w v := by simp [Pi.mul_apply, Finset.prod_mul_distrib]

abbrev BieriStallings (n : ℕ) := (totalExponent n).ker

abbrev UnitSphere (k : ℕ) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1

abbrev UnitDisk (k : ℕ) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1

/-- Every sphere of dimension at most `k` sufficiently far out
extends to a disk in the complement of the prescribed compact set. -/
def IsConnectedAtInfinity (k : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (K : Set X), IsCompact K →
    ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧
      ∀ j ≤ k, ∀ f : UnitSphere (j + 1) → X, Continuous f → range f ⊆ Lᶜ →
        ∃ g : UnitDisk (j + 1) → X, Continuous g ∧ range g ⊆ Kᶜ ∧
          ∀ x, g (Set.inclusion Metric.sphere_subset_closedBall x) = f x

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ (X Y : Type) (tx : TopologicalSpace X) (ty : TopologicalSpace Y),
        letI := tx
        letI := ty
        ∃ (hx : T2Space X) (cw : CWComplex (univ : Set X)),
          letI := hx
          letI := cw
          PathConnectedSpace X ∧ ContractibleSpace Y ∧
            (∀ j ≤ n - 1, Finite (RelCWComplex.cell (univ : Set X) j)) ∧
            ∃ (x : X) (p : Y → X),
              Nonempty (FundamentalGroup X x ≃* BieriStallings n) ∧
                Function.Surjective p ∧ IsCoveringMap p ∧
                IsConnectedAtInfinity (n - 2)
                  (p ⁻¹' (CWComplex.skeleton (univ : Set X) (↑(n - 1)) : Set X)) := by
  sorry

end OMA.S_arxiv_2506_19195
