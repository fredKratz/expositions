import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Topology.Order.Basic

/-!
# Fixed-point property for linear orders with a uniform fine product topology

Source: https://mathoverflow.net/questions/488744

The type `ι` has cardinality λ. For each infinite `ι` and each cardinal κ strictly
greater than ℵ₀, the proposed answer is that there exists a nontrivial linear order
`L` for which every continuous self-map of the specified power has a fixed point.
The topology on `L` is its order topology. A generating box of the topology on
`ι → L` has open coordinate sets, strictly fewer than κ proper coordinate sets,
and a finite range of coordinate sets. Cardinal lifts compare sizes across universes.
-/

namespace OMA.S_mo_488744

open Set TopologicalSpace
open scoped Cardinal

universe u v w

/-- The generating boxes of the topology from the question. -/
def boxes {ι : Type u} {X : Type w} [TopologicalSpace X] (κ : Cardinal.{v}) :
    Set (Set (ι → X)) :=
  {B | ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧
    Cardinal.lift.{v} #{i | U i ≠ univ} < Cardinal.lift.{u} κ ∧
    (range U).Finite ∧ B = univ.pi U}

/-- The uniform fine product topology with the specified support bound. -/
abbrev fineTopology {ι : Type u} {X : Type w} [TopologicalSpace X] (κ : Cardinal.{v}) :
    TopologicalSpace (ι → X) :=
  generateFrom (boxes κ)

/-- Every pair of cardinals in the question admits such a linear order. -/
theorem main :
    ∀ (ι : Type u), Infinite ι → ∀ (κ : Cardinal.{v}), ℵ₀ < κ →
      ∃ (L : Type w) (_ : LinearOrder L) (_ : Nontrivial L) (τ : TopologicalSpace L),
        @OrderTopology L τ _ ∧
          ∀ f : (ι → L) → (ι → L),
            @Continuous _ _ (@fineTopology ι L τ κ) (@fineTopology ι L τ κ) f →
              ∃ x, f x = x := by
  sorry

end OMA.S_mo_488744
