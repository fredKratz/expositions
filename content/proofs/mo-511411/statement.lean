import Mathlib

/-!
# Does a transitive group action on an infinite locally finite graph have to move most points?
Source: https://mathoverflow.net/questions/511411

The asker asks whether every infinite connected locally finite vertex-transitive graph has
a transitive subgroup of automorphisms whose nonidentity elements always move a point of
each maximal distance-separated set, within a bounded multiple of the separation from
any moved vertex. The answer is negative. In the counterexample every transitive subgroup
contains a nonidentity automorphism fixing an entire maximal 3-independent set pointwise.
Thus even dropping the proximity bound cannot give a positive answer, and choosing the
transitive subgroup using neighbor generators cannot help. One separation value suffices,
since the asker requires the property for every `L`. In this example, choosing one fixed
vertex in every `L`-th layer gives the same failure for every `L ≥ 3`, though only `L = 3`
is formalized. The page has no such answer.
-/

namespace OMA.S_mo_511411

def Separated {V : Type} (G : SimpleGraph V) (L : ℕ) (Z : Set V) : Prop :=
  Z.Pairwise fun x y => L ≤ G.dist x y

theorem main :
    ∃ (V : Type) (G : SimpleGraph V), Infinite V ∧ G.Connected ∧
      (∀ x, (G.neighborSet x).Finite) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y) ∧
      ∀ Γ : Subgroup (G ≃g G), (∀ x y, ∃ g ∈ Γ, g x = y) →
        ∃ (g : G ≃g G) (Z : Set V), g ∈ Γ ∧ g ≠ 1 ∧
          Separated G 3 Z ∧
          (∀ Y : Set V, Z ⊆ Y → Separated G 3 Y → Y ⊆ Z) ∧
          ∀ z ∈ Z, g z = z := by
  sorry

end OMA.S_mo_511411
