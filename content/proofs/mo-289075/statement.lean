import Mathlib

/-!
# Is there a normal space with a G_δ-diagonal which is not submetrizable?

Source: https://mathoverflow.net/questions/289075 (Santi Spadaro, CC BY-SA).
Credit: @jeremyfo

The source: a space has a G_δ-diagonal if its diagonal can be written as the intersection of
countably many open subsets of the square. A space is submetrizable if it has a weaker
metrizable topology. Is there a normal space with a G_δ-diagonal which is not submetrizable?

`main` states that such a space exists, as the question is asked. A negative answer (every
normal space with a G_δ-diagonal is submetrizable) is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Normal is Mathlib's `NormalSpace` (disjoint closed sets have disjoint open neighbourhoods),
  with no separation axiom added. Nothing is lost for readers whose normal spaces are T1: a
  space with a G_δ-diagonal is automatically T1.
* The square carries the product topology, and a G_δ set is Mathlib's `IsGδ`.
* A weaker topology is a coarser one. In Mathlib's order on topologies the coarser topology
  is the larger one, hence `t ≤ t'` below.
* The space is taken in `Type`. Being normal, having a G_δ-diagonal and being submetrizable
  are invariant under homeomorphism, so the universe does not matter.

Not stated here: the possibly stronger variant of the source, which asks in addition for the
space to satisfy the countable chain condition.
-/

namespace OMA.S_mo_289075

/-- `X` has a G_δ-diagonal: the diagonal is the intersection of countably many open subsets
of the square `X × X`. -/
def HasGδDiagonal (X : Type) [TopologicalSpace X] : Prop :=
  IsGδ (Set.diagonal X)

/-- `X` is submetrizable: there is a coarser topology on `X` which is metrizable. -/
def Submetrizable (X : Type) [t : TopologicalSpace X] : Prop :=
  ∃ t' : TopologicalSpace X, t ≤ t' ∧ @TopologicalSpace.MetrizableSpace X t'

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      NormalSpace X ∧ HasGδDiagonal X ∧ ¬ Submetrizable X := by
  sorry

end OMA.S_mo_289075
