import Mathlib

/-!
# Is there a Hausdorff space whose covering problem has intermediate complexity?

Source: https://mathoverflow.net/questions/376962
Credit: @bufoproover

Does there exist a second-countable Hausdorff space that is properly
Π⁰_α-describable for some countable ordinal α > 2? An ordinal is countable
when the set of ordinals strictly below it is countable.

An enumerated subbase is a sequence of sets indexed by the natural numbers
starting at zero. Repetitions are allowed, and the range of the sequence
generates the topology. Its covering relation consists of the pairs of
binary sequences `(f, g)` for which the union of the subbasic sets selected
by `f` equals the union of those selected by `g`. A bit selects its set
exactly when it is `true`, representing 1. Neither union is required to be
the whole space. The relation is taken in the square of Cantor space, with
the product topology of discrete bits.

A space is Γ-describable if some enumerated subbase has covering relation
in Γ. Using this existential clause of the source definition, properly
Π⁰_α-describable means that some enumerated subbase has covering relation
in Π⁰_α and no enumerated subbase has covering relation in Σ⁰_α. This does
not rely on the asserted equivalence between some and every subbase.

The Σ⁰_1 sets are the open sets. For each countable α > 1, the Σ⁰_α sets
are countable unions of Π⁰_β sets with 1 ≤ β < α, where β may vary with
the term of the union. The Π⁰_α sets are the complements of the Σ⁰_α sets.
-/

namespace OMA.S_mo_376962

open TopologicalSpace

abbrev CodePair := (ℕ → Bool) × (ℕ → Bool)

noncomputable def codePairTopology : TopologicalSpace CodePair := by
  letI : TopologicalSpace Bool := ⊥
  exact inferInstance

def coveringRelation {X : Type*} (B : ℕ → Set X) : Set CodePair :=
  {p : CodePair |
    (⋃ i, ⋃ (_ : p.1 i = true), B i) =
      (⋃ j, ⋃ (_ : p.2 j = true), B j)}

noncomputable def borelSigma : Ordinal.{0} → Set CodePair → Prop := by
  classical
  exact WellFounded.fix
    (C := fun _ : Ordinal.{0} => Set CodePair → Prop)
    (show WellFounded (fun a b : Ordinal.{0} => a < b) from wellFounded_lt)
    (fun α ih s =>
      if α = 1 then codePairTopology.IsOpen s
      else
        ∃ A : ℕ → Set CodePair,
          s = (⋃ n, A n) ∧
            ∀ n, ∃ (β : Ordinal.{0}) (h : β < α), 0 < β ∧ ih β h ((A n)ᶜ))

def borelPi (α : Ordinal.{0}) (s : Set CodePair) : Prop :=
  borelSigma α (sᶜ)

def Describable {X : Type*} (τ : TopologicalSpace X)
    (Γ : Set CodePair → Prop) : Prop :=
  ∃ B : ℕ → Set X,
    TopologicalSpace.generateFrom (Set.range B) = τ ∧ Γ (coveringRelation B)

theorem main :
    ∃ (X : Type*) (τ : TopologicalSpace X),
      @SecondCountableTopology X τ ∧ @T2Space X τ ∧
        ∃ α : Ordinal.{0}, 2 < α ∧ (Set.Iio α).Countable ∧
          Describable τ (borelPi α) ∧ ¬ Describable τ (borelSigma α) := by
  sorry

end OMA.S_mo_376962
