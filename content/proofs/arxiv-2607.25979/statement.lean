import Mathlib

/-!
# Carrier ideals, tail obstructions, and remainder traces for ladder-system spaces

Source: https://arxiv.org/abs/2607.25979, Problem 3.67.

A strictly increasing cofinal sequence of length ω makes every carrier point
an ordinal of cofinality ω. The coloring criterion for σ-closed-discreteness is
Lemma 3.3, as used in Definition 3.59.

The problem asks whether σ-additivity is a theorem of ZFC. The negative
consistency direction is a counterexample under Jensen's diamond principle,
which holds in the constructible universe. Diamond is an explicit hypothesis.
-/

open Set Order Ordinal Cardinal

namespace OMA.S_arxiv_2607_25979

noncomputable section

abbrev CountableOrdinal := Set.Iio (ω₁ : Ordinal.{0})

/-- The diamond principle on the first uncountable ordinal. -/
def Diamond : Prop :=
  ∃ guess : CountableOrdinal → Set CountableOrdinal, ∀ A : Set CountableOrdinal, IsStationary {a | guess a = A ∩ Iio a}

/-- The paper uses increasing cofinal ladders whose rungs are outside the carrier. -/
structure LadderSystem where
  carrier : Set CountableOrdinal
  ladder : carrier → ℕ → CountableOrdinal
  strict : ∀ a, StrictMono (ladder a)
  below : ∀ a n, ladder a n < a.val
  cofinal : ∀ a b, b < a.val → ∃ n, b < ladder a n
  isolated : ∀ a n, ladder a n ∉ carrier

/-- By Lemma 3.3 and Definition 3.59, the restricted space is σ-closed discrete
exactly when one coloring tends to infinity on every ladder of the subcarrier.
A coloring on the isolated part can be extended arbitrarily to all ordinals. -/
def Colorable (L : LadderSystem) (A : Set L.carrier) : Prop :=
  ∃ c : CountableOrdinal → ℕ, ∀ a ∈ A, ∀ k, ∃ m, ∀ n ≥ m, k ≤ c (L.ladder a n)

/-- The countable-union property of the carrier ideal in Problem 3.67. -/
def SigmaAdditive (L : LadderSystem) : Prop :=
  ∀ A : ℕ → Set L.carrier, (∀ n, Colorable L (A n)) → Colorable L (⋃ n, A n)

theorem main : Diamond → ∃ L : LadderSystem, ¬ SigmaAdditive L := by sorry

end

end OMA.S_arxiv_2607_25979
