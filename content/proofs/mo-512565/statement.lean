import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Superfactorial growth of least finite universal groups in a group variety

Source: https://mathoverflow.net/questions/512565 (Noah Schweber)
Credit: @OriRune

A variety of groups is specified by its identities. Each is represented by
a word in countably many variables, whose evaluation is required to be one
for every assignment. Every individual word uses only finitely many variables.
-/

namespace OMA.S_mo_512565

open Filter

def Satisfies (laws : Set (FreeGroup ℕ)) (G : Type) [Group G] : Prop :=
  ∀ w ∈ laws, ∀ values : ℕ → G, FreeGroup.lift values w = 1

def UniversalUpTo (laws : Set (FreeGroup ℕ)) (n : ℕ) (G : Type) [Group G] : Prop :=
  Satisfies laws G ∧
    ∀ (H : Type) [Group H] [Finite H], Satisfies laws H → Nat.card H ≤ n →
      ∃ f : H →* G, Function.Injective f

def admissibleSizes (laws : Set (FreeGroup ℕ)) (n : ℕ) : Set ℕ :=
  {k | ∃ (G : Type) (group : Group G),
    Finite G ∧ Nat.card G = k ∧ @UniversalUpTo laws n G group}

theorem main :
    ∃ (laws : Set (FreeGroup ℕ)) (f : ℕ → ℕ),
      (∀ n, IsLeast (admissibleSizes laws n) (f n)) ∧
      Tendsto (fun n => (n.factorial : ℝ) / (f n : ℝ)) atTop (nhds 0) := by
  sorry

end OMA.S_mo_512565
