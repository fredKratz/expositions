import Mathlib

/-!
# Finite groups inside an infinite group with the same homology

Source: https://mathoverflow.net/questions/238770

The main question allows any pair of nonisomorphic finite groups. The
source also mentions the case where one group is perfect as a preference.
-/

namespace OMA.S_mo_238770

open CategoryTheory

/-- The induced map on integral homology is an isomorphism in every degree. -/
def IsIntegralHomologyEquiv {G K : Type} [Group G] [Group K] (f : G →* K) : Prop :=
  ∀ n : ℕ, IsIso (groupHomology.map (A := Rep.trivial ℤ G ℤ)
    (B := Rep.trivial ℤ K ℤ) f (𝟙 _) n)

theorem main :
    ∃ (K G H : Type) (_ : Group K) (_ : Group G) (_ : Group H),
      Infinite K ∧ Finite G ∧ Finite H ∧ ¬ Nonempty (G ≃* H) ∧
      ∃ (f : G →* K) (g : H →* K),
        Function.Injective f ∧ Function.Injective g ∧
          IsIntegralHomologyEquiv f ∧ IsIntegralHomologyEquiv g := by
  sorry

end OMA.S_mo_238770
