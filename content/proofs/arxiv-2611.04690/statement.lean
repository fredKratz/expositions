import Mathlib

namespace OMA.S_arxiv_2611_04690

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

local instance (R : Type u) [CommRing R] : HasDerivedCategory (ModuleCat.{u} R) :=
  HasDerivedCategory.standard _

abbrev Derived (R : Type u) [CommRing R] := DerivedCategory (ModuleCat.{u} R)

abbrev cohomology {R : Type u} [CommRing R] (X : Derived R) (i : ℤ) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj X

def IsBelowFinite {R : Type u} [CommRing R] (X : Derived R) : Prop :=
  (∃ b : ℤ, X.IsGE b) ∧ ∀ i : ℤ, Module.Finite R (cohomology X i)

def IsSupported {R : Type u} [CommRing R] (W : Set (PrimeSpectrum R)) (X : Derived R) : Prop :=
  ∀ i : ℤ, Module.support R (cohomology X i) ⊆ W

def IsBoundedSupported {R : Type u} [CommRing R] (W : Set (PrimeSpectrum R))
    (X : Derived R) : Prop :=
  IsBelowFinite X ∧ IsSupported W X ∧ ∃ b : ℤ, X.IsLE b

/-- The admissibility criterion for coproducts in the bounded-below finite-cohomology category. -/
def IsAdmissible {R : Type u} [CommRing R] {I : Type u} (X : I → Derived R) : Prop :=
  (∃ b : ℤ, ∀ j, (X j).IsGE b) ∧
    ∀ i : ℤ, {j : I | ¬ IsZero (cohomology (X j) i)}.Finite

def RelativelyLocalizing {R : Type u} [CommRing R]
    (S : ObjectProperty (Derived R)) : Prop :=
  (∀ X, S X → IsBelowFinite X) ∧
  S.IsClosedUnderIsomorphisms ∧ S.IsTriangulated ∧ S.IsStableUnderRetracts ∧
  ∀ (I : Type u) (X : I → Derived R), (∀ j, S (X j)) → IsAdmissible X →
    ∀ (Y : Derived R) (inclusion : ∀ j, X j ⟶ Y),
      Nonempty (IsColimit (Cofan.mk Y inclusion)) → S Y

/-- Membership in the smallest relatively localizing thick subcategory containing the generators. -/
def InGeneratedSubcategory {R : Type u} [CommRing R] (W : Set (PrimeSpectrum R))
    (X : Derived R) : Prop :=
  ∀ S : ObjectProperty (Derived R), RelativelyLocalizing S →
    (∀ Y, IsBoundedSupported W Y → S Y) → S X

/-- The relative telescope conjecture, in the equivalent support form of Theorem 6.4. -/
theorem main :
    ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (W : Set (PrimeSpectrum R)),
      (∀ p q : PrimeSpectrum R, p ∈ W → p.asIdeal ≤ q.asIdeal → q ∈ W) →
      ∀ X : Derived R, (IsBelowFinite X ∧ IsSupported W X) ↔ InGeneratedSubcategory W X := by
  sorry

end

end OMA.S_arxiv_2611_04690
