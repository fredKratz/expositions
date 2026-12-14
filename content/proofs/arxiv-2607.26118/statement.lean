import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.RegularLocalRing.Defs

namespace OMA.S_arxiv_2607_26118

def ContainsRegularSequence {R : Type} [CommRing R] (I : Ideal R) (k : ℕ) : Prop :=
  ∃ xs : List R, xs.length = k ∧ (∀ x ∈ xs, x ∈ I) ∧
    RingTheory.Sequence.IsRegular R xs

noncomputable def quotientTor (R : Type) [CommRing R] (I J : Ideal R) (i : ℕ) :
    ModuleCat R :=
  ((CategoryTheory.Tor (ModuleCat R) i).obj (ModuleCat.of R (R ⧸ I))).obj
    (ModuleCat.of R (R ⧸ J))

/-- The local Buchsbaum–Eisenbud–Horrocks variant proposed by
Boix and Lima–Pereira, Question 5.1. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsRegularLocalRing R] (n k : ℕ),
      ringKrullDim R = n → k ≤ n →
      ∀ I J : Ideal R,
        ContainsRegularSequence I k → ContainsRegularSequence J n →
        (I ⊔ J).IsPrimary → (I ⊔ J).radical = IsLocalRing.maximalIdeal R →
        ∀ i : ℕ, i ≤ k →
          (↑(k.choose i) : ℕ∞) * Module.length R (R ⧸ (I ⊔ J)) ≤
            Module.length R (quotientTor R I J i) := by
  sorry

end OMA.S_arxiv_2607_26118
