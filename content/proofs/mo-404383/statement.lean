import Mathlib

/-!
# How to construct a morphism f_* hom(X,f^!Y) → hom(f_!X,Y)
Source: https://mathoverflow.net/questions/404383

A counterexample even with a natural transformation f_! → f_*.
We use the posetal closed symmetric monoidal category `Fin 3`: morphisms
are inequalities, tensor is infimum, unit is top, and internal hom is
Heyting implication. Galois connections are exactly adjunctions in these
categories. All objectwise inequalities are automatically natural.
-/
namespace OMA.S_mo_404383

/-- The proposed extra condition does not suffice: both adjunctions and
strong monoidality hold, and f_! → f_* exists, but none of the three
requested families of morphisms exists. -/
theorem main :
    ∃ (fstar fshr fbang ffor : Fin 3 → Fin 3),
      GaloisConnection fstar fshr ∧
      GaloisConnection fbang ffor ∧
      (∀ A B, fstar (A ⊓ B) = fstar A ⊓ fstar B) ∧
      fstar ⊤ = ⊤ ∧
      (∀ X, fbang X ≤ fshr X) ∧
      ¬ (∀ X Y, fshr (X ⇨ ffor Y) ≤ (fbang X ⇨ Y)) ∧
      ¬ (∀ Y Z, (fstar Y ⇨ ffor Z) ≤ ffor (Y ⇨ Z)) ∧
      ¬ (∀ X Y, Y ⊓ fbang X ≤ fbang (fstar Y ⊓ X)) := by
  sorry

end OMA.S_mo_404383
