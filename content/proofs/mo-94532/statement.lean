import Mathlib

/-!
# Flat covers in abelian categories with enough flat objects

Aimin Xu, https://mathoverflow.net/questions/94532

The final sentence asks whether every object in an abelian category with enough flat
objects admits a flat cover. The category is arbitrary, as in the final sentence.

The question cites Stenström for flatness. Xu's lifting diagram in
https://mathoverflow.net/questions/94532#comment242776_94532
is equivalent, by pullback, to requiring that every epimorphism onto a flat object
lift all maps from finitely presented objects. Finitely presented means that the
represented Hom functor preserves existing small filtered colimits, using the
larger of the object and morphism universes for the diagram size.

The sentence about enough flat objects cites Rump. Section 6 of that paper defines
enough flat objects by the existence of a deflation from a flat object onto each
object. In an abelian category this means an epimorphism. The preceding section
uses the flat cover convention from the question's module example. All maps from
flat objects factor through the cover, and every endomorphism of its source over
the target is invertible.
https://www.sciencedirect.com/science/article/pii/S0001870810001350

Not stated here: The general question of when an abelian category has enough flat
objects asks for a classification without specifying a proposed criterion.

Numerical controls compared factorization and right minimality for all surjections
from `𝔽₂^n` onto `𝔽₂` for `n = 1, 2, 3`. The respective counts of surjections were
1, 3, and 7. All had sections and hence satisfied factorization. Enumerating source
endomorphisms over the target gave respective cover counts of 1, 0, and 0.
Exhaustion in `ℤ/4` also verified that the identity of `ℤ/2` does not lift along
reduction `ℤ/4 → ℤ/2`, as expected for a nonflat target.
-/

namespace OMA.S_mo_94532

open CategoryTheory

universe u v

variable {A : Type u} [Category.{v} A]

def IsFlatObject (F : A) : Prop :=
  ∀ ⦃E : A⦄ (p : E ⟶ F), Epi p →
    ∀ ⦃K : A⦄, IsFinitelyPresentable.{max u v} K →
      ∀ f : K ⟶ F, ∃ g : K ⟶ E, g ≫ p = f

def HasEnoughFlatObjects (A : Type u) [Category.{v} A] : Prop :=
  ∀ X : A, ∃ (F : A) (p : F ⟶ X), IsFlatObject F ∧ Epi p

def IsFlatCover {F X : A} (p : F ⟶ X) : Prop :=
  IsFlatObject F ∧
    (∀ ⦃G : A⦄, IsFlatObject G → ∀ f : G ⟶ X, ∃ g : G ⟶ F, g ≫ p = f) ∧
    (∀ e : F ⟶ F, e ≫ p = p → IsIso e)

theorem main :
    ∀ (A : Type u) [Category.{v} A] [Abelian A], HasEnoughFlatObjects A →
      ∀ X : A, ∃ (F : A) (p : F ⟶ X), IsFlatCover p := by
  sorry

end OMA.S_mo_94532
