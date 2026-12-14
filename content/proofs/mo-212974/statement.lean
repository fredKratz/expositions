import Mathlib

/-!
# Standard model structures on $Top$

Source: https://mathoverflow.net/questions/212974 (Ilan Barnea, 2015-08-04; CC BY-SA).
Credit: @Toolbloxindex

Is there a standard model structure on $Top$ with more cofibrations then the Mixed model structure?

Conventions: $Top$ is Mathlib's `TopCat` of all topological spaces in an arbitrary universe,
with continuous maps as morphisms. Standard means that the weak equivalence property of a
Mathlib `ModelCategory` equals the weak homotopy equivalence property. The latter tests
bijectivity on path components via `Joined` and on based homotopy classes in each positive
natural-number dimension at every source point, using `GenLoop` on cubes and homotopy
relative to the boundary. A Hurewicz fibration lifts against each inclusion at zero into
the product with the real closed unit interval. The Mixed cofibrations are the maps with the
left lifting property against the Hurewicz fibrations that are weak homotopy equivalences.
More cofibrations means strict inclusion of Mathlib `MorphismProperty` classes.

Not stated here: The comparison with the Quillen model structure, the descriptions of
cofibrant spaces, the Warsaw circle obstruction, and the proposed approaches in the comments.
-/

namespace OMA.S_mo_212974

open CategoryTheory HomotopicalAlgebra

universe u

/-- Weak homotopy equivalences induce bijections on path components and on all
positive-dimensional based homotopy classes. -/
def weakHomotopyEquivalences : MorphismProperty TopCat.{u} :=
  fun X Y f =>
    (∀ x x' : X, (Joined (f.hom x) (f.hom x') ↔ Joined x x')) ∧
    (∀ y : Y, ∃ x : X, Joined (f.hom x) y) ∧
    ∀ (n : ℕ) (x : X), (0 < n →
      (∀ a b : GenLoop (Fin n) X x,
        ((f.hom.comp a.val).HomotopicRel (f.hom.comp b.val) (Cube.boundary (Fin n)) ↔
          GenLoop.Homotopic a b)) ∧
      (∀ b : GenLoop (Fin n) Y (f.hom x), ∃ a : GenLoop (Fin n) X x,
        (f.hom.comp a.val).HomotopicRel b.val (Cube.boundary (Fin n))))

/-- The inclusion of a space into its cylinder at the zero endpoint. -/
def cylinderInclusion (Z : TopCat.{u}) : Z ⟶ TopCat.of (Z × ↑unitInterval) :=
  TopCat.ofHom ((ContinuousMap.id Z).prodMk (ContinuousMap.const Z (0 : unitInterval)))

/-- Hurewicz fibrations have the homotopy lifting property for all topological spaces. -/
def hurewiczFibrations : MorphismProperty TopCat.{u} :=
  fun _ _ p => ∀ Z : TopCat.{u}, HasLiftingProperty (cylinderInclusion Z) p

/-- The Mixed cofibrations lift on the left against Hurewicz fibrations that are weak homotopy
equivalences. -/
def mixedCofibrations : MorphismProperty TopCat.{u} :=
  (hurewiczFibrations ⊓ weakHomotopyEquivalences).llp

theorem main :
    ∃ M : ModelCategory TopCat.{u},
      M.categoryWithWeakEquivalences.weakEquivalences = weakHomotopyEquivalences ∧
      mixedCofibrations < M.categoryWithCofibrations.cofibrations := by sorry

end OMA.S_mo_212974
