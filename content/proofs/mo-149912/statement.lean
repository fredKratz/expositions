import Mathlib

/-!
# Monodromy along strata of a pushforward

Source: https://mathoverflow.net/questions/149912
Asker: Reladenine Vakalwe
Credit: @evnsnclr

For any two orbits of a connected linear algebraic group acting on a complex
variety with finitely many orbits, the restriction to the second orbit of each
higher direct image of the rank-one constant sheaf on the first orbit is a
constant sheaf of finite rank. The claim includes degree zero.

The source works with complex varieties and the complex analytic site.
A variety is represented by a reduced separated scheme of finite type over
the complex numbers. The analytic topology on its complex points is generated
by the ordinary complex open inverse images of regular functions on Zariski
opens. Each orbit carries the subspace topology, which is its analytic topology
as a locally closed subvariety. A linear algebraic group is represented by a
reduced affine group scheme of finite type over the complex numbers.
Connectedness of the group is Zariski connectedness.

The source makes affine orbit inclusions optional and asks about triviality
without further conditions on stabilizers. Both orbit inclusions have their
full range of possibilities here. The source takes all functors to be derived.
Inverse image of sheaves of complex vector spaces is exact, so taking
cohomology of the derived pushforward and then restricting computes the
stated cohomology sheaf. The rank-one sheaf starts in degree zero, so negative
cohomological degrees give the zero sheaf, of rank zero.

Control in degree zero: On the surface y² = x²z with z ≠ 0, the torus action
(a,b) · (x,y,z) = (ax,aby,b²z) has the two orbits x ≠ 0 and x = y = 0.
Along the second orbit the local branches are indexed by square roots of z.
In a numerical check with 128 steps and x = 0.01, the lift starting at +1
ended at +1, −1, and +1 after zero, one, and two turns around z = 0.
These match the expected branch permutations, with maximum residual
|y² − x²z| below 4 × 10⁻²⁰. The one-turn interchange gives a nontrivial
permutation on the two degree-zero stalk generators.

Not stated here: The final paragraph asks what constraints hold for arbitrary
equivariant input local systems, an open-ended question distinct from the
constant-input triviality claim.
-/

namespace OMA.S_mo_149912

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

noncomputable section

abbrev ComplexBase := Spec (CommRingCat.of ℂ)

local instance : CartesianMonoidalCategory (Over ComplexBase) :=
  Over.cartesianMonoidalCategory ComplexBase

abbrev ComplexPoint (X : Over ComplexBase) : Type :=
  Over.mk (𝟙 ComplexBase) ⟶ X

def ComplexVariety (X : Over ComplexBase) : Prop :=
  IsReduced X.left ∧ IsSeparated X.hom ∧ LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

def evalSection {U : Over ComplexBase} (p : ComplexPoint U) (s : Γ(U.left, ⊤)) : ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (p.left.appTop s)

instance analyticTopology (X : Over ComplexBase) : TopologicalSpace (ComplexPoint X) :=
  TopologicalSpace.generateFrom
    {B | ∃ (U : Over ComplexBase) (e : U ⟶ X) (_ : IsOpenImmersion e.left)
        (s : Γ(U.left, ⊤)) (W : Set ℂ), IsOpen W ∧
        B = {p | ∃ q : ComplexPoint U, q ≫ e = p ∧ evalSection q s ∈ W}}

abbrev orbitInclusion {X : Over ComplexBase} (O : Set (ComplexPoint X)) :
    TopCat.of O ⟶ TopCat.of (ComplexPoint X) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

abbrev Coeff := ModuleCat.{0} ℂ

def constantSheaf (T : TopCat.{0}) (V : Coeff) : T.Sheaf Coeff :=
  (CategoryTheory.constantSheaf (Opens.grothendieckTopology T) Coeff).obj V

def cohomologyRestriction {T U V : TopCat.{0}} (i : U ⟶ T) (j : V ⟶ T)
    (k : ℤ) : V.Sheaf Coeff :=
  match k with
  | Int.ofNat n =>
    let F := TopCat.Sheaf.pushforward Coeff i
    letI : F.Additive := by
      change (TopCat.Sheaf.pushforward Coeff i).Additive
      exact Functor.additive_of_preserves_binary_products _
    (TopCat.Sheaf.pullback Coeff j).obj
      ((F.rightDerived n).obj (constantSheaf U (ModuleCat.of ℂ ℂ)))
  | Int.negSucc _ => ⊤_ (V.Sheaf Coeff)

theorem main :
    ∀ (G X : Over ComplexBase) [GrpObj G] [ModObj G X]
    (hG : ComplexVariety G) (hAffine : IsAffine G.left) (hConnected : ConnectedSpace G.left)
    (hX : ComplexVariety X)
    (hFinite : Set.Finite (Set.range (MulAction.orbit (ComplexPoint G) :
          ComplexPoint X → Set (ComplexPoint X)))) (x y : ComplexPoint X) (k : ℤ),
    ∃ r : ℕ, Nonempty
      (cohomologyRestriction
        (orbitInclusion (MulAction.orbit (ComplexPoint G) x))
        (orbitInclusion (MulAction.orbit (ComplexPoint G) y)) k ≅
        constantSheaf (TopCat.of (MulAction.orbit (ComplexPoint G) y))
          (ModuleCat.of ℂ (Fin r → ℂ))) := by
  sorry

end

end OMA.S_mo_149912
