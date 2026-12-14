import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Opposite
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Double Dual of the Simple Module in Local Artin Algebras

Source: https://mathoverflow.net/questions/289309

Let $A$ be a local Artin algebra that is not self-injective, with unique simple left module $S$.
Denote by $(-)^* = \operatorname{Hom}_A(-, A)$ the $A$-dual functor (mapping left $A$-modules to
right $A$-modules and right $A$-modules to left $A$-modules).

This problem asks two questions:
1. Can $S^{**}$ be indecomposable as a left $A$-module?
2. Can $S^{**}$ be generally described (for example, as a direct sum of ideals)?

We formalize and resolve both questions:
1. **Affirmative answer to Question 1**: There exists a finite-dimensional local $\mathbb{Q}$-algebra
   $A$ (hence a left and right Artin algebra) which is neither left nor right self-injective, such
   that for its simple left module $S = A / J$, the double dual $S^{**}$ is nontrivial and
   indecomposable as a left $A$-module (explicitly, $A = \mathbb{Q}\langle x, z \rangle / (x^2, z^2 - zx, zxz)$
   of dimension 6, where $S^{**} \cong A z$ is a 4-dimensional principal left ideal).
2. **General structural description (Question 2)**: For any local ring $A$ with maximal ideal
   $J = \operatorname{nonunits}(A)$ and simple left module $S = A / J$:
   - Universally, $S^* \cong r_A(J)$ as right $A$-modules and $S^{**} \cong \operatorname{Hom}_{A^{\mathrm{op}}}(r_A(J), A)$
     as left $A$-modules.
   - Whenever the left socle $r_A(J)$ decomposes as a finite direct sum of cyclic right ideals
     $\bigoplus_{i=1}^n y_i A$, the double dual $S^{**}$ is isomorphic as a left $A$-module to the
     direct sum of the double-annihilator left ideals $\bigoplus_{i=1}^n l_A(r_A(y_i))$.
   - Whenever $r_A(J)$ is semisimple of length $t$ as a right $A$-module (which holds automatically
     for every commutative local Artin algebra), $S^{**} \cong l_A(J)^{\oplus t}$ as a left $A$-module
     (a direct sum of $t$ copies of the left ideal $l_A(J)$); moreover, whenever $t \ge 2$ and
     $l_A(J)$ is nontrivial, $S^{**}$ is necessarily decomposable.
-/

namespace OMA.S_mo_289309

/-- The unique maximal left ideal of a (possibly non-commutative) local ring, consisting of all
non-units. -/
def nonunitsIdeal (A : Type*) [Ring A] [IsLocalRing A] : Ideal A where
  __ := IsLocalRing.nonunitsAddSubmonoid A
  smul_mem' r a ha hba := by
    change IsUnit (r * a) at hba
    rcases hba with ⟨u, hu⟩
    let c : A := (u⁻¹ : Aˣ) * r
    have hca : c * a = 1 := by
      calc c * a = (u⁻¹ : Aˣ) * (r * a) := mul_assoc _ _ _
        _ = (u⁻¹ : Aˣ) * (u : A) := by rw [hu]
        _ = 1 := Units.inv_mul u
    have he : a * c + (1 - a * c) = 1 := by simp [add_sub_cancel]
    have hidem : (a * c) * (a * c) = a * c := by
      calc (a * c) * (a * c) = a * (c * a) * c := by simp [mul_assoc]
        _ = a * 1 * c := by rw [hca]
        _ = a * c := by simp
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one he with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hac : a * c = 1 := by
        have h2 : (v : A) * (v : A) = (v : A) := by rwa [hv]
        have h3 : (v : A) = 1 := by
          have := congrArg (fun x => ((v⁻¹ : Aˣ) : A) * x) h2
          rw [← mul_assoc, Units.inv_mul, one_mul] at this
          exact this
        exact hv.symm.trans h3
      exact ha ⟨⟨a, c, hac, hca⟩, rfl⟩
    · have hidem' : (1 - a * c) * (1 - a * c) = 1 - a * c := by
        rw [sub_mul, one_mul, mul_sub, mul_one, hidem, sub_self, sub_zero]
      have h2 : (v : A) * (v : A) = (v : A) := by rwa [hv]
      have h3 : (v : A) = 1 := by
        have := congrArg (fun x => ((v⁻¹ : Aˣ) : A) * x) h2
        rw [← mul_assoc, Units.inv_mul, one_mul] at this
        exact this
      have h4 : 1 - a * c = 1 := hv.symm.trans h3
      have h5 : a * c = 0 := sub_eq_self.mp h4
      have ha0 : a = 0 := by
        calc a = a * 1 := (mul_one a).symm
          _ = a * (c * a) := by rw [hca]
          _ = (a * c) * a := (mul_assoc a c a).symm
          _ = 0 * a := by rw [h5]
          _ = 0 := zero_mul a
      have h01 : (0 : A) = 1 := by simpa [ha0] using hca
      exact absurd h01 zero_ne_one

/-- The unique maximal right ideal of a (possibly non-commutative) local ring, consisting of all
non-units, viewed as a left `Aᵐᵒᵖ`-submodule of `A`. -/
def nonunitsRightIdeal (A : Type*) [Ring A] [IsLocalRing A] : Submodule Aᵐᵒᵖ A where
  __ := IsLocalRing.nonunitsAddSubmonoid A
  smul_mem' r a ha hab := by
    change IsUnit (a * r.unop) at hab
    rcases hab with ⟨u, hu⟩
    let c : A := r.unop * (u⁻¹ : Aˣ)
    have hac : a * c = 1 := by
      calc a * c = (a * r.unop) * (u⁻¹ : Aˣ) := (mul_assoc _ _ _).symm
        _ = (u : A) * (u⁻¹ : Aˣ) := by rw [hu]
        _ = 1 := Units.mul_inv u
    have he : c * a + (1 - c * a) = 1 := by simp [add_sub_cancel]
    have hidem : (c * a) * (c * a) = c * a := by
      calc (c * a) * (c * a) = c * (a * c) * a := by simp [mul_assoc]
        _ = c * 1 * a := by rw [hac]
        _ = c * a := by simp
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one he with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hca : c * a = 1 := by
        have h2 : (v : A) * (v : A) = (v : A) := by rwa [hv]
        have h3 : (v : A) = 1 := by
          have := congrArg (fun x => ((v⁻¹ : Aˣ) : A) * x) h2
          rw [← mul_assoc, Units.inv_mul, one_mul] at this
          exact this
        exact hv.symm.trans h3
      exact ha ⟨⟨a, c, hac, hca⟩, rfl⟩
    · have hidem' : (1 - c * a) * (1 - c * a) = 1 - c * a := by
        rw [sub_mul, one_mul, mul_sub, mul_one, hidem, sub_self, sub_zero]
      have h2 : (v : A) * (v : A) = (v : A) := by rwa [hv]
      have h3 : (v : A) = 1 := by
        have := congrArg (fun x => ((v⁻¹ : Aˣ) : A) * x) h2
        rw [← mul_assoc, Units.inv_mul, one_mul] at this
        exact this
      have h4 : 1 - c * a = 1 := hv.symm.trans h3
      have h5 : c * a = 0 := sub_eq_self.mp h4
      have ha0 : a = 0 := by
        calc a = 1 * a := (one_mul a).symm
          _ = (a * c) * a := by rw [hac]
          _ = a * (c * a) := mul_assoc a c a
          _ = a * 0 := by rw [h5]
          _ = 0 := mul_zero a
      have h01 : (0 : A) = 1 := by simpa [ha0] using hac
      exact absurd h01 zero_ne_one

/-- The unique simple left `A`-module `S = A / J` of a local ring `A`. -/
abbrev SimpleLeftModule (A : Type*) [Ring A] [IsLocalRing A] : Type _ :=
  A ⧸ nonunitsIdeal A

/-- The `A`-dual `M* = Hom_A(M, A)` of a left `A`-module `M`, equipped with its canonical
right `A`-module (`Aᵐᵒᵖ`-module) structure. -/
abbrev LeftDual (A : Type*) [Ring A] (M : Type*) [AddCommGroup M] [Module A M] : Type _ :=
  M →ₗ[A] A

/-- The double `A`-dual `M** = Hom_{Aᵒᵖ}(Hom_A(M, A), A)` of a left `A`-module `M`, equipped with
its canonical left `A`-module structure. -/
abbrev DoubleDual (A : Type*) [Ring A] (M : Type*) [AddCommGroup M] [Module A M] : Type _ :=
  (M →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A

/-- A left `A`-module is indecomposable if it is nontrivial and admits no nontrivial direct-sum
decomposition into complementary submodules. -/
def IsIndecomposableModule (A : Type*) [Ring A] (M : Type*) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ M₁ M₂ : Submodule A M, IsCompl M₁ M₂ → M₁ = ⊥ ∨ M₂ = ⊥

/-- The right annihilator `r_A(I) = {x ∈ A | ∀ a ∈ I, a * x = 0}`, as a right `A`-module
(`Submodule Aᵐᵒᵖ A`). -/
def rightAnnihilator (A : Type*) [Ring A] (I : Set A) : Submodule Aᵐᵒᵖ A where
  carrier := {x : A | ∀ a ∈ I, a * x = 0}
  zero_mem' a _ := mul_zero a
  add_mem' hx hy a ha := by rw [mul_add, hx a ha, hy a ha, add_zero]
  smul_mem' r x hx a ha := by
    change a * (x * r.unop) = 0
    rw [← mul_assoc, hx a ha, zero_mul]

/-- The left annihilator `l_A(I) = {x ∈ A | ∀ a ∈ I, x * a = 0}`, as a left ideal of `A`. -/
def leftAnnihilator (A : Type*) [Ring A] (I : Set A) : Ideal A where
  carrier := {x : A | ∀ a ∈ I, x * a = 0}
  zero_mem' a _ := zero_mul a
  add_mem' hx hy a ha := by rw [add_mul, hx a ha, hy a ha, add_zero]
  smul_mem' r x hx a ha := by
    change (r * x) * a = 0
    rw [mul_assoc, hx a ha, mul_zero]

/-- The principal right ideal `y A`, viewed as a right `A`-submodule of `A`. -/
def cyclicRightIdeal (A : Type*) [Ring A] (y : A) : Submodule Aᵐᵒᵖ A :=
  Submodule.span Aᵐᵒᵖ ({y} : Set A)

/-- The double-annihilator left ideal `l_A(r_A(y)) = {a ∈ A | ∀ b ∈ A, y * b = 0 → a * b = 0}`. -/
def doubleAnnihilatorIdeal (A : Type*) [Ring A] (y : A) : Ideal A where
  carrier := {a : A | ∀ b : A, y * b = 0 → a * b = 0}
  zero_mem' b _ := zero_mul b
  add_mem' hx hy b hb := by rw [add_mul, hx b hb, hy b hb, add_zero]
  smul_mem' r a ha b hb := by
    change (r * a) * b = 0
    rw [mul_assoc, ha b hb, mul_zero]

/-- Bundled local `ℚ`-algebra, used to state the existence of a non-self-injective local Artin
algebra cleanly. -/
structure LocalQAlgebra where
  carrier : Type
  ring : Ring carrier
  algebra : Algebra ℚ carrier
  localRing : IsLocalRing carrier

instance (A : LocalQAlgebra) : Ring A.carrier := A.ring
instance (A : LocalQAlgebra) : Algebra ℚ A.carrier := A.algebra
instance (A : LocalQAlgebra) : IsLocalRing A.carrier := A.localRing

/-- Main theorem resolving both questions of MathOverflow #289309:
1. There exists a non-self-injective local Artin `ℚ`-algebra `A` whose simple left module `S` has
   an indecomposable double dual `S**`.
2. For every local ring `A`, `S* ≃ₗ[Aᵐᵒᵖ] r_A(J)` and `S** ≃ₗ[A] Hom_{Aᵐᵒᵖ}(r_A(J), A)`.
3. Whenever `r_A(J)` decomposes into a finite direct sum of cyclic right ideals `y_i A`, `S**` is
   isomorphic as a left `A`-module to the direct sum of the double-annihilator left ideals
   `l_A(r_A(y_i))`.
4. Whenever `r_A(J)` is semisimple of length `t` as a right `A`-module (as in every commutative
   local Artin algebra), `S**` is isomorphic to `t` copies of the left ideal `l_A(J)`, and is
   decomposable whenever `t ≥ 2` and `l_A(J)` is nontrivial. -/
theorem main :
    (∃ A : LocalQAlgebra,
      Module.Finite ℚ A.carrier ∧
      IsArtinianRing A.carrier ∧
      IsArtinianRing A.carrierᵐᵒᵖ ∧
      ¬ Module.Injective A.carrier A.carrier ∧
      ¬ Module.Injective A.carrierᵐᵒᵖ A.carrierᵐᵒᵖ ∧
      IsSimpleModule A.carrier (SimpleLeftModule A.carrier) ∧
      IsIndecomposableModule A.carrier (DoubleDual A.carrier (SimpleLeftModule A.carrier))) ∧
    (∀ (A : Type) [Ring A] [IsLocalRing A],
      Nonempty (LeftDual A (SimpleLeftModule A) ≃ₗ[Aᵐᵒᵖ]
        rightAnnihilator A (nonunitsIdeal A : Set A)) ∧
      Nonempty (DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
        (rightAnnihilator A (nonunitsIdeal A : Set A) →ₗ[Aᵐᵒᵖ] A))) ∧
    (∀ (A : Type) [Ring A] [IsLocalRing A] (n : ℕ) (y : Fin n → A),
      Nonempty (rightAnnihilator A (nonunitsIdeal A : Set A) ≃ₗ[Aᵐᵒᵖ]
        ((i : Fin n) → cyclicRightIdeal A (y i))) →
      Nonempty (DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
        ((i : Fin n) → doubleAnnihilatorIdeal A (y i)))) ∧
    (∀ (A : Type) [Ring A] [IsLocalRing A] (t : ℕ),
      Nonempty (rightAnnihilator A (nonunitsIdeal A : Set A) ≃ₗ[Aᵐᵒᵖ]
        (Fin t → (A ⧸ nonunitsRightIdeal A))) →
      Nonempty (DoubleDual A (SimpleLeftModule A) ≃ₗ[A]
        (Fin t → leftAnnihilator A (nonunitsIdeal A : Set A))) ∧
      (2 ≤ t → Nontrivial (leftAnnihilator A (nonunitsIdeal A : Set A)) →
        ¬ IsIndecomposableModule A (DoubleDual A (SimpleLeftModule A)))) := by
  sorry

end OMA.S_mo_289309
