import Mathlib

/-!
# Simple partial comodules of Hopf algebras

Conjecture B of Batista, Hautekiet, Saracco and Vercruysse, arXiv:2310.12728.
The two partial coassociativity equations are Definition 1.5. The
realization is their Construction 2.6, using its cotensor product as
a subspace of the tensor product with the Hopf algebra.
-/

open scoped TensorProduct
open Coalgebra TensorProduct
namespace OMA.S_arxiv_2310_12728

noncomputable section
variable {k H V : Type} [Field k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup V] [Module k V]

def slice {M A : Type} [AddCommGroup M] [Module k M] [AddCommGroup A] [Module k A]
    (f : A →ₗ[k] k) : M ⊗[k] A →ₗ[k] M :=
  (TensorProduct.rid k M).toLinearMap ∘ₗ f.lTensor M

def partialLeft₂ : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b =>
    TensorProduct.map LinearMap.id ((LinearMap.mul k H).flip (HopfAlgebra.antipode k b))
      (comul (R := k) a))
    (by intros; simp) (by intros; simp)
    (by intros; simp [TensorProduct.map_add_right])
    (by intros; simp [TensorProduct.map_smul_right]))

def partialLeft₃ : H ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b =>
    TensorProduct.map ((LinearMap.mul k H a).comp (HopfAlgebra.antipode k))
      LinearMap.id (comul (R := k) b))
    (by intros; simp [LinearMap.add_comp, TensorProduct.map_add_left])
    (by intros; simp [LinearMap.smul_comp, TensorProduct.map_smul_left])
    (by intros; simp) (by intros; simp))

def mulAntipode : H ⊗[k] H →ₗ[k] H :=
  TensorProduct.lift (LinearMap.mul k H) ∘ₗ (HopfAlgebra.antipode k (A := H)).lTensor H

def twice (ρ : V →ₗ[k] V ⊗[k] H) : V →ₗ[k] (V ⊗[k] H) ⊗[k] H :=
  ρ.rTensor H ∘ₗ ρ

def thrice (ρ : V →ₗ[k] V ⊗[k] H) : V →ₗ[k] ((V ⊗[k] H) ⊗[k] H) ⊗[k] H :=
  (ρ.rTensor H).rTensor H ∘ₗ twice ρ

def IsPartialCoaction (ρ : V →ₗ[k] V ⊗[k] H) : Prop :=
  slice (counit (R := k)) ∘ₗ ρ = LinearMap.id ∧
  (TensorProduct.assoc k V H H).symm.toLinearMap ∘ₗ
      (partialLeft₂ (H := H)).lTensor V ∘ₗ
      (TensorProduct.assoc k V H H).toLinearMap ∘ₗ twice ρ =
    (mulAntipode (H := H)).lTensor (V ⊗[k] H) ∘ₗ
      (TensorProduct.assoc k (V ⊗[k] H) H H).toLinearMap ∘ₗ thrice ρ ∧
  (partialLeft₃ (H := H)).lTensor V ∘ₗ
      (TensorProduct.assoc k V H H).toLinearMap ∘ₗ twice ρ =
    (TensorProduct.assoc k V H H).toLinearMap ∘ₗ
      ((mulAntipode (H := H)).lTensor V).rTensor H ∘ₗ
        (TensorProduct.assoc k V H H).toLinearMap.rTensor H ∘ₗ thrice ρ

def IsSimpleCoaction {A : Type} [AddCommGroup A] [Module k A]
    (ρ : V →ₗ[k] V ⊗[k] A) : Prop :=
  Nontrivial V ∧ ∀ U : Submodule k V,
    (∀ v ∈ U, ρ v ∈ LinearMap.range (U.subtype.rTensor A)) → U = ⊥ ∨ U = ⊤

def IsRightCoideal (A : Subalgebra k H) : Prop :=
  ∀ a ∈ A, comul (R := k) a ∈ LinearMap.range (A.toSubmodule.subtype.rTensor H)

def RightMultiply (e : H) : H →ₗ[k] H := (LinearMap.mul k H).flip e

def ComesFromCotensor (ρ : V →ₗ[k] V ⊗[k] H) : Prop :=
  ∃ (e : H) (A : Subalgebra k H),
    e ≠ 0 ∧ e * e = e ∧ e ∈ A ∧ (∀ a ∈ A, e * a = a * e) ∧
    IsRightCoideal A ∧ (∀ B : Subalgebra k H, IsRightCoideal B → e ∈ B → A ≤ B) ∧
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module k Q) (_ : Coalgebra k Q)
      (q : H →ₗc[k] Q),
      Function.Surjective q ∧
      q.toLinearMap.ker =
        Submodule.span k {x | ∃ h a : H, a ∈ A ∧ counit (R := k) a = 0 ∧ x = h * a} ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W) (σ : W →ₗ[k] W ⊗[k] Q),
        slice (counit (R := k)) ∘ₗ σ = LinearMap.id ∧
        (TensorProduct.assoc k W Q Q).toLinearMap ∘ₗ σ.rTensor Q ∘ₗ σ =
          (comul (R := k) (A := Q)).lTensor W ∘ₗ σ ∧
        IsSimpleCoaction σ ∧
        ∃ F : V →ₗ[k] W ⊗[k] H, Function.Injective F ∧
          ((LinearMap.range F : Set (W ⊗[k] H)) =
            {z | (RightMultiply (k := k) e).lTensor W z = z ∧
              TensorProduct.assoc k W Q H (σ.rTensor H z) =
                (TensorProduct.map q.toLinearMap LinearMap.id ∘ₗ comul (R := k)).lTensor W z}) ∧
          (∀ v, F.rTensor H (ρ v) =
            (TensorProduct.assoc k W H H).symm
              ((TensorProduct.map (RightMultiply (k := k) e) LinearMap.id ∘ₗ
                comul (R := k)).lTensor W (F v)))

theorem main :
    ∀ (k : Type) (_ : Field k) (H : Type) (_ : Ring H) (_ : HopfAlgebra k H)
      (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : Module.Finite k V)
      (ρ : V →ₗ[k] V ⊗[k] H),
      IsPartialCoaction ρ → IsSimpleCoaction ρ → ComesFromCotensor ρ := by sorry

end
end OMA.S_arxiv_2310_12728
