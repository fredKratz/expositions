import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# MathOverflow 333381: Ω-periodic modules in selfinjective algebras

Source: https://mathoverflow.net/questions/333381
Credit: @scipher888

Question: Given a representation-infinite connected finite-dimensional self-injective
`K`-algebra `A` with an indecomposable `Ω`-periodic module `M`, must `A` have infinitely
many (pairwise non-isomorphic) indecomposable `Ω`-periodic modules?
-/

namespace OMA.S_mo_333381

/-- A ring `A` is connected if it has no nontrivial central idempotents. -/
def IsConnectedRing (A : Type) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, e * e = e → (∀ a : A, e * a = a * e) → e = 0 ∨ e = 1

/-- A module `M` is indecomposable if it is nontrivial and has no nontrivial direct sum
decomposition. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, IsCompl P Q → P = ⊥ ∨ Q = ⊥

/-- `A` is representation-infinite: there exist infinitely many pairwise non-isomorphic
finitely generated indecomposable left `A`-modules. -/
def IsRepInfinite (A : Type) [Ring A] : Prop :=
  ∃ (Ms : ℕ → Type) (_ : ∀ i, AddCommGroup (Ms i))
    (_ : ∀ i, Module A (Ms i)) (_ : ∀ i, Module.Finite A (Ms i)),
    (∀ i, IsIndecomposable A (Ms i)) ∧
    ∀ i j, i ≠ j → IsEmpty (Ms i ≃ₗ[A] Ms j)

/-- A finitely generated non-projective `A`-module `M` is `Ω`-periodic if `Ω^d(M) ≅ M`
for some `d ≥ 1` (witnessed by a periodic projective resolution of length `d`). -/
def IsOmegaPeriodic (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ¬ Module.Projective A M ∧
  ∃ (d : ℕ) (_ : 0 < d)
    (K : Fin (d + 1) → Type) (_ : ∀ i, AddCommGroup (K i))
    (_ : ∀ i, Module A (K i)) (_ : ∀ i, Module.Finite A (K i))
    (P : Fin d → Type) (_ : ∀ i, AddCommGroup (P i))
    (_ : ∀ i, Module A (P i)) (_ : ∀ i, Module.Finite A (P i))
    (_ : ∀ i, Module.Projective A (P i))
    (ι : ∀ i : Fin d, K i.succ →ₗ[A] P i)
    (π : ∀ i : Fin d, P i →ₗ[A] K i.castSucc),
    Nonempty (K 0 ≃ₗ[A] M) ∧
    Nonempty (K (Fin.last d) ≃ₗ[A] M) ∧
    ∀ i : Fin d, Function.Injective (ι i) ∧ Function.Surjective (π i) ∧
      LinearMap.ker (π i) = LinearMap.range (ι i)

theorem main :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
      [Module.Injective A A],
      IsConnectedRing A →
      IsRepInfinite A →
      (∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M) (_ : Module.Finite A M),
        IsIndecomposable A M ∧ IsOmegaPeriodic A M) →
      ∃ (Ms : ℕ → Type) (_ : ∀ i, AddCommGroup (Ms i))
        (_ : ∀ i, Module A (Ms i)) (_ : ∀ i, Module.Finite A (Ms i)),
        (∀ i, IsIndecomposable A (Ms i) ∧ IsOmegaPeriodic A (Ms i)) ∧
        ∀ i j, i ≠ j → IsEmpty (Ms i ≃ₗ[A] Ms j) := by
  sorry

end OMA.S_mo_333381
