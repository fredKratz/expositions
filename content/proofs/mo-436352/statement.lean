import Mathlib

/-!
# A Brouwer-type fixed point property for quasi-compact T0 absolute extensors

Source: https://mathoverflow.net/questions/436352

Credit: Sudharsan Rajendiran

The asker looks for a form of the Brouwer fixed point theorem covering both metrizable
spaces and finite topological spaces, and asks whether the following is true: every
continuous self-map of a quasi-compact `T0` space which is an absolute extensor for
normal spaces has a fixed point. (The version with contractible in place of absolute
extensor is false by Kinoshita's example, and `T0` cannot be dropped.) No answer has been
posted; we state the proposed formulation in the affirmative direction, as asked.

Formalization conventions.
* Quasi-compact is `CompactSpace X`; `T0` is `T0Space X`.
* Normal spaces are taken in the classical sense including `T1`, i.e. `T4Space`.
* `X` is an absolute extensor for normal spaces if for every normal space `Y` (in the
  same universe), every closed `A ⊆ Y` and every continuous `f : A → X`, there is a
  continuous `g : Y → X` with `g a = f a` for all `a ∈ A`.
* An endomorphism is a continuous map `X → X`.
-/

namespace OMA.S_mo_436352

/-- `X` is an absolute extensor for (classical, `T1`) normal spaces. -/
def IsAENormal (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T4Space Y] (A : Set Y), IsClosed A →
    ∀ f : C(A, X), ∃ g : C(Y, X), ∀ a : A, g a = f a

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T0Space X],
      IsAENormal X → ∀ f : C(X, X), ∃ x : X, f x = x := by
  sorry

end OMA.S_mo_436352
