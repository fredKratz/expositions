import Mathlib.Data.Finite.Defs
import Mathlib.Data.Setoid.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs

namespace OMA.S_arxiv_2609_26201

def IsParfilter {X : Type} (F : Set (Setoid X)) : Prop :=
  ⊤ ∈ F ∧ ⊥ ∉ F ∧
  (∀ P Q : Setoid X, P ∈ F → P ≤ Q → Q ∈ F) ∧
  (∀ P Q : Setoid X, P ∈ F → Q ∈ F → P ⊓ Q ∈ F)

def IsTypeTwo {X : Type} (F : Set (Setoid X)) : Prop :=
  IsParfilter F ∧
  (∀ G : Set (Setoid X), IsParfilter G → F ⊆ G → G ⊆ F) ∧
  (∀ P : Setoid X, Finite (Quotient P) → P ∈ F)

noncomputable def oneBlock {X : Type} (A : Set X) : Setoid X := by
  classical
  exact Setoid.ker fun x => if x ∈ A then (none : Option X) else some x

def IsFree {X : Type} (u : Ultrafilter X) : Prop :=
  ∀ x : X, ({x} : Set X) ∉ u.toFilter

def HasHeart {X : Type} (F : Set (Setoid X)) (u : Ultrafilter X) : Prop :=
  IsFree u ∧ ∀ A : Set X, A ∈ u.toFilter ↔ oneBlock A ∈ F

def IsSaturated {X : Type} (P : Setoid X) (A : Set X) : Prop :=
  ∀ x y : X, P.r x y → (x ∈ A ↔ y ∈ A)

def partitionFiber {X : Type} (P : Setoid X) (u : Ultrafilter X) :
    Set (Ultrafilter X) :=
  {v | IsFree v ∧ ∀ A : Set X, IsSaturated P A → (A ∈ u.toFilter ↔ A ∈ v.toFilter)}

/-- The membership formulation of Open Problem 5.6 on partition fibers. -/
theorem main :
    ∀ (X : Type) [Infinite X] (F : Set (Setoid X)) (u : Ultrafilter X),
      IsTypeTwo F → HasHeart F u →
        ∀ P Q : Setoid X, P ∈ F → partitionFiber P u = partitionFiber Q u → Q ∈ F := by
  sorry

end OMA.S_arxiv_2609_26201
