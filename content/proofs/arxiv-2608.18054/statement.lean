import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Instances.Real.Lemmas

namespace OMA.S_arxiv_2608_18054

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev LatticePoint (d : ℕ) := Fin d → ℤ

def IsLatticePolytope {d : ℕ} (P : Set (Point d)) : Prop :=
  ∃ S : Finset (LatticePoint d),
    P = convexHull ℝ ((fun x : LatticePoint d => fun i => (x i : ℝ)) '' (S : Set (LatticePoint d)))

def polar {d : ℕ} (P : Set (Point d)) : Set (Point d) :=
  {y | ∀ x ∈ P, (∑ i : Fin d, x i * y i) ≤ 1}

abbrev Reflexive (d : ℕ) :=
  {P : Set (Point d) // IsLatticePolytope P ∧ 0 ∈ interior P ∧ IsLatticePolytope (polar P)}

def NestedRepresentatives {d : ℕ} (P Q : Reflexive d) : Prop :=
  ∃ A : Matrix (Fin d) (Fin d) ℤ, IsUnit A ∧
    let image := (fun x : Point d => (A.map fun a : ℤ => (a : ℝ)).mulVec x) '' P.val
    image ⊆ Q.val ∨ Q.val ⊆ image

/-- The reflexive-polytope inclusion-connectivity conjecture of Section 9.1. -/
theorem main :
    ∀ d : ℕ, 1 ≤ d → ∀ P Q : Reflexive d,
      Relation.ReflTransGen NestedRepresentatives P Q := by
  sorry

end OMA.S_arxiv_2608_18054
