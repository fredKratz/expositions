import Mathlib

/-!
# Facet normals at the strong Carathéodory bound

Source: https://arxiv.org/html/2507.11013, Conjecture 1.

An irredundant halfspace description records the outward unit normals.
For each normal, a point on its supporting hyperplane is strictly inside
all the other halfspaces, so that hyperplane supports a facet. The
Carathéodory number uses closed sets contained in a translate of the
polytope, as in Problem 1 of the paper.
-/

namespace OMA.S_arxiv_2507_11013

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def HasFacetNormals {d : ℕ} (P : Set (Space d)) (H : Finset (Space d)) : Prop :=
  IsCompact P ∧ (interior P).Nonempty ∧ (∀ u ∈ H, ‖u‖ = 1) ∧
    ∃ offset : Space d → ℝ,
      P = {x | ∀ u ∈ H, inner ℝ u x ≤ offset u} ∧
      ∀ u ∈ H, ∃ x : Space d, inner ℝ u x = offset u ∧
        ∀ v ∈ H, v ≠ u → inner ℝ v x < offset v

def InStrongHull {d : ℕ} (K X : Set (Space d)) (x : Space d) : Prop :=
  ∀ t : Space d, (∀ y ∈ X, y - t ∈ K) → x - t ∈ K

def StrongCaratheodoryBound {d : ℕ} (K : Set (Space d)) (k : ℕ) : Prop :=
  ∀ X : Set (Space d), IsClosed X → (∃ t : Space d, ∀ y ∈ X, y - t ∈ K) →
    ∀ x : Space d, InStrongHull K X x →
      ∃ Y : Finset (Space d), (↑Y : Set (Space d)) ⊆ X ∧ Y.card ≤ k ∧
        InStrongHull K (↑Y : Set (Space d)) x

def IsSimplex {d : ℕ} (P : Set (Space d)) : Prop :=
  ∃ v : Fin (d + 1) → Space d, AffineIndependent ℝ v ∧
    P = convexHull ℝ (Set.range v)

def IsPyramid {d : ℕ} (P : Set (Space d)) : Prop :=
  ∃ (v apex : Space d) (height : ℝ), v ≠ 0 ∧ inner ℝ v apex ≠ height ∧
    P = convexHull ℝ (insert apex (P ∩ {x | inner ℝ v x = height}))

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (K : Set (Space d)) (H : Finset (Space d)),
      HasFacetNormals K H →
      IsLeast {k | StrongCaratheodoryBound K k} (H.card - 1) →
      ∃ P : Set (Space d), HasFacetNormals P H ∧
        ((∃ (S : Set (Space d)) (u : Space d) (b : ℝ),
          IsSimplex S ∧ H.card = d + 2 ∧ P = S ∩ {x | inner ℝ u x ≤ b}) ∨
          (IsPyramid P ∧ ¬ IsSimplex P)) := by
  sorry

end OMA.S_arxiv_2507_11013
