import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2110_06453

/-- Barycentric coordinates in the `(d + 1)`-fold join of the discrete group
`G`. A simplex uses at most one vertex from each copy of `G`. -/
def JoinPoint (G : Type) [Fintype G] (d : ℕ) :=
  {x : (Fin (d + 1) × G) → ℝ //
    (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧
    ∀ (i : Fin (d + 1)) (a b : G), 0 < x (i, a) → 0 < x (i, b) → a = b}

instance (G : Type) [Fintype G] (d : ℕ) : TopologicalSpace (JoinPoint G d) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- An open cover by `k` sets, each disjoint from its translates by all
nonidentity group elements. The equation of coordinates expresses `y = g • x`
under the left multiplication action on the join. -/
def HasCover (G : Type) [Group G] [Fintype G] (d k : ℕ) : Prop :=
  ∃ U : Fin k → Set (JoinPoint G d),
    (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
    ∀ (i : Fin k) (g : G), g ≠ 1 → ∀ x y : JoinPoint G d,
      (∀ (j : Fin (d + 1)) (a : G), y.val (j, g * a) = x.val (j, a)) →
        x ∈ U i → y ∉ U i

/-- The generalized Borsuk covering-number conjecture (Conjecture 3.5),
using the canonical classifying space in Example 2.5(2). The group has at
least two elements, as in the lower bound motivating the conjecture.
Source: https://arxiv.org/html/2110.06453 -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G], 2 ≤ Fintype.card G →
      ∀ d : ℕ, IsLeast {k : ℕ | HasCover G d k} (Fintype.card G + d) := by
  sorry

end OMA.S_arxiv_2110_06453
