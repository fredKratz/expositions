import Mathlib

/-!
# Does the multiorbital bivariate chromatic polynomial determine the orbital polynomial?

Source: https://arxiv.org/html/2609.01866v5#S3.SS8

The converse question in §3.8 asks whether equality of the multiorbital
bivariate chromatic polynomials for two faithful actions of the same finite
group implies equality of their orbital bivariate chromatic polynomials.
Groups are written additively, with no commutativity assumption. The polynomials
are compared by their evaluations at all integers `0 ≤ y ≤ x`. These evaluations
determine a rational bivariate polynomial, since fixing `y` leaves infinitely many
`x`, and then varying `y` gives infinitely many roots for each coefficient of `x`.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2609_01866

/-- The number of generalized proper colorings fixed by `g`.
Testing every original edge on the quotient retains the constraint of a loop
when its endpoints lie in the same cyclic orbit. -/
noncomputable def fixedCount {G V : Type} [AddGroup G] [AddAction G V]
    (graph : SimpleGraph V) (g : G) (x y : ℕ) : ℕ :=
  Nat.card { color : AddAction.orbitRel.Quotient (AddSubgroup.zmultiples g) V → Fin x //
    ∀ u v, graph.Adj u v → (color (Quotient.mk'' u)).val < y →
      (color (Quotient.mk'' v)).val < y → color (Quotient.mk'' u) ≠ color (Quotient.mk'' v) }

/-- An element receives one reciprocal-order contribution for each subgroup that contains it. -/
noncomputable def subgroupWeight {G : Type} [AddGroup G] [Fintype G] (g : G) : ℚ := by
  classical
  letI := Fintype.ofFinite (AddSubgroup G)
  exact ∑ H : AddSubgroup G, if g ∈ H then 1 / (Nat.card H : ℚ) else 0

/-- The orbital bivariate chromatic polynomial, evaluated at `x,y`. -/
noncomputable def orbital {G V : Type} [AddGroup G] [Fintype G] [AddAction G V]
    (graph : SimpleGraph V) (x y : ℕ) : ℚ :=
  (∑ g : G, (fixedCount graph g x y : ℚ)) / (Fintype.card G : ℚ)

/-- The multiorbital bivariate chromatic polynomial, evaluated at `x,y`. -/
noncomputable def multiorbital {G V : Type} [AddGroup G] [Fintype G] [AddAction G V]
    (graph : SimpleGraph V) (x y : ℕ) : ℚ :=
  ∑ g : G, subgroupWeight g * (fixedCount graph g x y : ℚ)

/-- Every group element acts by a graph automorphism. -/
def PreservesAdj {G V : Type} [AddGroup G] [AddAction G V] (graph : SimpleGraph V) : Prop :=
  ∀ (g : G) (u v : V), graph.Adj (g +ᵥ u) (g +ᵥ v) ↔ graph.Adj u v

/-- The action has trivial kernel. -/
def Faithful {G V : Type} [AddGroup G] [AddAction G V] : Prop :=
  ∀ g : G, (∀ v : V, g +ᵥ v = v) → g = 0

theorem main : ∀ (G V W : Type) [AddGroup G] [Fintype G] [Finite V] [Finite W]
    [AddAction G V] [AddAction G W] (graph : SimpleGraph V) (other : SimpleGraph W),
    PreservesAdj (G := G) graph → PreservesAdj (G := G) other →
    Faithful (G := G) (V := V) → Faithful (G := G) (V := W) →
    (∀ x y : ℕ, y ≤ x → multiorbital (G := G) graph x y = multiorbital (G := G) other x y) →
      (∀ x y : ℕ, y ≤ x → orbital (G := G) graph x y = orbital (G := G) other x y) := by
  sorry

end OMA.S_arxiv_2609_01866
