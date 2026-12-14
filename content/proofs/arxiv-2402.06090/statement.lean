import Mathlib

namespace OMA.S_arxiv_2402_06090

open scoped BigOperators

/-- The variables in the affine chart in which the distinguished edge
coordinate is one. -/
private abbrev ChartField {n : ℕ} {G : SimpleGraph (Fin n)} (base : G.edgeSet) :=
  FractionRing (MvPolynomial {e : G.edgeSet // e ≠ base} ℂ)

private noncomputable def edgeCoordinate {n : ℕ} {G : SimpleGraph (Fin n)}
    (base e : G.edgeSet) : ChartField base := by
  classical
  exact if h : e = base then 1 else
    algebraMap (MvPolynomial {a : G.edgeSet // a ≠ base} ℂ) (ChartField base)
      (MvPolynomial.X ⟨e, h⟩)

/-- Differentiate the spanning-tree polynomial with respect to `e`
before dehomogenizing. Only trees containing `e` contribute, and each
contributes the product of the coordinates of its other edges. -/
private noncomputable def treeGradient {n : ℕ} {G : SimpleGraph (Fin n)}
    (base e : G.edgeSet) : ChartField base := by
  classical
  exact ∑ T ∈ (Finset.univ : Finset (SimpleGraph (Fin n))).filter
      (fun T => T ≤ G ∧ T.IsTree ∧ e.val ∈ T.edgeSet),
    ∏ a ∈ (Finset.univ : Finset G.edgeSet).filter (fun a => a.val ∈ T.edgeSet ∧ a ≠ e),
      edgeCoordinate base a

/-- The projective gradient map is birational exactly when pullbacks of
the target affine coordinates generate the source rational function
field. These pullbacks are the ratios of partial derivatives. -/
private def treePolynomialHomaloidal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ base : G.edgeSet, treeGradient base base ≠ 0 ∧
    IntermediateField.adjoin ℂ
      (Set.range fun e : G.edgeSet => treeGradient base e / treeGradient base base) = ⊤

/-- Every cycle of length at least four has a chord. -/
private def chordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ k : ℕ, ∀ v : Fin (k + 4) ↪ Fin n,
    (∀ i : Fin (k + 4), G.Adj (v i) (v (i + 1))) →
      ∃ i j : Fin (k + 4), G.Adj (v i) (v j) ∧ i + 1 ≠ j ∧ j + 1 ≠ i

/-- Cox, Misra and Semnani, arXiv:2402.06090, Conjecture 2.17
(https://arxiv.org/html/2402.06090).
For a connected graph in the spanning-tree model, its spanning-tree
polynomial is homaloidal if and only if the graph is chordal. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n), G.Connected →
      (treePolynomialHomaloidal G ↔ chordal G) := by
  sorry

end OMA.S_arxiv_2402_06090
