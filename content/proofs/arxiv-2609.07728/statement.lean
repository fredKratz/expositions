import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Partition.Finpartition

namespace OMA.S_arxiv_2609_07728

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev GraphPolynomial := MvPolynomial (Option ℕ) ℤ

noncomputable def edges {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Edge n) := by
  classical
  exact Finset.univ.filter fun e => e.1 < e.2 ∧ G.Adj e.1 e.2

def spanningGraph {n : ℕ} (F : Finset (Edge n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v => (u, v) ∈ F

noncomputable def components {n : ℕ} (F : Finset (Edge n)) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.image fun u => Finset.univ.filter fun v => (spanningGraph F).Reachable u v

noncomputable def forests {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Finset (Edge n)) := by
  classical
  exact (edges G).powerset.filter fun F => (spanningGraph F).IsAcyclic

def edgeKey {n : ℕ} (e : Edge n) : ℕ := e.1.val * n + e.2.val

/-- The endpoints must be connected by forest edges greater than the added edge. -/
noncomputable def activeEdges {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Edge n)) :
    Finset (Edge n) := by
  classical
  exact (edges G \ F).filter fun e =>
    (spanningGraph (F.filter fun f => edgeKey e < edgeKey f)).Reachable e.1 e.2

def internalEdges {n : ℕ} (F : Finset (Edge n)) (B : Finset (Fin n)) : Finset (Edge n) :=
  F.filter fun e => e.1 ∈ B ∧ e.2 ∈ B

noncomputable def loopy {n : ℕ} (G : SimpleGraph (Fin n)) : GraphPolynomial :=
  ∑ F ∈ forests G,
    let A := activeEdges G F
    MvPolynomial.X none ^ ((edges G).card - F.card - A.card) *
      ∏ B ∈ components F,
        MvPolynomial.X (some ((internalEdges F B).card + (internalEdges A B).card))

noncomputable def uPolynomial {n : ℕ} (G : SimpleGraph (Fin n)) : GraphPolynomial :=
  ∑ F ∈ forests G, MvPolynomial.X none ^ (activeEdges G F).card *
    ∏ B ∈ components F, MvPolynomial.X (some B.card)

noncomputable def polychromate {n : ℕ} (G : SimpleGraph (Fin n)) : GraphPolynomial := by
  classical
  exact ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
    let A := (edges G).filter fun e => ∃ B ∈ P.parts, e.1 ∈ B ∧ e.2 ∈ B
    MvPolynomial.X none ^ A.card * ∏ B ∈ P.parts, MvPolynomial.X (some B.card)

/-- Stanley's Tutte symmetric function in the power-sum coordinates. -/
noncomputable def tutteSymmetric {n : ℕ} (G : SimpleGraph (Fin n)) : GraphPolynomial :=
  ∑ A ∈ (edges G).powerset, MvPolynomial.X none ^ A.card *
    ∏ B ∈ components A, MvPolynomial.X (some B.card)

/-- The equivalence conjecture for simple graphs, Conjecture 8.1. -/
theorem main :
    ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
      (loopy G = loopy H ↔ uPolynomial G = uPolynomial H) ∧
      (uPolynomial G = uPolynomial H ↔ polychromate G = polychromate H) ∧
      (polychromate G = polychromate H ↔ tutteSymmetric G = tutteSymmetric H) := by
  sorry

end OMA.S_arxiv_2609_07728
