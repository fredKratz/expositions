import Mathlib

/-!
# Triangle-regular graphs and abelian Cayley graphs

Source: N. S. Sheffield, Z. Xi, *Graphs With the Same Edge Count in Each Neighborhood*,
https://arxiv.org/abs/2507.14473 (Conjecture 1, v1)

A graph is `(r, c)`-triangle-regular when every vertex has exactly `r` neighbours and the
neighbourhood of every vertex induces exactly `c` edges.

**Conjecture 1.** If there exists an `(r, c)`-triangle-regular graph, then there exists an
`(r, c)`-triangle-regular abelian Cayley graph.

## Formalization notes

* Graphs are finite and nonempty: `G : SimpleGraph (Fin n)` with `0 < n`.
* An abelian Cayley graph is `SimpleGraph.addCayley S` on a finite additive commutative group `B`,
  for a connection set `S` closed under negation and not containing `0`. The set `S` is not
  required to generate `B`, so the Cayley graph may be disconnected.
-/

namespace OMA.S_arxiv_2507_14473

/-- `G` is `(r, c)`-triangle-regular: every vertex has `r` neighbours, and its neighbourhood
induces `c` edges. -/
def TriangleRegular {V : Type*} (G : SimpleGraph V) (r c : ℕ) : Prop :=
  ∀ v : V, Nat.card (G.neighborSet v) = r ∧
    Nat.card (G.induce (G.neighborSet v)).edgeSet = c

/-- Conjecture 1 of Sheffield and Xi. -/
theorem main :
    ∀ r c : ℕ, (∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n ∧ TriangleRegular G r c) →
      ∃ (B : Type) (_ : AddCommGroup B) (_ : Finite B) (S : Set B),
        (0 : B) ∉ S ∧ (∀ x ∈ S, -x ∈ S) ∧ TriangleRegular (SimpleGraph.addCayley S) r c := by
  sorry

end OMA.S_arxiv_2507_14473
