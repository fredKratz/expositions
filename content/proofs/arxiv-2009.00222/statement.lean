import Mathlib

/-!
# Upper bounds for the MD-numbers of k-connected graphs

Source: https://arxiv.org/abs/2009.00222 (v3)
Authors: Ping Li, Xueliang Li.
Paper: Upper bounds for the MD-numbers and characterization of extremal graphs.

Conjecture 4.1 (Section 4): "Suppose G is a k-connected graph. Then md(G) ≤ ⌊n/k⌋."

Definitions from the paper (Section 1). For an edge-colored graph G, an edge-cut M is
monochromatic if all edges of M have the same color. An edge-coloring is a monochromatic
disconnection coloring (MD-coloring) if each pair of distinct vertices has a monochromatic
edge-cut separating them. For a connected graph G, md(G) is the maximum number of colors
of an MD-coloring of G. Here n = |V(G)|.

Formalization notes.
* An edge-coloring is any `f : Sym2 V → ℕ`; only its values on edges matter. The number of
  colors it uses is the number of distinct values on `G.edgeFinset`.
* "M is an edge-cut separating u and v" is: M is a set of edges of G and u, v lie in
  different components of G - M (`G.deleteEdges M`). Monochromatic: f is constant on M.
* md(G) ≤ ⌊n/k⌋ is stated as: every MD-coloring uses at most n / k colors (`/` on ℕ is the
  floor), which is equivalent since md(G) is the maximum over MD-colorings.
* k-connected is the standard notion: n > k and G - S is connected for every vertex set S
  with |S| < k; connectedness of G - S is written as: any two vertices outside S are joined
  by a walk of G avoiding S. We take k ≥ 1 (then G is connected, as md requires).
-/

namespace OMA.S_arxiv_2009_00222

variable {V : Type} [Fintype V]

/-- G is k-connected: more than k vertices, and deleting fewer than k vertices leaves
the graph connected. -/
def KConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧
    ∀ S : Finset V, S.card < k → ∀ u v : V, u ∉ S → v ∉ S →
      ∃ p : G.Walk u v, ∀ x ∈ p.support, x ∉ S

/-- f is an MD-coloring of G: every two distinct vertices are separated by a
monochromatic edge-cut. -/
def IsMDColoring (G : SimpleGraph V) (f : Sym2 V → ℕ) : Prop :=
  ∀ u v : V, u ≠ v → ∃ M : Set (Sym2 V), M ⊆ G.edgeSet ∧ (∃ c : ℕ, ∀ e ∈ M, f e = c) ∧
    ¬ (G.deleteEdges M).Reachable u v

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ), 1 ≤ k → KConnected G k →
    ∀ f : Sym2 V → ℕ, IsMDColoring G f → (G.edgeFinset.image f).card ≤ Fintype.card V / k := by
  sorry

end OMA.S_arxiv_2009_00222
