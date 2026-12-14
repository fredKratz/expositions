import Mathlib

/-!
# Vertex and edge metric dimensions differ by at most the cyclomatic number

Source: https://arxiv.org/abs/2010.10326
Credit: Sudharsan Rajendiran

J. Sedlar and R. Škrekovski, Bounds on metric dimensions of graphs with edge disjoint cycles
(arXiv 2010.10326), Conjecture 14: let `G ≠ K₂` be a graph with cyclomatic number
`c(G) = |E(G)| - |V(G)| + 1`. Then `|dim(G) - edim(G)| ≤ c`.

Conventions: `G` is a connected simple graph on `Fin n` (metric dimensions are defined for
connected graphs); a connected graph on two vertices is `K₂`, so `G ≠ K₂` is `n ≠ 2`.
Distances are `SimpleGraph.dist`; the distance from a vertex `s` to an edge `e = uv` is
`min(d(s, u), d(s, v))`, written as the least `d(s, x)` over the endpoints `x ∈ e`.
A set `S` of vertices distinguishes the vertices (resp. edges) if any two distinct vertices
(resp. edges) have different distance vectors to `S`; `dim(G)` (resp. `edim(G)`) is the least
cardinality of such a set. The inequality is stated in `ℤ`.
-/

namespace OMA.S_arxiv_2010_10326

/-- The distance from the vertex `s` to the edge `e`: the least distance from `s` to an endpoint. -/
noncomputable def edgeDist {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n) (e : Sym2 (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ x ∈ e, G.dist s x = k}

/-- `S` distinguishes all vertices of `G`. -/
def ResolvesVertices {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u v : Fin n, (∀ s ∈ S, G.dist s u = G.dist s v) → u = v

/-- `S` distinguishes all edges of `G`. -/
def ResolvesEdges {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, (∀ s ∈ S, edgeDist G s e = edgeDist G s f) → e = f

/-- The (vertex) metric dimension `dim(G)`. -/
noncomputable def metricDim {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Fin n), S.card = k ∧ ResolvesVertices G S}

/-- The edge metric dimension `edim(G)`. -/
noncomputable def edgeMetricDim {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Fin n), S.card = k ∧ ResolvesEdges G S}

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected → n ≠ 2 →
      |(metricDim G : ℤ) - (edgeMetricDim G : ℤ)| ≤ (G.edgeFinset.card : ℤ) - n + 1 := by
  sorry

end OMA.S_arxiv_2010_10326
