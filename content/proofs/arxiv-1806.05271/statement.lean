import Mathlib

/-!
# Large monochromatic components in multicolored bipartite graphs

Source: https://arxiv.org/abs/1806.05271
Credit: Sudharsan Rajendiran

DeBiasio, Krueger and Sárközy (Large monochromatic components in multicolored bipartite graphs,
Conjecture 1.5) conjecture: let `r ≥ 3` and let `G` be an `(X, Y)`-bipartite graph with `|X| = m`,
`|Y| = n`. If `δ(X, Y) > (1 - 1/(r+1)) n` and `δ(Y, X) > (1 - 1/(r+1)) m`, then in every
`r`-coloring of the edges of `G` there is a monochromatic component on at least `(m + n)/r`
vertices. (The case `r = 2` is proved in the paper.)

Conventions: the vertex set is `Fin m ⊕ Fin n`, with `X` the left and `Y` the right summand; `G`
has no edge inside `X` and none inside `Y`. `δ(X, Y)` is the minimum over `x ∈ X` of the number of
neighbours of `x` in `Y` (and symmetrically for `δ(Y, X)`); the strict inequality
`deg > (1 - 1/(r+1)) n` is written in integers as `r * n < (r + 1) * deg`. An `r`-coloring is a map
`c` from the edge set of `G` to `Fin r`; the color-`i` graph has exactly the edges of color `i`, and a
monochromatic component is a connected component of some color-`i` graph, its size being the number
of its vertices. We assume the graph is nonempty (`0 < m + n`; for `m = n = 0` there is no
component at all). The bound `|C| ≥ (m + n)/r` is written `m + n ≤ r * |C|`.
-/

namespace OMA.S_arxiv_1806_05271

/-- The subgraph of `G` formed by the edges of color `i` under the edge coloring `c`. -/
def colorGraph {V : Type*} {r : ℕ} (G : SimpleGraph V) (c : G.edgeSet → Fin r) (i : Fin r) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = i}

/-- `G` is an `(X, Y)`-bipartite graph: no edges inside `X` and no edges inside `Y`. -/
def IsXYBipartite {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) : Prop :=
  (∀ x x' : Fin m, ¬ G.Adj (Sum.inl x) (Sum.inl x')) ∧
    ∀ y y' : Fin n, ¬ G.Adj (Sum.inr y) (Sum.inr y')

/-- The number of neighbours in `Y` of the vertex `x ∈ X`. -/
noncomputable def degXY {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) (x : Fin m) : ℕ :=
  {y : Fin n | G.Adj (Sum.inl x) (Sum.inr y)}.ncard

/-- The number of neighbours in `X` of the vertex `y ∈ Y`. -/
noncomputable def degYX {m n : ℕ} (G : SimpleGraph (Fin m ⊕ Fin n)) (y : Fin n) : ℕ :=
  {x : Fin m | G.Adj (Sum.inl x) (Sum.inr y)}.ncard

theorem main :
    ∀ (r m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)), 3 ≤ r → 0 < m + n → IsXYBipartite G →
      (∀ x : Fin m, r * n < (r + 1) * degXY G x) →
      (∀ y : Fin n, r * m < (r + 1) * degYX G y) →
      ∀ c : G.edgeSet → Fin r, ∃ (i : Fin r) (C : (colorGraph G c i).ConnectedComponent),
        m + n ≤ r * C.supp.ncard := by
  sorry

end OMA.S_arxiv_1806_05271
