import Mathlib

/-!
# What is the crossing number of dodecahedron with a copy of K_5 inside each face

Source: https://mathoverflow.net/questions/375927
Credit: @MBMMurad

The question: "Suppose we are given a regular dodecahedron. Then we add five crossed edges inside
each of its faces (actually, inside each face it is a copy of K_5). It is clear that this drawing
has 60 crossings. My question now is whether such a graph has crossing number 60?" (No answer has
been posted; the comments give the lower bounds 36 and 54.)

Formalization notes:
* `main` is the proposition asked about (`cr = 60`); a proof answers yes, a disproof answers no.
* Vertices `Fin 20`: outer pentagon `aᵢ = i`, `bᵢ = 5 + i`, `cᵢ = 10 + i`, inner pentagon
  `dᵢ = 15 + i` (`i` mod 5). The 30 dodecahedron edges are `aᵢaᵢ₊₁`, `aᵢbᵢ`, `bᵢcᵢ`, `bᵢ₊₁cᵢ`,
  `cᵢdᵢ`, `dᵢdᵢ₊₁` (every vertex has degree 3). The 12 pentagonal faces are `a₀…a₄`, `d₀…d₄`,
  `aᵢaᵢ₊₁bᵢ₊₁cᵢbᵢ` and `cᵢbᵢ₊₁cᵢ₊₁dᵢ₊₁dᵢ`.
* The graph `G` joins two vertices that lie on a common face (on a pentagon this adds its 5
  diagonals, so each face spans a `K_5`). Two faces share at most an edge, so `G` has the 30 edges
  and 60 diagonals.
* Drawings follow the conventions of the merged `statements/opg-the-crossing-number-of-the-
  complete-bipartite-graph.lean`: vertices are distinct points of the plane, edges are arcs between
  their endpoints, no edge passes through another vertex, adjacent edges share only their common
  endpoint, nonadjacent edges share at most one point, and no non-vertex point lies on three
  edges. The number of crossings is the number of unordered pairs of nonadjacent edges that meet,
  and `cr` is its minimum over all drawings.
-/

namespace OMA.S_mo_375927

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The 12 pentagonal faces of the dodecahedron (`aᵢ = i`, `bᵢ = 5 + i`, `cᵢ = 10 + i`,
`dᵢ = 15 + i`). -/
def faces : List (List (Fin 20)) :=
  [[0, 1, 2, 3, 4], [15, 16, 17, 18, 19],
    [0, 1, 6, 10, 5], [1, 2, 7, 11, 6], [2, 3, 8, 12, 7], [3, 4, 9, 13, 8], [4, 0, 5, 14, 9],
    [10, 6, 11, 16, 15], [11, 7, 12, 17, 16], [12, 8, 13, 18, 17], [13, 9, 14, 19, 18],
    [14, 5, 10, 15, 19]]

/-- Two distinct vertices are adjacent in `G` iff they lie on a common face. -/
def Adj (u v : Fin 20) : Prop :=
  u ≠ v ∧ ∃ f ∈ faces, u ∈ f ∧ v ∈ f

/-- Edges of `G`, as pairs `(u, v)` with `u < v`. -/
abbrev Edge : Type :=
  {e : Fin 20 × Fin 20 // e.1 < e.2 ∧ Adj e.1 e.2}

/-- Two distinct edges are adjacent iff they share an endpoint. -/
def EdgeAdj (e e' : Edge) : Prop :=
  e.1.1 = e'.1.1 ∨ e.1.1 = e'.1.2 ∨ e.1.2 = e'.1.1 ∨ e.1.2 = e'.1.2

/-- A drawing of `G` in the plane. -/
structure Drawing where
  pos : Fin 20 → Plane
  pos_inj : Function.Injective pos
  arc : Edge → unitInterval → Plane
  arc_cont : ∀ e, Continuous (arc e)
  arc_inj : ∀ e, Function.Injective (arc e)
  arc_zero : ∀ e, arc e 0 = pos e.1.1
  arc_one : ∀ e, arc e 1 = pos e.1.2
  /-- no edge contains a vertex other than its endpoints -/
  no_vertex : ∀ e v, v ≠ e.1.1 → v ≠ e.1.2 → pos v ∉ Set.range (arc e)
  /-- adjacent edges share only their common endpoint -/
  adjacent_meet : ∀ e e' : Edge, e ≠ e' → ∀ v, (v = e.1.1 ∨ v = e.1.2) → (v = e'.1.1 ∨ v = e'.1.2) →
    Set.range (arc e) ∩ Set.range (arc e') = {pos v}
  /-- nonadjacent edges share at most one point -/
  nonadjacent_meet : ∀ e e', ¬ EdgeAdj e e' → (Set.range (arc e) ∩ Set.range (arc e')).Subsingleton
  /-- no three edges through a common non-vertex point -/
  no_triple : ∀ p : Plane, p ∉ Set.range pos → ∀ e₁ e₂ e₃,
    p ∈ Set.range (arc e₁) → p ∈ Set.range (arc e₂) → p ∈ Set.range (arc e₃) →
    e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃

open Classical in
/-- Number of crossings: unordered pairs of nonadjacent edges that meet (ordered pairs, halved). -/
noncomputable def Drawing.crossings (D : Drawing) : ℕ :=
  (Finset.univ.filter fun p : Edge × Edge =>
    ¬ EdgeAdj p.1 p.2 ∧ (Set.range (D.arc p.1) ∩ Set.range (D.arc p.2)).Nonempty).card / 2

/-- The crossing number of `G`. -/
noncomputable def cr : ℕ :=
  sInf (Set.range Drawing.crossings)

/-- The dodecahedron with a `K_5` in every face has crossing number 60. -/
theorem main : cr = 60 := by
  sorry

end OMA.S_mo_375927
