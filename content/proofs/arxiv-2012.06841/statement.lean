import Mathlib

/-!
# The hull metric on Coxeter groups

Source: https://arxiv.org/abs/2012.06841 (Christian Gaetz, Yibo Gao), Conjecture 1.2.
Credit: @xor2k

Definitions of the source (Section 1). Let `G` be a connected undirected graph and `d` the shortest-path
distance between vertices. A subset `C ⊆ V(G)` is convex if no shortest path between two vertices from
`C` leaves `C`: whenever `u, v ∈ C` and `d(u,w) + d(w,v) = d(u,v)` we must have `w ∈ C`. For
`X ⊆ V(G)`, the convex hull `conv(X)` is the intersection of all convex sets containing `X`.
Definition 1.1: `G` has the strong hull property if for every `u, v, w ∈ V(G)`,
`|conv(u,v)| · |conv(v,w)| ≥ |conv(u,v,w)|`.
For a Coxeter group `W`, `Cay(W)` is the undirected right Cayley graph for `W` with the generating set
of simple reflections.

Conjecture 1.2: 'Let `W` be any Coxeter group, then `Cay(W)` has the strong hull property.'
The abstract says that the conjecture is meant for arbitrary (not-necessarily-finite) Coxeter groups.

Reading choices.
* A Coxeter group is a `CoxeterSystem M W` over a finite index type `B` (Section 2 of the source takes
  a finite generating set `S = {s_1, ..., s_r}`); the entry `M i j = 0` of a `CoxeterMatrix` encodes
  `m_ij = ∞`.
* `Cay(W)`: `u` and `v` are adjacent iff `v = u * s_i` for a simple reflection `s_i`
  (`SimpleGraph.fromRel` symmetrizes this relation, which is symmetric already, and drops loops, of
  which there are none). The distance is `SimpleGraph.dist` of this connected graph.
* `|·|` is the cardinality `Set.encard` with values in `ℕ∞`, so that the statement makes sense without
  knowing beforehand that the hulls are finite (they are: the hull of a finite set is finite).
-/

namespace OMA.S_arxiv_2012_06841

/-- `C` is convex in `G`: every vertex on a shortest path between two vertices of `C` lies in `C`. -/
def IsConvex {V : Type*} (G : SimpleGraph V) (C : Set V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ∀ w : V, G.dist u w + G.dist w v = G.dist u v → w ∈ C

/-- The convex hull of `X` in `G`: the intersection of all convex sets containing `X`. -/
def conv {V : Type*} (G : SimpleGraph V) (X : Set V) : Set V :=
  ⋂₀ {C | IsConvex G C ∧ X ⊆ C}

/-- The undirected right Cayley graph of a Coxeter system with respect to the simple reflections. -/
def cay {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : SimpleGraph W :=
  SimpleGraph.fromRel fun u v => ∃ i : B, v = u * cs.simple i

theorem main : ∀ (B : Type) [Finite B] (M : CoxeterMatrix B) (W : Type) [Group W]
    (cs : CoxeterSystem M W) (u v w : W),
    (conv (cay cs) {u, v, w}).encard ≤
      (conv (cay cs) {u, v}).encard * (conv (cay cs) {v, w}).encard := by
  sorry

end OMA.S_arxiv_2012_06841
