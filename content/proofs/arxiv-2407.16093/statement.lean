import Mathlib

/-!
# Dimension of the span of rooted spanning-tree vectors

Source: Matteo Polettini, Pedro E. Harunari, Sara Dal Cengio, Vivien Lecomte,
*Coplanarity of rooted spanning-tree vectors*, https://arxiv.org/abs/2407.16093 (v1).

## The problem (as the source states it)

A weighted directed graph `G = (X, E, r)` has vertices `X`, edges `x → y` in `E ⊆ X × X` and
positive weights `r : E → ℝ₊`; the graph is assumed irreducible: there is a path `x ↝ y` of
nonzero weight between any two vertices (§2.1). A rooted spanning tree `T_x` with root `x` is a
spanning tree each of whose edges is directed along the unique path to the root, and
`r(T_x)` is the product of the rates of its edges (with `r(∅) = 1`). For disjoint edge sets
`A, B ⊆ E`, Definition 1 sets

  `τ_x^{A∖∖B} = ∑_{T_x : A ∩ T_x = ∅, B ⊆ T_x} r(T_x)`.

Pin `n` reversible edges `±1, …, ±n` (both orientations are edges of `G`). For every root `x`
the spanning-tree vector `τ_x` collects the conditioned polynomials obtained by prescribing, for
each pinned edge, that the tree contains neither orientation, the forward orientation only, or
the backward orientation only; no tree contains both orientations, so `τ_x` has `3^n`
coordinates (§4, Eq. (43); for `n = 1` this is Eq. (16)). The authors prove that for `n = 1`
the vectors `τ_x` span a 2-dimensional space independently of the topology of the graph and the
number of vertices (Theorem 3), and treat `n = 2` with a 3-dimensional span. They conclude
(Introduction and §4):

> Finally, we conjecture that the `3^n`-vectors representing the deletion-constriction through
> `n` reversible edges span a `n + 1` dimensional space.

## Formalization notes

* **Graph.** Vertices are `Fin N` with `N ≥ 1`. Rates are a function `r : Fin N → Fin N → ℝ`
  with `r a b ≥ 0`; the edge set is `E = {a → b : a ≠ b, 0 < r a b}`. Diagonal values are never
  used. Irreducibility is `Relation.ReflTransGen` of the positive-rate relation, for every pair.
* **Rooted spanning trees.** A spanning tree rooted at `x` is encoded by its parent map
  `p : Fin N → Fin N`: `p x = x` marks the root (and contributes no edge), every other vertex
  `v` has the tree edge `v → p v`, which must be an edge of `G` (`p v ≠ v`, `0 < r v (p v)`),
  and following parent pointers from any vertex reaches the root. This is a bijection with the
  edge sets `T_x` of the source, and `r(T_x) = ∏_{v ≠ x} r v (p v)`.
* **Pinned edges.** `pin i = (a, b)` is the `i`-th pinned edge with reference forward
  orientation `a → b`. Both `a → b` and `b → a` have positive rate (the edge is reversible),
  `a ≠ b`, and different indices give different unordered edges (injectivity through
  `Sym2.mk`).
* **Coordinates.** `pinStatus x p (a, b)` is `1` when the tree contains `a → b`, `2` when it
  contains `b → a`, and `0` when it contains neither. A coordinate of `τ_x` is a status
  assignment `c : Fin n → Fin 3`, and `tauVec r pin x c` is the conditioned polynomial
  `τ_x^{A∖∖B}` with `B` the prescribed orientations and `A` the remaining orientations of the
  pinned edges. This is the source's vector up to the order of coordinates, which does not
  affect the span.
* **Span dimension.** Span a `n + 1` dimensional space is
  `Module.finrank ℝ (Submodule.span ℝ (Set.range (tauVec r pin))) = n + 1`, the span being
  taken over all roots `x`, inside `(Fin n → Fin 3) → ℝ`.
* **Extra non-degeneracy hypotheses.** Besides the source's standing assumptions, we require
  `n + 1 ≤ N` (so that there are at least `n + 1` roots), and that the graph stays irreducible
  after both orientations of every pinned edge are deleted (the technical condition the source
  imposes in §2.5 and §3.3 when pinning edges). These only shrink the class of graphs
  considered, so the formal statement is implied by the source's conjecture.
-/

namespace OMA.S_arxiv_2407_16093

/-- `p` is the parent map of a spanning tree of the rate graph `r` rooted at `x`: the root is
fixed, every other vertex points along an edge of positive rate, and every vertex reaches the
root by following parent pointers. -/
def IsRootedTree {N : ℕ} (r : Fin N → Fin N → ℝ) (x : Fin N) (p : Fin N → Fin N) : Prop :=
  p x = x ∧ (∀ v, v ≠ x → p v ≠ v ∧ 0 < r v (p v)) ∧ ∀ v, ∃ k : ℕ, p^[k] v = x

/-- Status of the pinned edge `e = (a, b)` in the tree with parent map `p` rooted at `x`:
`1` if the tree contains the forward edge `a → b`, `2` if it contains the backward edge
`b → a`, `0` if it contains neither. -/
def pinStatus {N : ℕ} (x : Fin N) (p : Fin N → Fin N) (e : Fin N × Fin N) : Fin 3 :=
  if e.1 ≠ x ∧ p e.1 = e.2 then 1 else if e.2 ≠ x ∧ p e.2 = e.1 then 2 else 0

open Classical in
/-- The rooted spanning-tree vector at root `x`: its coordinate `c` is the conditioned
rooted spanning-tree polynomial summing `r(T_x)` over the trees whose pinned-edge statuses are
`c`. -/
noncomputable def tauVec {N n : ℕ} (r : Fin N → Fin N → ℝ) (pin : Fin n → Fin N × Fin N)
    (x : Fin N) : (Fin n → Fin 3) → ℝ := fun c =>
  ∑ p : Fin N → Fin N,
    if IsRootedTree r x p ∧ ∀ i, pinStatus x p (pin i) = c i then
      ∏ v ∈ Finset.univ.erase x, r v (p v)
    else 0

/-- Conjecture of Polettini–Harunari–Dal Cengio–Lecomte (arXiv:2407.16093): for an irreducible
weighted directed graph with `n` pinned distinct reversible edges, the rooted spanning-tree
vectors `τ_x`, `x ∈ X`, span a space of dimension `n + 1`. -/
theorem main :
    ∀ (N n : ℕ) (r : Fin N → Fin N → ℝ) (pin : Fin n → Fin N × Fin N),
      n + 1 ≤ N →
      (∀ a b, 0 ≤ r a b) →
      (∀ x y, Relation.ReflTransGen (fun a b => 0 < r a b) x y) →
      (∀ i, (pin i).1 ≠ (pin i).2 ∧ 0 < r (pin i).1 (pin i).2 ∧ 0 < r (pin i).2 (pin i).1) →
      Function.Injective (fun i => Sym2.mk (pin i)) →
      (∀ x y, Relation.ReflTransGen
        (fun a b => 0 < r a b ∧ ∀ i, Sym2.mk (a, b) ≠ Sym2.mk (pin i)) x y) →
      Module.finrank ℝ (Submodule.span ℝ (Set.range (tauVec r pin))) = n + 1 := by
  sorry

end OMA.S_arxiv_2407_16093
