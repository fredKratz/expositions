import Mathlib

/-!
# Minimum size forcing an orientation of diameter at most `d`

Source: S. Boriboon, T. Kittipassorn, *A Size Condition for Small Diameter Orientable Graphs*,
https://arxiv.org/abs/2508.17569 (Conjecture 4, v1)
Credit: @SulkBash

## The problem (as the source states it)

A graph is *bridgeless* if it is connected and contains no bridge. An *orientation* of `G` assigns
a direction to every edge; its *diameter* is the largest directed distance between two vertices.
For `2 ≤ d ≤ n - 2`, let `m(n, d)` be the minimum number `m` such that every bridgeless graph of
order `n` and size at least `m` has an orientation of diameter at most `d`.

Koh and Tay conjectured, and Cochran, Czabarka, Dankelmann and Székely proved, that
`m(n, 2) = C(n, 2) - n + 5`. The source proves `m(n, n - 2) = n + 3` and asks for `m(n, d)` in
general.

**Conjecture 4.** For `2 ≤ d ≤ n - 2`, we have `m(n, d) = C(n - d, 2) + n + 2`.

## Formalization notes

* **Graphs.** `G : SimpleGraph (Fin n)` with decidable adjacency; its size is
  `G.edgeFinset.card`.
* **Bridgeless.** `G.Connected` and no edge of `G` is a bridge (`SimpleGraph.IsBridge`: deleting
  the edge disconnects its endpoints).
* **Orientations.** An orientation is a relation `O` on the vertices contained in `G.Adj`, such
  that each edge `uv` is oriented in exactly one direction: `O u v ∨ O v u`, and not both.
* **Diameter at most `d`.** `ReachWithin O d u v` says there is a directed walk of length at most
  `d` from `u` to `v` (length `0` means `u = v`). The orientation has diameter at most `d` when
  this holds for all ordered pairs `u, v`.
* **The minimum.** `m(n, d)` is the least element of the set of `m` such that every bridgeless
  graph on `n` vertices with at least `m` edges has an orientation of diameter at most `d`. The
  conjecture is stated as `IsLeast` of that set at `C(n - d, 2) + n + 2`. (The set is nonempty:
  every `m > C(n, 2)` belongs to it vacuously.)
-/

namespace OMA.S_arxiv_2508_17569

/-- There is a directed walk of length at most `d` from `u` to `v` along the relation `O`. -/
def ReachWithin {V : Type*} (O : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | d + 1, u, v => ReachWithin O d u v ∨ ∃ w, O u w ∧ ReachWithin O d w v

/-- `O` is an orientation of `G`: it uses only edges of `G`, and every edge of `G` gets exactly
one direction. -/
def IsOrientation {V : Type*} (G : SimpleGraph V) (O : V → V → Prop) : Prop :=
  (∀ u v, O u v → G.Adj u v) ∧ (∀ u v, G.Adj u v → O u v ∨ O v u) ∧ (∀ u v, O u v → ¬ O v u)

/-- `G` has an orientation of diameter at most `d`. -/
def HasOrientationOfDiamLE {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ O : V → V → Prop, IsOrientation G O ∧ ∀ u v, ReachWithin O d u v

/-- `G` is bridgeless: connected, and no edge of `G` is a bridge. -/
def IsBridgeless {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e

/-- Every bridgeless graph of order `n` and size at least `m` has an orientation of diameter at
most `d`. -/
def SizeForces (n d m : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], IsBridgeless G →
    m ≤ G.edgeFinset.card → HasOrientationOfDiamLE G d

/-- Conjecture 4 of Boriboon–Kittipassorn: `m(n, d) = C(n - d, 2) + n + 2` for `2 ≤ d ≤ n - 2`. -/
theorem main :
    ∀ n d : ℕ, 2 ≤ d → d ≤ n - 2 →
      IsLeast {m : ℕ | SizeForces n d m} ((n - d).choose 2 + n + 2) := by
  sorry

end OMA.S_arxiv_2508_17569
