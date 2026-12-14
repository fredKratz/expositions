import Mathlib

open Filter

namespace OMA.S_arxiv_2503_20550

/-- Vertices are placements of labelled pebbles. An edge moves one pebble.
Injectivity of the resulting placement ensures that its destination was blank. -/
private def moveGraph {N : ℕ} (G : SimpleGraph (Fin N)) (n : ℕ) :
    SimpleGraph (Fin n ↪ Fin N) :=
  SimpleGraph.fromRel fun f g =>
    ∃ p, G.Adj (f p) (g p) ∧ ∀ q ≠ p, f q = g q

/-- Each cycle edge indexes an induced block with its two endpoints. Every
other vertex is assigned to one block, and every board edge lies in a block. -/
private def HasAmalgamation {N : ℕ} (G : SimpleGraph (Fin N)) (K : ℕ) : Prop :=
  ∃ (r : ℕ) (cycle : Fin (r + 3) ↪ Fin N) (attach : Fin N → Fin (r + 3)),
    N ≤ r + 3 + K ∧
    let block : Fin (r + 3) → Set (Fin N) := fun i =>
      {v | v = cycle i ∨ v = cycle (i + 1) ∨ (v ∉ Set.range cycle ∧ attach v = i)}
    (∀ v w, G.Adj v w → ∃ i, v ∈ block i ∧ w ∈ block i) ∧
    ∀ i,
      (G.induce (block i)).Connected ∧
      (G.Adj (cycle i) (cycle (i + 1)) ∨
        (2 ≤ (block i ∩ G.neighborSet (cycle i)).ncard ∧
         2 ≤ (block i ∩ G.neighborSet (cycle (i + 1))).ncard))

/-- Nakamigawa and Sakuma, arXiv:2503.20550v10, Conjecture 2.
The size function permits families indexed by an unbounded subsequence of
board sizes. For a feasible puzzle, the diameter of its move graph is the
worst-case length of a shortest solution. -/
theorem main :
    ∀ (N n : ℕ → ℕ) (G : (k : ℕ) → SimpleGraph (Fin (N k))),
      Tendsto N atTop atTop →
      (∀ᶠ k in atTop,
        n k + 2 ≤ N k ∧ (G k).Connected ∧
        ¬ Nonempty (G k ≃g SimpleGraph.cycleGraph (N k)) ∧
        (moveGraph (G k) (n k)).Connected) →
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᶠ k in atTop,
          c * (N k : ℝ) ^ 3 ≤ ((moveGraph (G k) (n k)).diam : ℝ) ∧
          ((moveGraph (G k) (n k)).diam : ℝ) ≤ C * (N k : ℝ) ^ 3) →
      ∃ K : ℕ, ∀ᶠ k in atTop, HasAmalgamation (G k) K := by
  sorry

end OMA.S_arxiv_2503_20550
