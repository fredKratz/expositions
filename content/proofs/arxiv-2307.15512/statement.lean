import Mathlib

namespace OMA.S_arxiv_2307_15512

private def shadow {V : Type} (H : Set (Finset V)) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e ∈ H, u ∈ e ∧ v ∈ e

private def legalMove {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

private def occupied {V : Type} {m : ℕ} (cops : Fin m → V) (v : V) : Prop :=
  v ∈ Set.range cops

/-- The cops move first from the given position. The argument `rounds`
bounds the number of rounds before capture. -/
private def canForceCapture {V : Type} (G : SimpleGraph V) {m : ℕ} :
    ℕ → (Fin m → V) → V → Prop
  | 0, cops, robber => occupied cops robber
  | rounds + 1, cops, robber =>
      occupied cops robber ∨
        ∃ next : Fin m → V, (∀ i, legalMove G (cops i) (next i)) ∧
          (occupied next robber ∨
            ∀ v, legalMove G robber v → canForceCapture G rounds next v)

private noncomputable def copNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {m | ∃ cops : Fin m → V, ∀ robber : V,
    ∃ rounds, canForceCapture G rounds cops robber}

/-- Erde, Kang, Lehner, Mohar and Schmid, arXiv:2307.15512, Conjecture 1.4
(https://arxiv.org/html/2307.15512).
The cop number of a connected `k`-uniform hypergraph on `n` vertices
is bounded by a universal constant times `sqrt (n / k)`. The game is
played on the graph obtained by making each hyperedge a clique, as in
Section 1.1. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n k : ℕ), 2 ≤ k → k ≤ n →
        ∀ H : Set (Finset (Fin n)), (∀ e ∈ H, e.card = k) → (shadow H).Connected →
          (copNumber (shadow H) : ℝ) ≤ C * Real.sqrt ((n : ℝ) / k) := by
  sorry

end OMA.S_arxiv_2307_15512
