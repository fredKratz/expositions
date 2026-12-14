import Mathlib

/-!
# No constant c bounds the minimum degree of minimally t-tough graphs by ⌈c t⌉

Source: https://arxiv.org/abs/2505.08131
Credit: @max-otc

Conjecture: there is no fixed constant c such that every minimally t-tough graph has minimum degree at most ⌈c t⌉.
Conventions: graphs are finite simple graphs on Fin n. Toughness is the infimum of |S| / (number of components of G - S) over vertex sets S whose removal leaves at least 2 components.
A graph is minimally tough if it is not complete, has toughness t > 0, and deleting any edge strictly lowers the toughness.
-/

namespace OMA.S_arxiv_2505_08131

/-- Toughness of a graph on `Fin n`: infimum of `|S| / c(G - S)` over `S` such that `G - S` has at least 2 components. -/
noncomputable def toughness {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  sInf {r : ℝ | ∃ S : Finset (Fin n),
    2 ≤ Nat.card (G.induce ((S : Set (Fin n))ᶜ)).ConnectedComponent ∧
    r = (S.card : ℝ) / (Nat.card (G.induce ((S : Set (Fin n))ᶜ)).ConnectedComponent : ℝ)}

/-- `G` is minimally tough: not complete, positive toughness, and removing any edge strictly lowers toughness. -/
def MinTough {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G ≠ ⊤ ∧ 0 < toughness G ∧ ∀ e ∈ G.edgeSet, toughness (G.deleteEdges {e}) < toughness G

theorem main : ¬ ∃ c : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    MinTough G → (G.minDegree : ℤ) ≤ ⌈c * toughness G⌉ := by
  sorry

end OMA.S_arxiv_2505_08131
