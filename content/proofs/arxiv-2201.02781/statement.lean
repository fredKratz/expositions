import Mathlib

/-!
# Neighbor full sum distinguishing total coloring conjecture (fgndi_Σ(G) ≤ 3)

Source: https://arxiv.org/abs/2201.02781
Credit: @max-otc

Conjecture: every connected (simple) graph G of order at least three has a non-proper total
coloring f of vertices and edges with colors in {1,2,3} such that the weights
φ(x) = f(x) + (sum of f over edges at x) + (sum of f(y) over neighbors y of x)
differ on the two ends of every edge. This is fgndi_Σ(G) ≤ 3, since colorings with fewer colors
are also colorings with {1,2,3}.
Conventions: vertices are Fin n, edge colors are a function on Sym2 only used on edges of G.
-/

namespace OMA.S_arxiv_2201_02781

open Classical in
/-- The weight φ(x) of a vertex under vertex coloring `fv` and edge coloring `fe`. -/
noncomputable def phi {n : ℕ} (G : SimpleGraph (Fin n)) (fv : Fin n → ℕ)
    (fe : Sym2 (Fin n) → ℕ) (x : Fin n) : ℕ :=
  fv x + ∑ y ∈ Finset.univ.filter (fun y => G.Adj x y), (fe s(x, y) + fv y)

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 3 ≤ n →
    ∃ (fv : Fin n → ℕ) (fe : Sym2 (Fin n) → ℕ),
      (∀ v, fv v ∈ Finset.Icc 1 3) ∧
      (∀ x y, G.Adj x y → fe s(x, y) ∈ Finset.Icc 1 3) ∧
      (∀ x y, G.Adj x y → phi G fv fe x ≠ phi G fv fe y) := by
  sorry

end OMA.S_arxiv_2201_02781
