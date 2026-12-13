import Mathlib

namespace OMA.S_arxiv_1902_00612

private def hasMonochromaticCopy {m n k : ℕ} (H : SimpleGraph (Fin m))
    (color : Sym2 (Fin n) → Fin k) : Prop :=
  ∃ (f : Fin m ↪ Fin n) (c : Fin k),
    ∀ i j, H.Adj i j → color s(f i, f j) = c

private def hasRainbowPath {n k : ℕ} (color : Sym2 (Fin n) → Fin k) : Prop :=
  ∃ f : Fin 5 ↪ Fin n, Function.Injective
    (fun i : Fin 4 => color s(f i.castSucc, f i.succ))

/-- Conjecture 1 of Li, Besse, Magnant, Wang, and Watts
(https://arxiv.org/abs/1902.00612), in the equivalent formulation
with any number of edge colors as in https://arxiv.org/abs/2510.18243.
At the three-color Ramsey threshold for a graph without isolated
vertices, every edge coloring has a monochromatic copy of that graph
or a rainbow path on five vertices. -/
theorem main :
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)), (∀ v, ∃ u, H.Adj v u) →
      ∀ n : ℕ,
        (∀ color : Sym2 (Fin n) → Fin 3, hasMonochromaticCopy H color) ↔
        (∀ k : ℕ, 0 < k → ∀ color : Sym2 (Fin n) → Fin k,
          hasMonochromaticCopy H color ∨ hasRainbowPath color) := by
  sorry

end OMA.S_arxiv_1902_00612
