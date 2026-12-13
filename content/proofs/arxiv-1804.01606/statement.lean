import Mathlib

open Filter
open scoped BigOperators Topology

namespace OMA.S_arxiv_1804_01606

private abbrev Family (n : ℕ) := Finset (Finset (Fin n))

private def below {n : ℕ} (F : Family n) (A : Finset (Fin n)) : Family n :=
  F.filter fun B => B ⊂ A

private def above {n : ℕ} (F : Family n) (A : Finset (Fin n)) : Family n :=
  F.filter fun B => A ⊂ B

/-- The copies are weak poset copies, so the lower or upper leaves
may themselves be comparable. -/
private def Avoids {n : ℕ} (F : Family n) (k l : ℕ) : Prop :=
  ∀ A ∈ F, (below F A).card < k ∧ (above F A).card < l

private def wedgeCount {n : ℕ} (F : Family n) (s : ℕ) : ℕ :=
  ∑ A ∈ F, ((below F A).card).choose s

private noncomputable def extremalCount (n k l s : ℕ) : ℕ :=
  sSup {v : ℕ | ∃ F : Family n, Avoids F k l ∧ wedgeCount F s = v}

/-- Conjecture 1.9 of Gerbner, Methuku, Nagy, Patkós and Vizer.
The containment-pair case in the abstract is obtained by taking s = 1. -/
theorem main :
    ∀ k l s : ℕ, 0 < l → 0 < s → s ≤ k - 1 →
      Tendsto (fun n : ℕ =>
        (extremalCount n k l s : ℝ) / (n.choose (n / 2) : ℝ)) atTop
        (𝓝 (((k - 1).choose s : ℝ) * (↑(l - 1) : ℝ) / (↑(k + l - 2) : ℝ))) := by
  sorry

end OMA.S_arxiv_1804_01606
