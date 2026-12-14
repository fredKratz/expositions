import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Median thresholds for polarised random k-SAT

Source: https://arxiv.org/abs/2204.06615 (Joel Larsson Danielsson and Klas Markström),
Section 1.4 and Conjecture 4.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2204_06615

open Filter
open scoped BigOperators Topology

/-- Ordered distinct variable indices and their signs (`true` means an unnegated literal). -/
abbrev Clause (n k : ℕ) := (Fin k ↪ Fin n) × (Fin k → Bool)

/-- The sign law averages over the two values of the fresh fair clause sign.
Given that sign, the individual signs are independent. -/
noncomputable def signMass {k : ℕ} (p : ℝ) (s : Fin k → Bool) : ℝ :=
  ((∏ j : Fin k, if s j then p else 1 - p) +
    (∏ j : Fin k, if s j then 1 - p else p)) / 2

/-- The formula is satisfiable if one assignment satisfies at least one literal per clause. -/
def Satisfiable {n k m : ℕ} (F : Fin m → Clause n k) : Prop :=
  ∃ a : Fin n → Bool, ∀ i : Fin m, ∃ j : Fin k, a ((F i).1 j) = (F i).2 j

/-- The sampling law in §1.4 for `k ≤ n`: uniform variable embeddings and
independent clause draws. The finitely many `n < k` do not affect the limit. -/
noncomputable def satProbability (n k m : ℕ) (p : ℝ) : ℝ := by
  classical
  exact ∑ F : Fin m → Clause n k,
    if Satisfiable F then
      ∏ i : Fin m, signMass p (F i).2 / (Fintype.card (Fin k ↪ Fin n) : ℝ)
    else 0

/-- The least clause count with satisfiability probability at most one half, divided by `n`. -/
noncomputable def medianDensity (n k : ℕ) (p : ℝ) : ℝ :=
  (↑(sInf {m : ℕ | satProbability n k m p ≤ 1 / 2} : ℕ) : ℝ) / (n : ℝ)

theorem main :
    ∀ (k : ℕ) (p : ℝ), 3 ≤ k → 0 ≤ p → p ≤ 1 →
      Tendsto (fun n : ℕ => medianDensity n k p - medianDensity n k (1 / 2))
        atTop (𝓝 0) := by
  sorry

end OMA.S_arxiv_2204_06615
