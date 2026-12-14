import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.MinMax
import Mathlib.Data.Fintype.Fin
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The sparse multi-graph partial-alignment threshold

Source: https://arxiv.org/abs/2502.17142, Vassaux and Massoulié, Conjecture 1.
The model is the correlated Erdős–Rényi law, with a common Bernoulli
master edge and independent thinning in each graph. The first graph's
labels are fixed. Overlap requires simultaneous agreement in every other
graph, as in (3). This is an existence statement, without a running-time
requirement on the estimator.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2502_17142

open Filter
open scoped BigOperators Topology Classical

noncomputable section

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev Alignment (n q : ℕ) := Fin q → Equiv.Perm (Fin n)
abbrev EdgePatterns (n q : ℕ) := Edge n → Fin (q + 1) → Bool
abbrev Observation (n q : ℕ) := Fin (q + 1) → Edge n → Bool

def edgeImage {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨(min (σ e.val.1) (σ e.val.2), max (σ e.val.1) (σ e.val.2)),
    min_lt_max.mpr (σ.injective.ne e.property.ne)⟩

def observed {n q : ℕ} (π : Alignment n q)
    (z : EdgePatterns n q) : Observation n q :=
  Fin.cases (fun e => z e 0) (fun j e => z (edgeImage (π j).symm e) j.succ)

/-- Integrate out the common master edge. The truncation deals only with
small n at which intensity/n would exceed one. -/
def patternMass {q : ℕ} (n : ℕ) (intensity s : ℝ) (x : Fin (q + 1) → Bool) : ℝ :=
  let a := min 1 (intensity / (n : ℝ))
  (if ∀ j, x j = false then 1 - a else 0) +
    a * ∏ j : Fin (q + 1), if x j then s else 1 - s

def overlap {n q : ℕ} (π ρ : Alignment n q) : ℝ :=
  (∑ i : Fin n, if ∀ j : Fin q, π j i = ρ j i then (1 : ℝ) else 0) / (n : ℝ)

def success {n q : ℕ} (intensity s ε : ℝ)
    (estimate : Observation n q → Alignment n q) : ℝ :=
  (∑ π : Alignment n q, ∑ z : EdgePatterns n q,
    if ε < overlap (estimate (observed π z)) π then
      ∏ e : Edge n, patternMass n intensity s (z e)
    else 0) / (Fintype.card (Alignment n q) : ℝ)

theorem main :
    ∀ (q : ℕ) (intensity s : ℝ), 1 ≤ q → 0 < intensity → 0 < s → s < 1 →
      1 < intensity * s * (1 - (1 - s) ^ q) →
      ∃ ε : ℝ, 0 < ε ∧
        ∃ estimate : (n : ℕ) → Observation n q → Alignment n q,
          Tendsto (fun n => success intensity s ε (estimate n)) atTop (𝓝 1) := by
  sorry

end

end OMA.S_arxiv_2502_17142
