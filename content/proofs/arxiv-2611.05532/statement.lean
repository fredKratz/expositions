import Mathlib

open Filter
open scoped BigOperators Topology

namespace OMA.S_arxiv_2611_05532

private abbrev Grid (d n : ℕ) := Fin d → Fin n
private abbrev Coloring (d n r : ℕ) := Grid d n → Fin r

private def card {d n k r : ℕ} (color : Coloring d n r)
    (start : Grid d (n + 1 - k)) : Coloring d k r :=
  fun offset => color fun i =>
    ⟨(start i).val + (offset i).val, by
      have hstart := (start i).isLt
      have hoffset := (offset i).isLt
      omega⟩

/-- Multiplicity in the deck of oriented card patterns with their positions forgotten. -/
private noncomputable def multiplicity {d n k r : ℕ} (color : Coloring d n r)
    (pattern : Coloring d k r) : ℕ :=
  Nat.card {start : Grid d (n + 1 - k) // card color start = pattern}

private def Identifiable {d n k r : ℕ} (color : Coloring d n r) : Prop :=
  ∀ other : Coloring d n r,
    (∀ pattern : Coloring d k r, multiplicity color pattern = multiplicity other pattern) →
    other = color

private noncomputable def probability (d n k r : ℕ) (p : Fin r → ℝ) : ℝ := by
  classical
  exact ∑ color : Coloring d n r,
    if Identifiable (k := k) color then ∏ vertex : Grid d n, p (color vertex) else 0

private noncomputable def entropy {r : ℕ} (p : Fin r → ℝ) : ℝ :=
  -∑ c : Fin r, p c * Real.log (p c)

/-- The entropy threshold conjectured in the introduction by Gaudio, Guan
and Jin. The inequalities are separated from the proposed threshold by
a fixed multiplicative margin, as in their Theorem 2.1. -/
theorem main :
    ∀ (d r : ℕ), 2 ≤ d → 2 ≤ r →
      ∀ p : Fin r → ℝ, (∀ c, 0 < p c) → (∑ c, p c) = 1 →
      ∀ ε : ℝ, 0 < ε →
        ∀ k : ℕ → ℕ, (∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n) →
          ((∀ᶠ (n : ℕ) in atTop,
              (k n : ℝ) ^ d ≤ (1 - ε) * Real.log ((n : ℝ) ^ d) / entropy p) →
            Tendsto (fun n => probability d n (k n) r p) atTop (𝓝 0)) ∧
          ((∀ᶠ (n : ℕ) in atTop,
              (1 + ε) * Real.log ((n : ℝ) ^ d) / entropy p ≤ (k n : ℝ) ^ d) →
            Tendsto (fun n => probability d n (k n) r p) atTop (𝓝 1)) := by
  sorry

end OMA.S_arxiv_2611_05532
