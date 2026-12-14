import Mathlib

/-!
# The optimal monochromatic vertex fraction in complete bipartite graphs

Source: https://arxiv.org/html/2410.19076, Definition 6 and Conjectures 3–4.
The two distributions record the fractions of rows and columns with each
set of colors. The objective bounds the combined fraction touched by any
one color. The least feasible objective is the paper's g*(r).
-/

namespace OMA.S_arxiv_2410_19076

open scoped BigOperators

abbrev ColorDistribution (r : ℕ) := Finset (Fin r) → ℝ

def colorFraction {r : ℕ} (a : ColorDistribution r) (i : Fin r) : ℝ :=
  ∑ R : Finset (Fin r), if i ∈ R then a R else 0

def Feasible (r : ℕ) (m : ℝ) : Prop :=
  ∃ a b : ColorDistribution r,
    (∀ R, a R ∈ Set.Icc 0 1 ∧ b R ∈ Set.Icc 0 1) ∧
    (∑ R, a R) = 1 ∧ (∑ R, b R) = 1 ∧
    (∀ R S, Disjoint R S → a R = 0 ∨ b S = 0) ∧
    ∀ i, colorFraction a i + colorFraction b i ≤ m

theorem main :
    ∀ (r t : ℕ), 0 < r → 0 < t →
      let x : ℝ := t
      let y : ℝ := r
      (t ^ 2 ≤ r → r ≤ t * (t + 1) →
        IsLeast {m | Feasible r m}
          (2 / x + 1 / (x + 1) + y / (x * (x + 1)) - y / x ^ 2)) ∧
      (t * (t + 1) ≤ r → r ≤ (t + 1) ^ 2 →
        IsLeast {m | Feasible r m}
          (2 / (x + 1) + 1 / x + y / (x + 1) ^ 2 - y / (x * (x + 1)))) := by
  sorry

end OMA.S_arxiv_2410_19076
