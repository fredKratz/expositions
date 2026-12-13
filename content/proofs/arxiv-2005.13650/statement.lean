import Mathlib

/-!
# Optimal nested pool sizes

Source: https://arxiv.org/html/2005.13650, Conjecture 3.1 and Section 3.1.
A list of integer multipliers builds the nested pool sizes from smallest
to largest, starting at one individual. The empty list tests everybody
individually. The recursion implements the expected cost in (2.14).
The transition equations and optimal intervals are (3.38)–(3.40).
-/

namespace OMA.S_arxiv_2005_13650

open Filter
open scoped Topology

noncomputable def costFrom (p : ℝ) (size : ℕ) : List ℕ → ℝ
  | [] => 1 / (size : ℝ)
  | r :: rest => (1 - (1 - p) ^ (size * r)) / (size : ℝ) +
      costFrom p (size * r) rest

def Optimal (p : ℝ) (strategy : List ℕ) : Prop :=
  (∀ x ∈ strategy, 2 ≤ x) ∧
    ∀ other : List ℕ, (∀ x ∈ other, 2 ≤ x) → costFrom p 1 strategy ≤ costFrom p 1 other

def allThree (k : ℕ) : List ℕ := List.replicate k 3

def outerFour (k : ℕ) : List ℕ := List.replicate (k - 1) 3 ++ [4]

noncomputable def threshold : ℝ := 1 - (3 : ℝ) ^ (-(1 / 3 : ℝ))

theorem main :
    (∀ p : ℝ, threshold ≤ p → p ≤ 1 → Optimal p []) ∧
    ∃ rho lambda : ℕ → ℝ, rho 0 = threshold ∧ Tendsto rho atTop (𝓝 0) ∧
      ∀ k : ℕ,
        0 < rho (k + 1) ∧ rho (k + 1) < lambda (k + 1) ∧ lambda (k + 1) < rho k ∧
        costFrom (lambda (k + 1)) 1 (allThree (k + 1)) =
          costFrom (lambda (k + 1)) 1 (outerFour (k + 1)) ∧
        costFrom (rho (k + 1)) 1 (allThree (k + 2)) =
          costFrom (rho (k + 1)) 1 (outerFour (k + 1)) ∧
        (∀ p : ℝ, lambda (k + 1) ≤ p → p ≤ rho k → Optimal p (allThree (k + 1))) ∧
        (∀ p : ℝ, rho (k + 1) ≤ p → p ≤ lambda (k + 1) →
          Optimal p (outerFour (k + 1))) := by
  sorry

end OMA.S_arxiv_2005_13650
