import Mathlib

/-!
# Visible lattice points in a twisted Pólya walk

Source: https://arxiv.org/html/2307.16583, Definition 1.4 and Conjecture 1.5.
A path records the coordinate increment at each step. The law is specified
by the product of the conditional step probabilities on each finite prefix.
Visibility from the origin is tested by the gcd of the coordinates.
-/

namespace OMA.S_arxiv_2307_16583

open Filter MeasureTheory
open scoped BigOperators

abbrev Point (k : ℕ) := Fin k → ℕ
abbrev Path (k : ℕ) := ℕ → Fin k
abbrev Twist (k : ℕ) := Fin k → Fin k → ℝ

noncomputable def transition {k : ℕ} (γ : Twist k) (q : Point k) (direction : Fin k) : ℝ :=
  (∑ j, γ direction j * (q j : ℝ)) / (∑ j, (q j : ℝ))

def HasWalkLaw {k : ℕ} (γ : Twist k) (q : Point k) (μ : Measure (Path k)) : Prop :=
  ∀ n : ℕ, ∀ steps : Fin n → Fin k,
    μ {path | ∀ i : Fin n, path i.val = steps i} = ENNReal.ofReal
      (∏ i : Fin n, transition γ
        (fun j => q j + (Finset.univ.filter (fun h : Fin n => h < i ∧ steps h = j)).card)
        (steps i))

def position {k : ℕ} (q : Point k) (path : Path k) (n : ℕ) : Point k :=
  fun j => q j + ((Finset.range n).filter (fun i => path i = j)).card

noncomputable def visibleFraction {k : ℕ} (q : Point k) (path : Path k) (n : ℕ) : ℝ :=
  (((Finset.range n).filter (fun i => Finset.univ.gcd (position q path (i + 1)) = 1)).card : ℝ) / n

theorem main :
    ∀ (k : ℕ), 2 ≤ k → ∀ (γ : Twist k) (q : Point k),
      (∀ j, 0 < q j) → (∀ i j, γ i j ∈ Set.Icc 0 1) →
      (∀ i, ∃ j, 0 < γ i j) → (∀ j, ∑ i, γ i j = 1) →
      ∀ μ : Measure (Path k), IsProbabilityMeasure μ → HasWalkLaw γ q μ →
        ∀ᵐ path ∂μ, Tendsto (visibleFraction q path) atTop
          (nhds ((riemannZeta (k : ℂ))⁻¹).re) := by
  sorry

end OMA.S_arxiv_2307_16583
