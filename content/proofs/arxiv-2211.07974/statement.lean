import Mathlib

/-!
# A note on the maximal operator on weighted Morrey spaces

Source: https://arxiv.org/abs/2211.07974
Credit: @marcusbuffett

The global Samko-type Morrey question in Section 1. We use the (p)-th power
of the Morrey norm and describe boundedness on its unit ball. A nonnegative
function represents the absolute value of a locally integrable function.
The testing bound concerns each averaging operator restricted to its own
cube. The conclusion asks for a single bound on the uncentered maximal
operator for all axis-parallel cubes.
-/
namespace OMA.S_arxiv_2211_07974

open MeasureTheory Set ENNReal
open scoped ENNReal NNReal

def cubes (n : ℕ) : Set (Set (Fin (n + 1) → ℝ)) :=
  {s | ∃ (a : Fin (n + 1) → ℝ) (l : ℝ), 0 < l ∧ s = Icc a (fun i => a i + l)}

def locIntegrable {X : Type*} [MeasurableSpace X] (μ : Measure X) (Q : Set (Set X))
    (f : X → ℝ≥0∞) : Prop :=
  Measurable f ∧ ∀ s ∈ Q, (∫⁻ x in s, f x ∂μ) < ∞

noncomputable def avg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Set X) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x in s, f x ∂μ) / μ s

noncomputable def maximal {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : Set (Set X)) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ s : {s : Set X // s ∈ Q ∧ x ∈ s}, avg μ s.1 f

def energyBound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : Set (Set X)) (p lam : ℝ) (w f : X → ℝ≥0∞) (C : ℝ≥0∞) : Prop :=
  ∀ s ∈ Q, (∫⁻ x in s, (f x) ^ p * w x ∂μ) ≤ C * μ s ^ lam

def testing {X : Type*} [MeasurableSpace X] (μ : Measure X) (Q : Set (Set X))
    (p lam : ℝ) (w : X → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ s ∈ Q, ∀ f,
    locIntegrable μ Q f → (∀ x ∉ s, f x = 0) → energyBound μ Q p lam w f 1 →
    energyBound μ Q p lam w (s.indicator (fun _ => avg μ s f)) C

def bounded {X : Type*} [MeasurableSpace X] (μ : Measure X) (Q : Set (Set X))
    (p lam : ℝ) (w : X → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ f,
    locIntegrable μ Q f → energyBound μ Q p lam w f 1 →
    energyBound μ Q p lam w (maximal μ Q f) C

theorem main :
    ∀ (n : ℕ) (p lam : ℝ) (w : (Fin (n + 1) → ℝ) → ℝ≥0∞),
      1 < p → 0 < lam → lam < 1 → locIntegrable volume (cubes n) w →
      testing volume (cubes n) p lam w → bounded volume (cubes n) p lam w := by
  sorry

end OMA.S_arxiv_2211_07974
