import Mathlib

/-!
# Incompleteness of Wasserstein distance on Borel probabilities

Source: https://mathoverflow.net/questions/278829

Taras Banakh's comments suggest considering a real-valued measurable
cardinal. We use a well-ordered set with a probability on its power set
for which every bounded initial segment is null.
-/

namespace OMA.S_mo_278829
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section

/-- Transport plans are Borel measures on the metric product. -/
def W {E : Type} [MetricSpace E] [MeasurableSpace E] (μ ν : Measure E) : ℝ≥0∞ :=
  letI : MeasurableSpace (E × E) := borel (E × E)
  ⨅ (π : Measure (E × E)) (_ : π.map Prod.fst = μ) (_ : π.map Prod.snd = ν),
    ∫⁻ z, ENNReal.ofReal (dist z.1 z.2) ∂π

/-- The power-set probability formulation of the large-cardinal condition. -/
def DiffuseExists : Prop :=
  ∃ (A : Type) (_ : MeasurableSpace A) (_ : DiscreteMeasurableSpace A)
    (μ : Measure A), IsProbabilityMeasure μ ∧ ∀ a, μ {a} = 0

/-- Failure of sequential completeness, allowing infinite transport cost
between arbitrary probabilities when the base metric is unbounded. -/
def Fails (E : Type) [MetricSpace E] [MeasurableSpace E] : Prop :=
    ∃ μ : ℕ → Measure E, (∀ n, IsProbabilityMeasure (μ n)) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, W (μ m) (μ n) < ε) ∧
      ¬ ∃ ν : Measure E, IsProbabilityMeasure ν ∧
        Tendsto (fun n => W (μ n) ν) atTop (𝓝 0)


/-- Uniform Cauchy estimates on the 1-Lipschitz tests, with no probability
matching even their pointwise limiting expectations. -/
def DualFails (E : Type) [MetricSpace E] [MeasurableSpace E] : Prop :=
  ∃ μ : ℕ → Measure E, (∀ n, IsProbabilityMeasure (μ n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ f : E → ℝ,
      (∀ x y, |f x - f y| ≤ dist x y) →
      |(∫ x, f x ∂μ m) - ∫ x, f x ∂μ n| < ε) ∧
    ¬ ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ∀ f : E → ℝ,
      (∀ x y, |f x - f y| ≤ dist x y) →
      Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν))

/-- A bounded complete space with a Wasserstein Cauchy sequence of Borel
probabilities admitting no Borel probability limit. -/
def ExampleExists : Prop :=
  ∃ (E : Type) (_ : MetricSpace E) (_ : MeasurableSpace E) (_ : BorelSpace E),
    CompleteSpace E ∧ DiscreteTopology E ∧ ¬ TopologicalSpace.SeparableSpace E ∧
    (∀ x y : E, dist x y ≤ 1) ∧
    DualFails E ∧ Fails E

def AnyExample : Prop :=
  ∃ (E : Type) (_ : MetricSpace E) (_ : MeasurableSpace E) (_ : BorelSpace E),
    CompleteSpace E ∧ Fails E

/-- An example exists exactly when a probability on a power set can vanish
on every singleton. In that case there is even a bounded, topologically
discrete example. -/
theorem main : (AnyExample ↔ DiffuseExists) ∧ (DiffuseExists → ExampleExists) := by sorry

end
end OMA.S_mo_278829
