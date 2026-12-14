import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Half-spaces maximize the Wasserstein separation of an equal Gaussian split

Source — https://mathoverflow.net/questions/288563

The cost is the squared 2-Wasserstein distance, expressed as the infimum
of the squared Euclidean transportation cost over all couplings. A point
in the reference half-space has nonpositive first coordinate. Rotational
symmetry identifies the costs of all Gaussian half-spaces of mass one half.
The second assertion includes the question's proposed generalization to
any two probability measures whose average is standard Gaussian.
-/

namespace OMA.S_mo_288563

open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

noncomputable def transportCost {n : ℕ} (μ ν : Measure (Space n)) : ℝ≥0∞ :=
  sInf {c | ∃ π : Measure (Space n × Space n),
    π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
      c = ∫⁻ z, edist z.1 z.2 ^ 2 ∂π}

noncomputable def splitCost {n : ℕ} (A : Set (Space n)) : ℝ≥0∞ :=
  let γ := stdGaussian (Space n)
  transportCost ((2 : ℝ≥0∞) • γ.restrict A) ((2 : ℝ≥0∞) • γ.restrict Aᶜ)

def halfSpace (n : ℕ) : Set (Space n) := {x | x 0 ≤ 0}

theorem main :
    (∀ (n : ℕ) (A : Set (Space n)), MeasurableSet A →
      stdGaussian (Space n) A = 1 / 2 → splitCost A ≤ splitCost (halfSpace n)) ∧
    (∀ (n : ℕ) (μ ν : Measure (Space n)),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ + ν = (2 : ℝ≥0∞) • stdGaussian (Space n) →
      transportCost μ ν ≤ splitCost (halfSpace n)) := by
  sorry

end OMA.S_mo_288563
