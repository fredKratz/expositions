import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Triangle density fluctuations in the edge-triangle model

Source: https://arxiv.org/abs/2404.10106, Magnanini and Passuello, §6.1,
Conjectures 6.1–6.3. The Gibbs weight is for the actual triangle count as
in (2.7), not its mean-field approximation. All laws are specified by
bounded continuous tests.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2404_10106

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology BoundedContinuousFunction Classical ENNReal NNReal

noncomputable section

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

def edges {n : ℕ} (G : Graph n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then 1 else 0

def triangles {n : ℕ} (G : Graph n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    if i < j ∧ j < k ∧ G.Adj i j ∧ G.Adj i k ∧ G.Adj j k then 1 else 0

def weight {n : ℕ} (α h : ℝ) (G : Graph n) : ℝ :=
  Real.exp (α / (n : ℝ) * triangles G + h * edges G)

def expectation {n : ℕ} (α h : ℝ) (f : Graph n → ℝ) : ℝ :=
  (∑ G : Graph n, weight α h G * f G) / (∑ G : Graph n, weight α h G)

def triangleDensity {n : ℕ} (G : Graph n) : ℝ :=
  6 * triangles G / (n : ℝ) ^ 3

def freeEnergy (α h u : ℝ) : ℝ :=
  α * u ^ 3 / 6 + h * u / 2 -
    (u * Real.log u + (1 - u) * Real.log (1 - u)) / 2

def Maximizes (α h u : ℝ) : Prop :=
  u ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ v ∈ Set.Icc (0 : ℝ) 1, freeEnergy α h v ≤ freeEnergy α h u

def stability (α u : ℝ) : ℝ := 1 - 2 * α * u ^ 2 * (1 - u)

def mass (α u : ℝ) : ℝ := 1 / Real.sqrt (stability α u)

def normalVariance (α u : ℝ) : ℝ := 3 * u ^ 5 * (1 - u) / stability α u

def criticalAlpha : ℝ := 27 / 8

def criticalField : ℝ := Real.log 2 - 3 / 2

def centered {n : ℕ} (α h : ℝ) (G : Graph n) : ℝ :=
  triangleDensity G - expectation (n := n) α h triangleDensity

def criticalKernel (y : ℝ) : ℝ := Real.exp (-((3 : ℝ)^8 / 2^14) * y^4)

def LawLimit (α h : ℝ) (X : (n : ℕ) → Graph n → ℝ) (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ →ᵇ ℝ,
    Tendsto (fun n : ℕ => expectation α h (fun G => f (X n G))) atTop
      (𝓝 (∫ y, f y ∂μ))

theorem main :
    (∀ α h u₁ u₂ : ℝ, -2 < α → u₁ < u₂ →
      (∀ u, Maximizes α h u ↔ u = u₁ ∨ u = u₂) →
      ∀ f : ℝ →ᵇ ℝ,
        Tendsto (fun n : ℕ => expectation α h (fun G : Graph n => f (triangleDensity G)))
          atTop (𝓝 ((mass α u₁ * f (u₁ ^ 3) + mass α u₂ * f (u₂ ^ 3)) /
            (mass α u₁ + mass α u₂)))) ∧
    (∀ α h u₀ : ℝ, -2 < α → (α, h) ≠ (criticalAlpha, criticalField) →
      (∀ u, Maximizes α h u ↔ u = u₀) →
      LawLimit α h (fun n G => (n : ℝ) / Real.sqrt 6 * centered α h G)
        (gaussianReal 0 (normalVariance α u₀).toNNReal)) ∧
    (∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun n : ℕ => expectation criticalAlpha criticalField
        (fun G : Graph n =>
          f (Real.sqrt (n : ℝ) * centered criticalAlpha criticalField G)))
        atTop (𝓝 ((∫ y : ℝ, f y * criticalKernel y) / (∫ y : ℝ, criticalKernel y)))) := by
  sorry

end

end OMA.S_arxiv_2404_10106
