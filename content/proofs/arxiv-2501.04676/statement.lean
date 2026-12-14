import Mathlib

/-!
# The USPP conjecture

Álvaro Castañeda, Claudio A. Gallegos, and Néstor Jara,
*Discrete μ-dichotomy spectrum: beyond uniformity and new insights*,
Conjecture 2.15, https://arxiv.org/abs/2501.04676.
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2501_04676

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The transition operators of (1.1), written as an evolution family.
The one-step matrix is `Φ (n + 1) n`, and the cocycle identities give its inverse. -/
def IsEvolution (Φ : ℤ → ℤ → E →L[ℝ] E) : Prop :=
  (∀ n, Φ n n = 1) ∧ ∀ k m n, Φ k m * Φ m n = Φ k n

/-- Discrete growth rate, Definition 2.1. -/
def IsGrowth (μ : ℤ → ℝ) : Prop :=
  (∀ n, 0 < μ n) ∧ Monotone μ ∧ μ 0 = 1 ∧
    Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0)

/-- Slow nonuniform μ-dichotomy with projector `P`, Definition 2.2. -/
def SlowDichotomy (μ : ℤ → ℝ) (Φ : ℤ → ℤ → E →L[ℝ] E)
    (P : ℤ → E →L[ℝ] E) : Prop :=
  (∀ n, P n * P n = P n) ∧
  (∀ k n, Φ k n * P n = P k * Φ k n) ∧
  ∃ K α β θ ν : ℝ, 1 ≤ K ∧ α < 0 ∧ 0 < β ∧ 0 ≤ θ ∧ 0 ≤ ν ∧
    (∀ k n, n ≤ k →
      ‖Φ k n * P n‖ ≤ K * (μ k / μ n) ^ α * (μ n) ^ ((n.sign : ℝ) * θ)) ∧
    (∀ k n, k ≤ n →
      ‖Φ k n * (1 - P n)‖ ≤ K * (μ k / μ n) ^ β * (μ n) ^ ((n.sign : ℝ) * ν))

/-- Every complete bounded trajectory is zero, Definition 2.7(i).
The vector `v` is its initial value at time zero. -/
def USP (Φ : ℤ → ℤ → E →L[ℝ] E) : Prop :=
  ∀ v, (∃ C : ℝ, ∀ k, ‖Φ k 0 v‖ ≤ C) → v = 0

/-- At most one projector admits a dichotomy, Definition 2.7(ii).
In the slow setting this includes the uniform and nonuniform projectors. -/
def UPP (μ : ℤ → ℝ) (Φ : ℤ → ℤ → E →L[ℝ] E) : Prop :=
  ∀ P Q, SlowDichotomy μ Φ P → SlowDichotomy μ Φ Q → P = Q

def Stable (Φ : ℤ → ℤ → E →L[ℝ] E) (n : ℤ) : Set E :=
  {v | ∃ C : ℝ, ∀ k, n ≤ k → ‖Φ k n v‖ ≤ C}

def Unstable (Φ : ℤ → ℤ → E →L[ℝ] E) (n : ℤ) : Set E :=
  {v | ∃ C : ℝ, ∀ k, k ≤ n → ‖Φ k n v‖ ≤ C}

/-- Conjecture 2.15. The finite-dimensional real phase space is expressed without
choosing coordinates. All norms on it give the same boundedness and dichotomy properties. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (μ : ℤ → ℝ) (Φ : ℤ → ℤ → E →L[ℝ] E),
      IsGrowth μ → IsEvolution Φ → (∃ P, SlowDichotomy μ Φ P) →
      (USP Φ ↔ UPP μ Φ) ∧
      (USP Φ → UPP μ Φ → ∀ P, SlowDichotomy μ Φ P → ∀ n,
        Set.range (P n) = Stable Φ n ∧ {v | P n v = 0} = Unstable Φ n) := by
  sorry

end OMA.S_arxiv_2501_04676
