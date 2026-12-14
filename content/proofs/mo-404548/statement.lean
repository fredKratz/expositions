import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Defs

/-!
# Walsh–Lebesgue type theorem in Euclidean space for higher-order polyharmonic functions

Source: https://mathoverflow.net/questions/404548

This is the explicitly stated global density question. For every order (m>1), take a bounded
connected open subset of `EuclideanSpace ℝ (Fin (2 * m))` with smooth boundary and a real-valued
function continuous on its closure and satisfying `Δ^m ψ = 0` in the domain. The boundary
condition uses local smooth defining functions with nonzero differential. Functions on the
domain and its closure are represented by ambient functions, with the relevant regularity and
equation imposed on the indicated sets. The approximation is by globally defined polyharmonic
functions, on the entire zero set in the closure, with one uniform error bound.
-/

open Set Filter Topology
open scoped Laplacian ContDiff

namespace OMA.S_mo_404548

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin (2 * m))

/-- The boundary is locally the regular zero level of a smooth defining function for the domain. -/
def SmoothBoundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Set E) : Prop :=
  ∀ x ∈ frontier s, ∃ (U : Set E) (g : E → ℝ), IsOpen U ∧ x ∈ U ∧
    ContDiffOn ℝ ∞ g U ∧ g x = 0 ∧ fderiv ℝ g x ≠ 0 ∧
    s =ᶠ[𝓝 x] {y | g y < 0}

/-- Classical solutions of the iterated Laplace equation on an open set. -/
def PolyharmonicOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (m : ℕ) (s : Set E) (f : E → ℝ) : Prop :=
  ContDiffOn ℝ (↑(2 * m) : WithTop ℕ∞) f s ∧
    ∀ x ∈ s, ((fun u : E → ℝ ↦ Δ u)^[m] f) x = 0

/-- The zero set in the closure of the domain. -/
def ZeroSet {E : Type*} [TopologicalSpace E] (s : Set E) (f : E → ℝ) : Set E :=
  {x ∈ closure s | f x = 0}

theorem main :
    ∀ (m : ℕ), 1 < m →
    ∀ (Ω : Set (Space m)), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      SmoothBoundary Ω →
    ∀ (ψ : Space m → ℝ), ContinuousOn ψ (closure Ω) → PolyharmonicOn m Ω ψ →
    ∀ (g : C(ZeroSet Ω ψ, ℝ)) (ε : ℝ), 0 < ε →
      ∃ u : Space m → ℝ, PolyharmonicOn m univ u ∧
        ∀ x : ZeroSet Ω ψ, |u x - g x| < ε := by sorry

end OMA.S_mo_404548
