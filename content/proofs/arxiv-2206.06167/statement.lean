import Mathlib

open Set Filter Metric
open scoped Topology NNReal

/-!
# Output-Lagrange stability for time-delay systems

Source: https://arxiv.org/abs/2206.06167, Conjecture 9 in Section 8.9.

This is the finite-delay, three-real-coordinate instance with output equal to the
third coordinate. The vector field ignores the external input. In this case
(104) and (108) reduce to output-Lagrange stability and convergence of every
output to zero. In (103) the gain vanishes at zero input. Refuting this instance
therefore refutes the conjecture.
-/

namespace OMA.S_arxiv_2206_06167

noncomputable section

abbrev History := Set.Icc (-3 : ℝ) 0

abbrev State := ℝ × ℝ × ℝ
abbrev Past := C(History, State)
abbrev Path := C(ℝ, State)
abbrev Field := Past → State

def start : History := ⟨0, by norm_num⟩

def historyAt (u : Path) (t : ℝ) : Past :=
  ⟨fun s => u (t + s), u.continuous.comp (by fun_prop)⟩

def Solves (f : Field) (φ : Past) (u : Path) : Prop :=
  (∀ s : History, u s = φ s) ∧ ∀ t ≥ 0,
    HasDerivWithinAt (fun s => u s) (f (historyAt u t)) (Ici t) t

def ForwardComplete (f : Field) : Prop := ∀ φ : Past, ∃ u : Path, Solves f φ u

def LipschitzOnBounded (f : Field) : Prop :=
  ∀ R : ℝ≥0, ∃ K : ℝ≥0, LipschitzOnWith K f (closedBall (0 : Past) R)

def output (u : Path) (t : ℝ) : ℝ := (u t).2.2

def OLS (f : Field) : Prop :=
  ∃ σ : ℝ → ℝ, ContinuousOn σ (Ici 0) ∧ StrictMonoOn σ (Ici 0) ∧ σ 0 = 0 ∧
    Tendsto σ atTop atTop ∧ ∀ φ u, Solves f φ u → ∀ t ≥ 0,
      |output u t| ≤ σ |(φ start).2.2|

def OAG (f : Field) : Prop :=
  ∀ φ u, Solves f φ u → Tendsto (output u) atTop (𝓝 0)

def IOS (f : Field) : Prop :=
  ∃ β : ℝ → ℝ → ℝ,
    (∀ t ≥ 0, ContinuousOn (β · t) (Ici 0) ∧ StrictMonoOn (β · t) (Ici 0) ∧ β 0 t = 0) ∧
    (∀ r ≥ 0, AntitoneOn (β r) (Ici 0) ∧ Tendsto (β r) atTop (𝓝 0)) ∧
    ∀ φ u, Solves f φ u → ∀ t ≥ 0, |output u t| ≤ β ‖φ‖ t

theorem main : ∀ f : Field, f 0 = 0 → LipschitzOnBounded f → ForwardComplete f →
    OLS f → OAG f → OLS f ∧ IOS f := by sorry

end

end OMA.S_arxiv_2206_06167
