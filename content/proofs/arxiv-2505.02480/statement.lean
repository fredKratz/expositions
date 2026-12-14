import Mathlib

/-!
# Strong resolvent convergence for general nonresonant boundary potentials

Vladimir Lotoreichik and Olaf Post, https://arxiv.org/abs/2505.02480v2,
§1.3 following Theorem B.

We use a smooth defining function that is the inward Euclidean distance
in the boundary collar of §2. This gives a smooth Dirichlet core by
multiplying arbitrary smooth functions by the defining function. Indeed,
smooth functions vanishing at the boundary factor by this function
in the collar and by ordinary division in the interior. Smooth Dirichlet
functions form an operator core by smooth Dirichlet regularity, and
each fixed scaled potential is a bounded perturbation. We therefore
describe the operators by the closures of these real graphs.

By Remark 1.2(b), nonresonance is expressed by the solution normalized
to have slope one beyond the potential support. Division by the
half-line coordinate gives a smooth factor since the solution vanishes
at zero. The resolvent at −i acts on real and imaginary coordinates,
so convergence at this point is strong resolvent convergence.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff ENNReal

namespace OMA.S_arxiv_2505_02480

noncomputable section

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

def partialDeriv {d : ℕ} (i : Fin d) (f : Ambient d → ℝ) (x : Ambient d) : ℝ :=
  fderiv ℝ f x (PiLp.single 2 i 1)

def lap {d : ℕ} (f : Ambient d → ℝ) (x : Ambient d) :=
  ∑ i, partialDeriv i (partialDeriv i f) x

def cross {d : ℕ} (u v : Ambient d → ℝ) (x : Ambient d) :=
  ∑ i, partialDeriv i u x * partialDeriv i v x

/-- A bounded smooth domain given by a smooth positive defining function
equal to the inward distance on a boundary collar. -/
structure SmoothDomain (d : ℕ) where
  carrier : Set (Ambient d)
  isOpen : IsOpen carrier
  isConnected : IsConnected carrier
  compactClosure : IsCompact (closure carrier)
  connectedBoundary : IsConnected (frontier carrier)
  depth : Ambient d → ℝ
  smoothDepth : ContDiff ℝ ∞ depth
  positiveDepth : ∀ x ∈ carrier, 0 < depth x
  zeroOnBoundary : ∀ x ∈ frontier carrier, depth x = 0
  collarWidth : ℝ
  positiveWidth : 0 < collarWidth
  collar : ∀ x ∈ carrier,
    min (depth x) (Metric.infDist x (frontier carrier)) < collarWidth →
    depth x = Metric.infDist x (frontier carrier) ∧ cross depth depth x = 1

/-- A smooth compactly supported half-line potential with a normalized
nonresonant solution. The smooth factor records the Dirichlet datum at zero. -/
structure NonresonantPotential where
  potential : ℝ → ℝ
  smooth : ContDiff ℝ ∞ potential
  supportBound : ℝ
  positiveBound : 0 < supportBound
  zeroOutside : ∀ x, supportBound < x → potential x = 0
  solution : ℝ → ℝ
  smoothSolution : ContDiff ℝ ∞ solution
  boundaryFactor : ℝ → ℝ
  smoothFactor : ContDiff ℝ ∞ boundaryFactor
  factor : ∀ x, solution x = x * boundaryFactor x
  equation : ∀ x > 0, deriv (deriv solution) x = potential x * solution x
  offset : ℝ
  affineTail : ∀ x, supportBound < x → solution x = x + offset

def SmoothDomain.measure {d : ℕ} (D : SmoothDomain d) : Measure (Ambient d) :=
  volume.restrict D.carrier

abbrev SmoothDomain.L2 {d : ℕ} (D : SmoothDomain d) := Lp ℝ 2 D.measure

/-- Closed graph of the Dirichlet operator, using its smooth Dirichlet core.
Multiplication by the defining function parametrizes that core. -/
def dirichletGraph {d : ℕ} (D : SmoothDomain d) (V : Ambient d → ℝ) :
    Set (D.L2 × D.L2) :=
  closure { pair | ∃ a : Ambient d → ℝ, ContDiff ℝ ∞ a ∧
    let u := fun x => D.depth x * a x
    ∃ (h₁ : MemLp u 2 D.measure)
      (h₂ : MemLp (fun x => -lap u x + V x * u x) 2 D.measure),
      pair = (h₁.toLp u, h₂.toLp _) }

def scaledPotential {d : ℕ} (D : SmoothDomain d) (V : NonresonantPotential) (ε : ℝ)
    (x : Ambient d) : ℝ :=
  (ε ^ 2)⁻¹ * V.potential (Metric.infDist x (frontier D.carrier) / ε)

/-- The graph of the inverse of (A+i), in real and imaginary coordinates.
The Hilbert norm bound of one implies the stated bound of two for the
supremum norm on the product of the two real (L^2) spaces. -/
structure DirichletResolvent {E : Type*} [NormedAddCommGroup E]
    (G : Set (E × E)) (R : E × E → E × E) : Prop where
  lipschitz : LipschitzWith 2 R
  inGraph (f : E × E) :
    ((R f).1, f.1 + (R f).2) ∈ G ∧ ((R f).2, f.2 - (R f).1) ∈ G
  inverse (a b : E × E) :
    a ∈ G → b ∈ G → R (a.2 - b.1, b.2 + a.1) = (a.1, b.1)


theorem main :
    ∀ (d : ℕ), 2 ≤ d → ∀ (D : SmoothDomain d) (V : NonresonantPotential)
      (R₀ : D.L2 × D.L2 → D.L2 × D.L2) (R : ℝ → D.L2 × D.L2 → D.L2 × D.L2),
      DirichletResolvent (dirichletGraph D 0) R₀ →
      (∀ ε > 0, DirichletResolvent (dirichletGraph D (scaledPotential D V ε)) (R ε)) →
      ∀ f, Tendsto (fun ε => R ε f) (𝓝[>] 0) (𝓝 (R₀ f)) := by sorry

end

end OMA.S_arxiv_2505_02480
