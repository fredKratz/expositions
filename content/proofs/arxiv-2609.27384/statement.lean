import Mathlib

/-!
Conjecture 4.9, the scale half of the sharpened dichotomy. A row of K is
its finite subprobability measure. The missing mass is the atom at infinity,
so equality of finite observations is equality of the compactified laws.
Under (C-a) the known edge identifies the kernel within a fiber. Quantifying
over single known kernels is equivalent to quantifying over candidate families:
singleton families are allowed, and fiberwise implications apply to each
member of any family.

A1 gives a unique positive leading coefficient for the density germ. We
select it on the restriction to [0,τ], which has the same germ at zero.
The other component of the estimand is the mass of this interval.

Source: https://arxiv.org/abs/2609.27384
Credit: @marcusbuffett
-/
namespace OMA.S_arxiv_2609_27384
open MeasureTheory Set Filter Topology
open scoped ENNReal

abbrev Row := ℝ → Measure ℝ

structure Constants where
  β : ℝ
  b : ℝ
  lo : ℝ
  hi : ℝ
  floor : ℝ
  edgeRadius : ℝ
  escapeRadius : ℝ
  τ : ℝ
  valid : 0 ≤ β ∧ 0 ≤ b ∧ 0 < lo ∧ lo ≤ hi ∧ 0 < τ ∧ τ < edgeRadius ∧
    edgeRadius ≤ floor ∧ 0 < escapeRadius ∧ escapeRadius ≤ floor

def prior (M : ℝ) (F : Measure ℝ) : Prop :=
  IsProbabilityMeasure F ∧ ∀ᵐ s ∂F, s ∈ Icc 0 M

def atEdge (K : Row) (e : ℝ → ℝ) : Prop :=
  ∀ s ≥ 0, K s (Iio (e s)) = 0 ∧ ∀ y > e s, 0 < K s (Iio y)

def candidate (K : Row) (e : ℝ → ℝ) : Prop :=
  Measurable K ∧ (∀ s ≥ 0, K s univ ≤ 1 ∧ K s (Iio 0) = 0) ∧
  atEdge K e ∧ StrictMonoOn e (Ici 0)

def densityGerm (F : Measure ℝ) (α L r : ℝ) : Prop :=
  0 ≤ α ∧ 0 < L ∧ 0 < r ∧ ∃ f : ℝ → ℝ, Measurable f ∧ (∀ s ∈ Ioo 0 r, 0 ≤ f s) ∧
    F.restrict (Ioo 0 r) = (volume.withDensity (fun s => ENNReal.ofReal (f s))).restrict (Ioo 0 r) ∧
    Tendsto (fun s => f s / s^α) (𝓝[>] 0) (𝓝 L)

noncomputable def scale (F : Measure ℝ) : ℝ := sInf {L | ∃ α r, densityGerm F α L r}

def regular (c : Constants) (K : Row) (e : ℝ → ℝ) (F : Measure ℝ) : Prop :=
  F {0} = 0 ∧ (∃ α L r, c.floor ≤ r ∧ densityGerm F α L r) ∧
  ∃ u : ℝ → ℝ,
    (∀ s ≥ 0, K s (Ioi (u s)) = 0 ∧ (∀ y < u s, 0 < K s (Ioi y)) ∧
      |(u s + e s)/2 - s| ≤ c.b) ∧
    (∃ s ≥ 0, (u s + e s)/2 ≠ s) ∧
    (∀ s ∈ Icc 0 c.escapeRadius, K s univ = 1) ∧
    Tendsto (fun s => (u s-e s)/s) (𝓝[>] 0) atTop ∧
    (¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ᵐ s ∂F, K s = μ.map (fun z => s+z)) ∧
    (∀ x ∈ Icc 0 c.edgeRadius, ∀ y ∈ Icc x c.edgeRadius,
      c.lo*(y-x) ≤ e y-e x ∧ e y-e x ≤ c.hi*(y-x)) ∧
    ∃ h : ℝ → ℝ, (∀ s ∈ Ioc 0 c.edgeRadius, 0 < h s) ∧
      (∃ l u' d : ℝ, 0 < l ∧ 0 < d ∧ ∀ s ∈ Ioo 0 d, l ≤ h s ∧ h s ≤ u') ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Ioc 0 c.edgeRadius, ∀ z ∈ Ioc 0 η,
        (1-ε)*h s*z^(c.β+1) ≤ (K s (Icc (e s) (e s+z))).toReal ∧
        (K s (Icc (e s) (e s+z))).toReal ≤ (1+ε)*h s*z^(c.β+1)

theorem main : ∀ (c : Constants) (M : ℝ), 0 ≤ M → ∀ (K : Row) (e : ℝ → ℝ), candidate K e →
    ((∀ F G, prior M F → prior M G → regular c K e F → regular c K e G →
        F.bind K = G.bind K → scale (F.restrict (Icc 0 c.τ)) = scale (G.restrict (Icc 0 c.τ)) ∧
          F (Icc 0 c.τ) = G (Icc 0 c.τ)) ↔
     ∀ F G, prior M F → prior M G → F.bind K = G.bind K → F = G) := by sorry

end OMA.S_arxiv_2609_27384
