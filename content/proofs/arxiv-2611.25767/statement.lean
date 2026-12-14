import Mathlib

/-!
# The Dimca–Sernesi extremality conjecture

Source: https://arxiv.org/abs/2611.25767, Conjecture 1.2.
Local weighted homogeneous equations are taken up to an analytic coordinate
change and an analytic unit. The Arnold exponent of an isolated singularity
with weights a,b and weighted degree d is (a+b)/d, as in Section 2.2.
-/

open MvPolynomial Filter
open scoped Topology

namespace OMA.S_arxiv_2611_25767
noncomputable section

abbrev CubicAmbient := Fin 3 → ℂ
abbrev Form := MvPolynomial (Fin 3) ℂ
abbrev BinaryForm := MvPolynomial (Fin 2) ℂ
abbrev DerivationVector := Fin 3 → Form

def contract (s : DerivationVector) (f : Form) : Form :=
  ∑ i, s i * pderiv i f

def crossGradient (f g : Form) : DerivationVector :=
  ![pderiv 1 f * pderiv 2 g - pderiv 2 f * pderiv 1 g,
    pderiv 2 f * pderiv 0 g - pderiv 0 f * pderiv 2 g,
    pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g]

def SyzygyDegree (f : Form) (r : ℕ) : Prop :=
  ∃ s : DerivationVector, s ≠ 0 ∧ (∀ i, (s i).IsHomogeneous r) ∧ contract s f = 0

def MinimalSyzygy (f : Form) (r : ℕ) : Prop :=
  SyzygyDegree f r ∧ ∀ t < r, ¬ SyzygyDegree f t

def Pencil (f : Form) (d r : ℕ) : Prop :=
  ∃ (a b : ℕ) (g h : Form) (φ : BinaryForm),
    0 < a ∧ 0 < b ∧ a + b = r + 2 ∧ g.IsHomogeneous a ∧ h.IsHomogeneous b ∧
    AlgebraicIndependent ℂ ![g,h] ∧ Squarefree φ ∧ (∀ m ∈ φ.support, 2 ≤ m.degree) ∧
    φ.IsWeightedHomogeneous ![a, b] d ∧ eval₂ (C : ℂ →+* Form) ![g, h] φ = f ∧
    crossGradient g h ≠ 0 ∧ (∀ i, (crossGradient g h i).IsHomogeneous r) ∧
    contract (crossGradient g h) f = 0

def affineChart (i : Fin 3) (z : ℂ × ℂ) : CubicAmbient :=
  fun j => if j = i then 1 else if j = i + 1 then z.1 else z.2

def SingularInChart (f : Form) (i : Fin 3) (p : ℂ × ℂ) : Prop :=
  eval (affineChart i p) f = 0 ∧ ∀ j, eval (affineChart i p) (pderiv j f) = 0

def LocalWeightedModel (f : Form) (i : Fin 3) (p : ℂ × ℂ) (α : ℚ) : Prop :=
  ∃ (a b d : ℕ) (q : BinaryForm) (u v unit : ℂ × ℂ → ℂ),
    0 < a ∧ 0 < b ∧ 0 < d ∧ 2*a ≤ d ∧ 2*b ≤ d ∧ α = (a + b : ℚ) / d ∧
    q.IsWeightedHomogeneous ![a, b] d ∧
    (∀ z : Fin 2 → ℂ, eval z q = 0 → (∀ j, eval z (pderiv j q) = 0) → z = 0) ∧
    AnalyticAt ℂ u p ∧ AnalyticAt ℂ v p ∧ AnalyticAt ℂ unit p ∧
    u p = 0 ∧ v p = 0 ∧ unit p ≠ 0 ∧
    Function.Injective (fderiv ℂ (fun z => (u z, v z)) p) ∧
    (fun z => eval (affineChart i z) f) =ᶠ[𝓝 p]
      fun z => unit z * eval ![u z, v z] q

def DSExtremal (f : Form) (d r : ℕ) : Prop :=
  f ≠ 0 ∧ Squarefree f ∧ f.IsHomogeneous d ∧ MinimalSyzygy f r ∧
    ∃ α : ℚ, (r : ℚ) + 2 = α * d ∧
      (∀ i p, SingularInChart f i p → ∃ β, α ≤ β ∧ LocalWeightedModel f i p β) ∧
      ∃ i p, SingularInChart f i p ∧ LocalWeightedModel f i p α

def Conjecture : Prop :=
  ∀ (f : Form) (d r : ℕ), DSExtremal f d r → Pencil f d r

theorem main : Conjecture := by sorry

end
end OMA.S_arxiv_2611_25767
