import Mathlib

namespace OMA.S_arxiv_2010_00945

open Polynomial
open scoped Polynomial

abbrev Sphere := Option ℂ

/-- Möbius charts taking the center to zero, with inversion at infinity. -/
noncomputable def chart : Sphere → Sphere → Sphere
  | some a, some z => some (a - z)
  | some _, none => none
  | none, none => some 0
  | none, some z => if z = 0 then none else some z⁻¹

/-- Affine coordinate of a projective point [u:v]. -/
noncomputable def point (u v : ℂ) : Sphere := if v = 0 then none else some (u / v)

/-- Evaluation of a degree-d homogeneous binary form given by the coefficients
of its dehomogenization. At infinity only the degree-d coefficient survives. -/
noncomputable def valAt (d : ℕ) (p : ℂ[X]) : Sphere → ℂ
  | some z => p.eval z
  | none => p.coeff d

/-- A nonconstant rational map is represented by two forms of the same
positive degree without a common projective zero. -/
def RationalMap (f : Sphere → Sphere) : Prop :=
  (∃ c, ∀ x, f x = c) ∨ ∃ (d : ℕ) (p q : ℂ[X]), 0 < d ∧ p.natDegree ≤ d ∧
    q.natDegree ≤ d ∧ (∀ z, valAt d p z ≠ 0 ∨ valAt d q z ≠ 0) ∧
    ∀ z, f z = point (valAt d p z) (valAt d q z)

noncomputable def polynomialMap (p : ℂ[X]) : Sphere → Sphere
  | some z => some (p.eval z)
  | none => if p.natDegree = 0 then some (p.eval 0) else none

/-- Counterexample to Esparza-Amador and Makienko's Conjecture A. A
multiplicative complex character on rational self-maps of the Riemann sphere
distinguishes two polynomials of the same degree. Its total extension outside
the rational maps has no prescribed values there. -/
theorem main : ∃ χ : (Sphere → Sphere) → ℂ,
    (∀ f g, RationalMap f → RationalMap g → χ (f ∘ g) = χ f * χ g) ∧
    ∃ p q : ℂ[X], p.natDegree = q.natDegree ∧
      RationalMap (polynomialMap p) ∧ RationalMap (polynomialMap q) ∧
      χ (polynomialMap p) ≠ χ (polynomialMap q) := by sorry

end OMA.S_arxiv_2010_00945
