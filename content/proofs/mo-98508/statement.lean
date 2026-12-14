import Mathlib
/-! # Counter example in Tannaka reconstruction?
https://mathoverflow.net/questions/98508

We specialize to the trivial algebraic group over ℚ. Use the strict scalar model
of tensor powers of a line: object labels are integers, tensor is addition,
and a map of lines is a scalar (composition and tensor both multiply).
A family of hom subspaces gives a faithful inclusion in trivial representations.
The conditions below ensure identities, composition and tensor; the structural
maps, symmetry, evaluation and coevaluation are all scalar 1 (dual label -i).
After any base change the components of a tensor automorphism are units on
the lines; the three displayed laws are unit, tensor and naturality.
-/
namespace OMA.S_mo_98508

theorem main : ∃ H : ℤ → ℤ → Submodule ℚ ℚ,
    (∀ i, (1 : ℚ) ∈ H i i) ∧
    (∀ i j k (f g : ℚ), f ∈ H i j → g ∈ H j k → g*f ∈ H i k) ∧
    (∀ i j k l (f g : ℚ), f ∈ H i j → g ∈ H k l → f*g ∈ H (i+k) (j+l)) ∧
    (∃ i j, ∃ f : ℚ, f ∉ H i j) ∧
    (∀ (R : Type) (hR : CommRing R) (hA : Algebra ℚ R),
      letI := hR
      letI := hA
      ∀ (a : ℤ → Rˣ), a 0 = 1 →
      (∀ i j, a (i+j) = a i * a j) →
      (∀ i j (f : ℚ), f ∈ H i j → algebraMap ℚ R f * (a i : R) = (a j : R) * algebraMap ℚ R f) →
      ∀ i, a i = 1) := by sorry
end OMA.S_mo_98508
