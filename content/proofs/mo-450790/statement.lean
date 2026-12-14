import Mathlib

/-!
# Pointwise multiplicative lifting for a semicommutative von Neumann algebra
Source: https://mathoverflow.net/questions/450790

QUESTION: Must the weak-* representative map for a semicommutative von Neumann
algebra admit a pointwise unital, linear, multiplicative, adjoint-preserving lifting?

ANSWER: No. Take Lebesgue probability on the unit interval and the von Neumann
algebra of all bounded operators on ℓ²(ℤ). The matrix corners of the proposed
lift of a suitable shift-valued function must all vanish at one point, although
the function is pointwise invertible.

ENCODING: Lebesgue probability is represented by restricted real volume; taking
its completion leaves the almost-everywhere relation on the test functions
unchanged. The theorem rules out even the restriction of a lifting to uniformly
bounded, strongly measurable operator-valued functions. Those functions define
elements of the operator-valued quotient in the question. For them weak-*
almost-everywhere equality implies operator equality almost everywhere by
intersecting the conull sets for the countably many matrix entries. Thus an
actual lifting would induce the action on representatives forbidden here.
Only the representative, unital and multiplicative requirements are needed
for the contradiction. The idea (a field of unitaries converging weakly to 0
near a point t, whose lift must vanish at t although it is invertible) is the
one in the partial answer on the page, which applies it to liftings induced by
a scalar lifting. The theorem shows the same obstruction for every lifting.
-/

namespace OMA.S_mo_450790
noncomputable section

open MeasureTheory
open scoped ENNReal

abbrev H := lp (fun _ : ℤ => ℂ) (2 : ℝ≥0∞)
noncomputable abbrev Operators := H →L[ℂ] H
abbrev OperatorFunctions := ℝ → Operators

noncomputable def probability : Measure ℝ :=
  volume.restrict (Set.Icc 0 1)

def admissible (f : OperatorFunctions) : Prop :=
  StronglyMeasurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

theorem main :
    ¬ ∃ lift : OperatorFunctions → OperatorFunctions,
      (∀ f, admissible f → lift f =ᵐ[probability] f) ∧
      (∀ f g, admissible f → admissible g →
        f =ᵐ[probability] g → lift f = lift g) ∧
      (∀ f g, admissible f → admissible g → lift (f * g) = lift f * lift g) ∧
      lift 1 = 1 := by
  sorry

end

end OMA.S_mo_450790
