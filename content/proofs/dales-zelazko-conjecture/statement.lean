import Mathlib

/-!
# Dales–Żelazko conjecture

Source: https://doi.org/10.4064/sm212-2-5
Credit: @faddat

H. G. Dales and W. Żelazko (Studia Math. 212(2), 2012) conjectured that if `A` is a unital
complex Banach algebra in which every maximal proper left ideal is algebraically finitely
generated (i.e., `M = A x₁ + ⋯ + A xₙ` for finitely many `x₁, ..., xₙ ∈ M`, without taking
norm closure), then `A` is finite-dimensional over `ℂ`.

Reading choices / Mathlib conventions:
* A unital complex Banach algebra is formalized using `[NormedRing A] [NormedAlgebra ℂ A]`
  and `[CompleteSpace A]` (without requiring `NormOneClass A` or `Nontrivial A`: the zero
  algebra is trivially finite-dimensional, and every nontrivial unital Banach algebra can be
  equivalently renormed to satisfy `‖(1 : A)‖ = 1` without changing its ideals or dimension).
* In Mathlib, `Ideal A` is `Submodule A A`, i.e. the type of left ideals of `A`.
* `M.IsMaximal` asserts that `M` is a maximal proper left ideal (`IsCoatom M`).
* `M.FG` asserts that `M = Ideal.span (S : Set A)` for some `S : Finset A`, which is exact
  algebraic finite generation as a left ideal (`∑ x ∈ S, A * x`, no topological closure).
* `Module.Finite ℂ A` asserts that `A` is finite-dimensional over `ℂ`.
-/

namespace OMA.S_dales_zelazko_conjecture

theorem main :
    ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
      (∀ M : Ideal A, M.IsMaximal → M.FG) → Module.Finite ℂ A := by
  sorry

end OMA.S_dales_zelazko_conjecture
