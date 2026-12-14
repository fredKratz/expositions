import Mathlib

/-!
# Multivariate Taylor Series equals iterated univariate Taylor Series

Source: https://mathoverflow.net/questions/470973 (WaveL, 10 May 2024).

The question: let f(x_1, ..., x_k) be a real function on an open subset of ℝ^k. Do the
multivariate Taylor series at the origin,
  MT_f = ∑_α ∂^α f(0, ..., 0) / α! · x^α   (α a multi-index),
and the series IT_f obtained by iterating univariate Taylor expansions (first expand in x_1
at x_1 = 0, treating the other variables as constants; then expand the result in x_2 at
x_2 = 0; and so on) coincide? Specifically:
 (1) if MT does not exist, IT also does not exist;
 (2) if they both exist, they are equal, and the iteration method is invariant under variable
     permutation (iterating in the order x_1, x_2, ... or in another order should give the
     same Taylor series).

Answer stated: no, already for k = 2 and a continuous f. There is a continuous f(x, y) for
which both orders of iteration exist, and they give different series: iterating first in x
and then in y gives the zero series, iterating first in y and then in x gives the series x·y.
The mixed second derivative at the origin, which is the coefficient of x·y in MT, depends on
the order of differentiation: it is 1 in one order and 0 in the other.

So the permutation invariance in (2) fails. The source does not say in which order the mixed
derivative ∂^α f is taken, nor what it means for MT to exist when f is not smooth. Whatever
is chosen, (1) and (2) cannot both hold for this f: if MT is taken to exist (with ∂^α in one
fixed order), then MT and both iterated series exist but the two iterated series differ,
against (2); if MT is taken not to exist (its x·y coefficient is not well defined), then IT
exists all the same, against (1).

How the question is encoded (k = 2, variables x and y, `f x y`):
- `Continuous fun p : ℝ × ℝ => f p.1 p.2`: f is continuous on the plane.
- First x, then y. For every y the function `fun x => f x y` is n times continuously
  differentiable near 0 for every n, and all its derivatives at x = 0 are 0, the 0-th one
  included. So the Taylor series of f in x at x = 0 exists for every y and every coefficient
  ∂_x^a f(0, y) / a! is the zero function of y; expanding the coefficients in y gives the
  zero series.
- First y, then x. For every x the function `fun y => f x y` is n times continuously
  differentiable near 0 for every n, and its b-th derivative at y = 0 is x for b = 1 and 0
  otherwise. So the Taylor series of f in y at y = 0 exists for every x and equals x·y; its
  coefficients are the functions x and 0, and expanding them in x gives the series x·y.
- The last two lines are the mixed second derivatives at the origin in the two orders. The
  inner derivatives are the functions `fun x => x` and `fun _ => 0` by the lines above, so
  these are true derivatives, not default values.

Not stated here: the positive part of the picture. If f is smooth near the origin, the mixed
partial derivatives commute and the two series have the same coefficients.

The question had no posted answer in the copy read (which is cut in the middle of (2); the
rest of (2) is as reported by a web search). The example and the proof are this submission's
own; that mixed partial derivatives of a non-smooth function can depend on the order is
classical.
-/

namespace OMA.S_mo_470973

theorem main :
    ∃ f : ℝ → ℝ → ℝ,
      Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧
      (∀ (y : ℝ) (n : ℕ), ContDiffAt ℝ n (fun x => f x y) 0) ∧
      (∀ (a : ℕ) (y : ℝ), iteratedDeriv a (fun x => f x y) 0 = 0) ∧
      (∀ (x : ℝ) (n : ℕ), ContDiffAt ℝ n (fun y => f x y) 0) ∧
      (∀ (b : ℕ) (x : ℝ), iteratedDeriv b (fun y => f x y) 0 = if b = 1 then x else 0) ∧
      deriv (fun x => deriv (fun y => f x y) 0) 0 = 1 ∧
      deriv (fun y => deriv (fun x => f x y) 0) 0 = 0 := by
  sorry

end OMA.S_mo_470973
