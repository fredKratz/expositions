import Mathlib

/-!
# One parameter generalization of BW inequality and its application to open quantum dynamics

Source: https://arxiv.org/abs/2208.10005
Credit: @faddat

For complex n x n matrices A, B and a real parameter q the paper (Chruscinski, Kimura, Ohno,
Singal) considers the inequality

  Re < [B, A], [B, A]_q >  <=  c(q) ||A||^2 ||B||^2,     c(q) = ((1 + q) + sqrt(2 (1 + q^2))) / 2,

where < X, Y > = tr(X^* Y) is the Hilbert-Schmidt inner product, ||X|| is the Frobenius norm,
[X, Y] = XY - YX is the commutator and [X, Y]_q = XY - q YX is the q-deformed commutator.
The paper proves it (its first main result) when n = 2 or A is normal, and the paper conjectures that
it is true for any matrices A, B in M_n(C) (inequality (7), for every real q; q = 1 is the
Boettcher-Wenzel inequality).

Formalisation choices.

* `[B, A] = B * A - A * B` and `[B, A]_q = B * A - q • (A * B)`, with `Xᴴ` the conjugate
  transpose, so the left side is the real part of `trace ([B, A]ᴴ * [B, A]_q)`.
* The squared Frobenius norm ||X||^2 = tr(X^* X) is written as `(trace (Xᴴ * X)).re`
  (this trace is a nonnegative real number), which avoids any choice of matrix norm instance.
* That result also asserts that the constant is attained; for n >= 2 this is already known from
  the 2 x 2 case (pad the extremal 2 x 2 matrices with zeros), so the conjectural content is
  exactly the inequality, stated here for all n, all complex A, B and all real q.

Sanity check: random search with hill climbing for n = 2, 3, 4 and q in
{-3, -1, -1/2, 0, 1/2, 1, 2, 5} never exceeded c(q), and for n = 2 the best ratio found
approaches c(q) from below (e.g. 1.99926 for q = 1, where c = 2).
-/

namespace OMA.S_arxiv_2208_10005

open Matrix in
/-- The q-deformed Boettcher-Wenzel inequality for arbitrary complex square matrices. -/
theorem main :
    ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (q : ℝ),
   
    (Matrix.trace ((B * A - A * B)ᴴ * (B * A - (q : ℂ) • (A * B)))).re ≤
      ((1 + q) + Real.sqrt (2 * (1 + q ^ 2))) / 2 *
        (Matrix.trace (Aᴴ * A)).re * (Matrix.trace (Bᴴ * B)).re := by
  sorry

end OMA.S_arxiv_2208_10005
