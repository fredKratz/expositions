import Mathlib

/-!
# Third order sum-freedom of the Welch function

Source: https://arxiv.org/abs/2609.31489
Credit: Sudharsan Rajendiran

Hou and Zhao, Further Results on Sum-Freedom of Binary and q-ary Functions (arXiv:2609.31489),
Conjecture 5.10: for n = 2m + 1 ≥ 7, the Welch function W_n(X) = X^(2^m + 3) on the finite
field F_(2^n) is not 3rd order sum-free.

A function f from F_(2^n) to itself is k-th order sum-free if for every k-dimensional
F_2-affine subspace A of F_(2^n) the sum of f(x) over x in A is nonzero.

Conventions: F_(2^n) is GaloisField 2 n, an algebra over ZMod 2. A k-dimensional affine
subspace is y + span(u_1, ..., u_k) with u_1, ..., u_k linearly independent over ZMod 2; by
linear independence its points are exactly y + c_1 u_1 + ... + c_k u_k for c in (ZMod 2)^k, each
counted once, so the sum over A is the sum over c. The condition n ≥ 7 is written as m ≥ 3.
-/

namespace OMA.S_arxiv_2609_31489

/-- k-th order sum-freedom over F_2: the sum of f over every k-dimensional F_2-affine
subspace y + span(u_1, ..., u_k) is nonzero. -/
def IsSumFree (F : Type*) [Field F] [Algebra (ZMod 2) F] (k : ℕ) (f : F → F) : Prop :=
  ∀ (y : F) (u : Fin k → F), LinearIndependent (ZMod 2) u →
    (∑ c : Fin k → ZMod 2, f (y + ∑ i, c i • u i)) ≠ 0

/-- The Welch function X^(2^m + 3) on F_(2^(2m+1)). -/
noncomputable def welch (m : ℕ) (x : GaloisField 2 (2 * m + 1)) : GaloisField 2 (2 * m + 1) :=
  x ^ (2 ^ m + 3)

theorem main : ∀ m : ℕ, 3 ≤ m → ¬ IsSumFree (GaloisField 2 (2 * m + 1)) 3 (welch m) := by
  sorry

end OMA.S_arxiv_2609_31489
