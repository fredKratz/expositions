import Mathlib

/-!
# A conjectural series involving binomial coefficients and L-values (Zhi-Wei Sun)

Source: https://arxiv.org/abs/2506.01870
(Zhi-Wei Sun, New series involving binomial coefficients (III))
Credit: @faddat

From the abstract: we conjecture that

  sum_{k >= 1} (32 (91 sqrt 33 - 523))^k / (k^3 binom(2k, k)^2 binom(3k, k))
      * ((91 sqrt 33 + 891) k - 33 sqrt 33 - 225)
    = 320 ((11/3) sqrt 33 L_{-11}(2) - 27 L_{-3}(2)),

where L_d(2) = sum_{k >= 1} (d/k) / k^2 for any integer d = 0, 1 (mod 4), with (d/k)
the Kronecker symbol.

The two Kronecker symbols that occur are written out explicitly. Both -3 and -11 are
fundamental discriminants, so k -> (-3/k) and k -> (-11/k) are the primitive quadratic
Dirichlet characters modulo 3 and modulo 11:
* (-3/k) is 1, -1, 0 according as k is 1, 2, 0 modulo 3;
* (-11/k) is 1 if k is a nonzero square modulo 11 (k = 1, 3, 4, 5, 9 mod 11),
  0 if 11 divides k, and -1 otherwise.
These agree with the Kronecker symbol for every positive integer k, including even k
(for example (-3/2) = (-11/2) = -1, since -3 and -11 are 5 modulo 8).
-/

namespace OMA.S_arxiv_2506_01870

/-- The Kronecker symbol `(-3 / k)` for positive `k`. -/
def chiNeg3 (k : ℕ) : ℤ :=
  if k % 3 = 1 then 1 else if k % 3 = 2 then -1 else 0

/-- The Kronecker symbol `(-11 / k)` for positive `k`. -/
def chiNeg11 (k : ℕ) : ℤ :=
  if k % 11 = 0 then 0
  else if k % 11 = 1 ∨ k % 11 = 3 ∨ k % 11 = 4 ∨ k % 11 = 5 ∨ k % 11 = 9 then 1
  else -1

/-- `L_{-3}(2) = ∑_{k ≥ 1} (-3 / k) / k ^ 2`. -/
noncomputable def LNeg3 : ℝ := ∑' k : ℕ, (chiNeg3 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2

/-- `L_{-11}(2) = ∑_{k ≥ 1} (-11 / k) / k ^ 2`. -/
noncomputable def LNeg11 : ℝ := ∑' k : ℕ, (chiNeg11 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2

/-- The `k`-th summand of the series, for `k ≥ 1`. -/
noncomputable def term (k : ℕ) : ℝ :=
  (32 * (91 * Real.sqrt 33 - 523)) ^ k /
      ((k : ℝ) ^ 3 * (Nat.choose (2 * k) k : ℝ) ^ 2 * (Nat.choose (3 * k) k : ℝ)) *
    ((91 * Real.sqrt 33 + 891) * (k : ℝ) - 33 * Real.sqrt 33 - 225)

/-- Conjecture: the series over `k ≥ 1` converges to
`320 ((11 / 3) √33 L_{-11}(2) - 27 L_{-3}(2))`. -/
theorem main :
    HasSum (fun k : ℕ => term (k + 1))
      (320 * (11 / 3 * Real.sqrt 33 * LNeg11 - 27 * LNeg3)) := by
  sorry

end OMA.S_arxiv_2506_01870
