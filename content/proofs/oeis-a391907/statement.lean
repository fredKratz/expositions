import Mathlib

/-!
# A391907: the convergent denominators of the prime-ratio continued fraction grow like Lévy's constant

Source: https://oeis.org/A391907
Credit: @Jakeybakeypants

A390946 is the irregular triangle obtained by writing down, for j = 2, 3, 4, ...
and for i = 1, ..., j-1 (in this order), the continued fraction expansion of
prime(i)/prime(j) with the leading integer part 0 omitted:

    2/3 -> 1, 2      2/5 -> 2, 2      3/5 -> 1, 1, 2
    2/7 -> 3, 2      3/7 -> 2, 3      5/7 -> 1, 2, 2    ...

so A390946 = 1, 2, 2, 2, 1, 1, 2, 3, 2, 2, 3, 1, 2, 2, ...

A391907(n), n >= 1, is the denominator of the n-th convergent of the continued
fraction [0; A390946(1), A390946(2), ...]: 1, 3, 7, 17, 24, 41, 106, ...

Comments section of A391907:
  Conjecture: Limit_{n->oo} a(n)^(1/n) = Lévy's constant (A086702).

Lévy's constant A086702 is exp(Pi^2/(12*log(2))) = 3.2758229187...

Formalization.
* `cfTail a b`, for 0 < a < b, lists the partial quotients of a/b after the
  leading 0, computed by the Euclidean algorithm (so the expansion is the
  canonical one, ending in a partial quotient >= 2, as in A390946).
* `coeffs m` is the concatenation of the expansions of prime(i)/prime(j) over the
  first rows of the triangle; with 0-based indices of primes it runs over
  j = 1, ..., m-1 and i = 0, ..., j-1. Each further row only appends terms, and
  `coeffs (n + 2)` has more than `n` terms, so `c n = (coeffs (n + 2))[n]` is
  A390946(n+1).
* `q` is the usual recurrence for convergent denominators, `q 0 = 1`,
  `q 1 = c 0`, `q (n+2) = c (n+1) * q (n+1) + q n`; thus `q n = A391907(n)` for
  n >= 1.
* `main`: `q n ^ (1/n)` tends to `exp(π^2 / (12 log 2))`.
-/

namespace OMA.S_oeis_a391907

open Filter Topology

/-- Partial quotients of `a / b` (for `0 < a < b`) after the leading `0`. -/
def cfTail (a b : ℕ) : List ℕ :=
  if h : a = 0 then [] else (b / a) :: cfTail (b % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

/-- The first rows of A390946, concatenated. -/
noncomputable def coeffs (m : ℕ) : List ℕ :=
  (List.range m).flatMap fun j =>
    (List.range j).flatMap fun i => cfTail (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime j)

/-- `c n = A390946(n + 1)`. -/
noncomputable def c (n : ℕ) : ℕ := (coeffs (n + 2)).getD n 0

/-- Denominators of the convergents of `[0; c 0, c 1, ...]`; `q n = A391907(n)` for `n ≥ 1`. -/
noncomputable def q : ℕ → ℕ
  | 0 => 1
  | 1 => c 0
  | n + 2 => c (n + 1) * q (n + 1) + q n

/-- Conjecture: `A391907(n)^(1/n)` tends to Lévy's constant `exp(π^2 / (12 log 2))`. -/
theorem main :
    Tendsto (fun n : ℕ => ((q n : ℝ)) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.exp (Real.pi ^ 2 / (12 * Real.log 2)))) := by
  sorry

end OMA.S_oeis_a391907
