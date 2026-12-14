import Mathlib

/-!
# A306366: T(K) for the Kolakoski sequence K is n -> K(ceiling(2n/3))

Source: https://oeis.org/A306366
Credit: @ivillar

Status: open conjecture (Jon Maiga, Jan 24 2021).

A000002 (offset 1): the Kolakoski sequence K: K(n) is the length of the n-th run, K(1) = 1, and
the sequence consists just of 1's and 2's; data 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, ...

A306366 (offset 1): for any sequence s of positive integers without infinitely many consecutive
equal terms, let T(s) be the sequence obtained by replacing each run, say of k consecutive t's,
with a run of t consecutive k's; this sequence is T(K); data 1, 2, 2, 2, 1, 1, 1, 2, 2, ...

Conjecture (Jon Maiga, Jan 24 2021): a(n) = A000002(ceiling(2*n/3)).

Formalization: `K` is the Kolakoski sequence: its values are 1 or 2, K(1) = 1, and its runs are
the blocks [p(j), p(j+1)) with p(1) = 1 and p(j+1) = p(j) + K(j) (the j-th run has length K(j)),
on which K is constant, consecutive runs having different values. The j-th run consists of
k = K(j) consecutive t's with t = K(p(j)); in T(K) it becomes the block [q(j), q(j+1)) of
length t (q(1) = 1, q(j+1) = q(j) + K(p(j))) on which `a` takes the value k = K(j).
These conditions determine K, p, q and a. ceiling(2n/3) is written (2n+2)/3 (natural division).
-/

namespace OMA.S_oeis_a306366

/-- Maiga's conjecture: T(K)(n) = K(ceiling(2n/3)) for n ≥ 1. -/
theorem main : ∀ K p q a : ℕ → ℕ,
    (∀ m : ℕ, 1 ≤ m → K m = 1 ∨ K m = 2) →
    K 1 = 1 →
    p 1 = 1 →
    (∀ j : ℕ, 1 ≤ j → p (j + 1) = p j + K j) →
    (∀ j : ℕ, 1 ≤ j → ∀ m : ℕ, p j ≤ m → m < p (j + 1) → K m = K (p j)) →
    (∀ j : ℕ, 1 ≤ j → K (p (j + 1)) ≠ K (p j)) →
    q 1 = 1 →
    (∀ j : ℕ, 1 ≤ j → q (j + 1) = q j + K (p j)) →
    (∀ j : ℕ, 1 ≤ j → ∀ m : ℕ, q j ≤ m → m < q (j + 1) → a m = K j) →
    ∀ n : ℕ, 1 ≤ n → a n = K ((2 * n + 2) / 3) := by
  sorry

end OMA.S_oeis_a306366
