import Mathlib

/-!
# OEIS A194959: a sum over the powers of 2 along antidiagonals of the fractalization of 1 + floor(n/2)

Source: https://oeis.org/A194959 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Entry A194959 (offset 1): Fractalization of (1 + floor(n/2)). Data: 1, 1, 2, 1, 3, 2, 1, 3, 4, 2, 1,
3, 5, 4, 2, 1, ... Construction (Clark Kimberling): given p(1), p(2), ... with 1 <= p(n) <= n, put
g(1) = (1) and, for n > 1, form g(n) from g(n-1) by inserting n so that its position in the
resulting n-tuple is p(n); the sequence is the concatenation g(1), g(2), g(3), ... . Here
p = A008619 = 1, 2, 2, 3, 3, ... (so p(n) = 1 + floor(n/2)); for example g(3) = (1, 3, 2). The
sequence defines the square array A(n,k), n > 0 and k > 0, read by antidiagonals, and the triangle
T(n,k) = A(n+1-k,k) for 1 <= k <= n read by rows (Werner Schulte, May 2018). Conjecture (Werner
Schulte, 2018): Sum_{k=1..n} A(k,n+1-k)*A209229(k) = 2*n-1, where A209229 is the characteristic
function of the powers of 2.

Formalization notes:
* `g n` is the n-th row (list of length n), built by `List.insertIdx` at 0-based index p(n) - 1.
* `a n` (n >= 1) is the n-th term of the concatenation g(1), g(2), ... (offset 1). The first n rows
  already contain at least n terms, so only those rows are concatenated.
* `A n k` is the square array: the term T(r,k) with r = n+k-1 sits at position r(r-1)/2 + k.
* `pow2 k` is A209229(k): 1 if k is a power of 2 (k >= 1), else 0.
* Controls from the entry: a 1..a 10 = 1, 1, 2, 1, 3, 2, 1, 3, 4, 2; A(1,2) = 2, A(2,1) = 1.
-/

namespace OMA.S_oeis_a194959

/-- p(n) = 1 + floor(n/2) (A008619): the position at which n is inserted. -/
def p (n : ℕ) : ℕ := n / 2 + 1

/-- The n-th row g(n) of the fractalization. -/
def g : ℕ → List ℕ
  | 0 => []
  | (n + 1) => (g n).insertIdx (p (n + 1) - 1) (n + 1)

/-- A194959(n) (offset 1): the n-th term of the concatenation g(1), g(2), g(3), ... . -/
def a (n : ℕ) : ℕ := ((List.range n).map (fun i => g (i + 1))).flatten.getD (n - 1) 0

/-- The square array A(n,k), read from the sequence by antidiagonals. -/
def A (n k : ℕ) : ℕ := a ((n + k - 1) * (n + k - 2) / 2 + k)

/-- A209229(k): the characteristic function of the powers of 2. -/
def pow2 (k : ℕ) : ℕ := if 2 ^ Nat.log 2 k = k then 1 else 0

example : a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 2 ∧ a 4 = 1 ∧ a 5 = 3 ∧ a 6 = 2 ∧ a 7 = 1 ∧ a 8 = 3 ∧
    a 9 = 4 ∧ a 10 = 2 := by
  decide +kernel

example : A 1 2 = 2 ∧ A 2 1 = 1 := by
  decide +kernel

/-- Schulte's conjecture: Sum_{k=1..n} A(k,n+1-k)*A209229(k) = 2*n-1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, A k (n + 1 - k) * pow2 k = 2 * n - 1 := by
  sorry

end OMA.S_oeis_a194959
