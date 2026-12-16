import Mathlib

/-!
# A176490: Triangle T(n,k) = A008292(n+1,k+1) + A060187(n+1,k+1)- 1 read along rows 0<=k<=n.

Source: https://oeis.org/A176490
Credit: @sobrien032

Definition (Roger L. Bagula, 2010; name as edited by R. J. Mathar, 2015; offset 0): for
`0 ≤ k ≤ n`, `T(n, k) = A008292(n+1, k+1) + A060187(n+1, k+1) - 1`, read by rows. The rows are
1; 1, 1; 1, 9, 1; 1, 33, 33, 1; 1, 101, 295, 101, 1; ...

The two triangles it uses (both have offset 1, with `1 ≤ k ≤ n`):
* A008292(n, k) is the triangle of Eulerian numbers (the number of permutations of `[n]` with
  `k - 1` rises). We define it by the first formula of that entry: `T(n, k) = k * T(n-1, k) +
  (n-k+1) * T(n-1, k-1)` with `T(1, 1) = 1`. The recurrence relies on the usual convention
  `T(n, k) = 0` outside `1 ≤ k ≤ n` (for example `T(2, 1) = 1 * T(1, 1) + 2 * T(1, 0)`), so we
  set those values to 0. This gives the rows 1; 1, 1; 1, 4, 1; 1, 11, 11, 1; ...
* A060187(n, k) is the triangle of Eulerian numbers of type B. We define it exactly as that
  entry's name does: `T(n, 1) = T(n, n) = 1`, and otherwise (`1 < k < n`) `T(n, k) =
  (2*n - 2*k + 1) * T(n-1, k-1) + (2*k - 1) * T(n-1, k)`. For `1 < k < n` the recurrence only
  uses entries inside row `n - 1`, so the value 0 that we give outside `1 ≤ k ≤ n` is only there
  to make the function total. This gives the rows 1; 1, 1; 1, 6, 1; 1, 23, 23, 1; ...

`s(n)` is the sum of row `n` of A176490, `s(n) = Sum_{k=0..n} T(n, k)` for `n ≥ 0`. The entry
lists these sums as 1, 2, 11, 68, 499, 4554, 51113, ... We compute `T` and `s` in `ℤ`. (Every
`T(n, k)` is at least 1, so the `- 1` would also be exact in `ℕ`.)

The entry's conjecture (R. J. Mathar, Jun 16 2015):
"Conjecture on the row sums s(n): 859*(n+1)*s(n) +(-2577*n^2-15955*n+33324)*s(n-1)
+(1718*n^3+39275*n^2-102106*n-16383)*s(n-2) +(-25038*n^3+35127*n^2+252701*n-453082)*s(n-3)
+(n-3)*(57834*n^2-211893*n+212386)*s(n-4) -2*(17257*n-29530)*(n-3)*(n-4)*a(n-5)=0."

Reading of the last term: the comment states a recurrence on the row sums `s`, and the other five
terms are `s(n), ..., s(n-4)`. We therefore read its final `a(n-5)` as `s(n-5)`, the row sum.
Taken literally, `a` would be A176490 itself, the triangle flattened into one sequence. That
reading is an evident slip: the identity would then fail already at `n = 6`, where it uses
`a(1) = 1` instead of `s(1) = 2`.

Range: the recurrence is claimed for every `n` at which all six terms are defined. The offset is
0, so this means every `n ≥ 5`. The polynomial coefficients are integers, so we evaluate them
with `n` cast to `ℤ`. Then `n - 3` and `n - 4` are integer differences. Only the row indices
`n - 1, ..., n - 5` of `s` use subtraction in `ℕ`, and that subtraction is exact for `n ≥ 5`.
-/

namespace OMA.S_oeis_a176490

/-- A008292(n, k), the Eulerian numbers (offset 1, `1 ≤ k ≤ n`): `T(1, 1) = 1` and
`T(n, k) = k * T(n-1, k) + (n-k+1) * T(n-1, k-1)`, with `T(n, k) = 0` outside `1 ≤ k ≤ n`.
The case `n + 1` below is row `n + 1`, so its factor `n + 1 - k + 1` is `(n+1) - k + 1`. -/
def A008292 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k =>
    if k = 0 ∨ n + 1 < k then 0
    else if n = 0 then 1
    else k * A008292 n k + (n + 1 - k + 1) * A008292 n (k - 1)

/-- A060187(n, k), the Eulerian numbers of type B (offset 1, `1 ≤ k ≤ n`), as in that entry's
name: `T(n, 1) = T(n, n) = 1`, otherwise `T(n, k) = (2*n - 2*k + 1) * T(n-1, k-1) +
(2*k - 1) * T(n-1, k)`. The value is 0 outside `1 ≤ k ≤ n`. The case `n + 1` below is
row `n + 1`. -/
def A060187 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k =>
    if k = 0 ∨ n + 1 < k then 0
    else if k = 1 ∨ k = n + 1 then 1
    else (2 * (n + 1) - 2 * k + 1) * A060187 n (k - 1) + (2 * k - 1) * A060187 n k

/-- A176490 as a triangle: `T(n, k) = A008292(n+1, k+1) + A060187(n+1, k+1) - 1`
for `0 ≤ k ≤ n`. -/
def T (n k : ℕ) : ℤ := (A008292 (n + 1) (k + 1) : ℤ) + (A060187 (n + 1) (k + 1) : ℤ) - 1

/-- `s(n)`, the sum of row `n` of A176490: `s(n) = Sum_{k=0..n} T(n, k)`. -/
def s (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), T n k

/-- The conjecture, with the final `a(n-5)` read as `s(n-5)`. For every `n ≥ 5`:
`859*(n+1)*s(n) + (-2577*n^2-15955*n+33324)*s(n-1) + (1718*n^3+39275*n^2-102106*n-16383)*s(n-2)
+ (-25038*n^3+35127*n^2+252701*n-453082)*s(n-3) + (n-3)*(57834*n^2-211893*n+212386)*s(n-4)
- 2*(17257*n-29530)*(n-3)*(n-4)*s(n-5) = 0`. -/
theorem main : ∀ n : ℕ, 5 ≤ n →
    859 * ((n : ℤ) + 1) * s n
      + (-2577 * (n : ℤ) ^ 2 - 15955 * (n : ℤ) + 33324) * s (n - 1)
      + (1718 * (n : ℤ) ^ 3 + 39275 * (n : ℤ) ^ 2 - 102106 * (n : ℤ) - 16383) * s (n - 2)
      + (-25038 * (n : ℤ) ^ 3 + 35127 * (n : ℤ) ^ 2 + 252701 * (n : ℤ) - 453082) * s (n - 3)
      + ((n : ℤ) - 3) * (57834 * (n : ℤ) ^ 2 - 211893 * (n : ℤ) + 212386) * s (n - 4)
      - 2 * (17257 * (n : ℤ) - 29530) * ((n : ℤ) - 3) * ((n : ℤ) - 4) * s (n - 5) = 0 := by
  sorry

end OMA.S_oeis_a176490
