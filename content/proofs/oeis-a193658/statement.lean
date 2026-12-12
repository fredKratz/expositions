import Mathlib

/-!
# OEIS A193658: Mathar's recurrence for a Q-residue sequence

A193658: Q-residue of the triangle A051162, where Q is the triangular array
(t(i,j)) given by t(i,j)=1. (See Comments.)  Offset 0.
Source: https://oeis.org/A193658

Conjecture quoted from the formula section (R. J. Mathar, Feb 19 2015):
  "Conjecture: a(n) +(-n-4)*a(n-1) +(4*n-1)*a(n-2) +5*(-n+2)*a(n-3)
   +2*(n-3)*a(n-4)=0."

Definition. The sequence is defined here by the Mathematica program of the
entry, which is what produces its DATA:
  q[n_, k_] := n + k; (* A051162 *)
  r[0] = 1; r[k_] := Sum[q[k - 1, i] r[k - 1 - i], {i, 0, k - 1}]
  p[n_, k_] := n!/(k! (n - k)!);
  v[n_] := Sum[p[n, k] r[n - k], {k, 0, n}]
  Table[v[n], {n, 0, 20}]    (* A193658 *)
In the terminology of A193649 (to which the entry refers for the definition of
Q-residue), r(k) is the residue of x^k with respect to the triangle
q(n,k) = n + k (A051162), and v(n) is the residue of the polynomial
Sum_k binomial(n,k) x^(n-k). Note that the name of the entry, read literally
(Q the all-ones triangle, residues of the rows of A051162), would give
0, 3, 11, ... and not the DATA 1, 1, 3, 15, 83, ...; the DATA, the program and
Mathar's recurrence (stated in the entry for this DATA) all refer to the sequence
defined below.

Checked: `a` reproduces all 21 DATA terms a(0..20) of the entry
(1, 1, 3, 15, 83, 503, 3403, 25807, ..., 16132033041827096451).

Conventions: the recurrence involves a(n-4), so it is stated for n >= 4,
where the four natural subtractions in the indices do not truncate; the
values and coefficients are integers (type ℤ), so there is no truncation in
the coefficients either.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a193658

/-- `r[k]` of the program: r(0) = 1 and
r(k+1) = Sum_{i=0..k} (k + i) * r(k - i). -/
def r : ℕ → ℤ
  | 0 => 1
  | (k + 1) => ∑ i ∈ Finset.range (k + 1), ((k + i : ℕ) : ℤ) * r (k - i)
decreasing_by omega

/-- A193658(n) = `v[n]` of the program: Sum_{k=0..n} binomial(n,k) * r(n-k). -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℤ) * r (n - k)

theorem main : ∀ n : ℕ, 4 ≤ n →
    a n - ((n : ℤ) + 4) * a (n - 1) + (4 * (n : ℤ) - 1) * a (n - 2)
      - 5 * ((n : ℤ) - 2) * a (n - 3) + 2 * ((n : ℤ) - 3) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a193658
