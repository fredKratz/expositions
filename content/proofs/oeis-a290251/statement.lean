import Mathlib

/-!
# A290251: number of parts of the partition with viabin number n

Source: https://oeis.org/A290251 and https://oeis.org/A063787
Credit: @marcusbuffett

a(0) = 0, and for n > 0, a(n) is one plus the number of 0's in the binary expansion of n
(formula section of A290251; it is equivalent to the recurrence a(1) = 1, a(2n) = 1 + a(n),
a(2n+1) = a(n)).

Omar E. Pol reads the sequence as an irregular triangle T(n,k), n >= 0, k >= 1, whose row
lengths are A011782 (1, 1, 2, 4, 8, ...): row 0 is a(0), and for n >= 1 row n is
a(2^(n-1)), ..., a(2^n - 1). His conjectures:
1) if k > 1 and k is a power of 2, then column k lists the positive integers;
2) column k lists the nonnegative integers in increasing order starting from the first
   element of column k, that is, its entries are consecutive integers;
3) if n > 0, then row n lists the first 2^(n-1) elements of A063787 in reverse order.
A063787(m) = A000120(m-1) + 1 (formula section of A063787), for m >= 1.
-/

namespace OMA.S_oeis_a290251

/-- A290251(n). -/
def a (n : ℕ) : ℕ := if n = 0 then 0 else 1 + (Nat.digits 2 n).count 0

/-- A011782: the length of row n of the triangle. -/
def rowLen (n : ℕ) : ℕ := if n = 0 then 1 else 2 ^ (n - 1)

/-- The index in A290251 of the first entry of row n. -/
def rowStart (n : ℕ) : ℕ := if n = 0 then 0 else 2 ^ (n - 1)

/-- T(n,k), meaningful for 1 <= k <= rowLen n. -/
def T (n k : ℕ) : ℕ := a (rowStart n + k - 1)

/-- The row in which column k begins. -/
noncomputable def firstRow (k : ℕ) : ℕ := sInf {n : ℕ | k ≤ rowLen n}

/-- A063787(m) for m >= 1. -/
def b (m : ℕ) : ℕ := (Nat.digits 2 (m - 1)).count 1 + 1

theorem main :
    (∀ k : ℕ, 1 < k → (∃ j : ℕ, k = 2 ^ j) →
      ∀ m : ℕ, T (firstRow k + m) k = m + 1) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, T (firstRow k + m) k = T (firstRow k) k + m) ∧
    (∀ n : ℕ, 0 < n → ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (n - 1) → T n k = b (2 ^ (n - 1) - k + 1)) := by
  sorry

end OMA.S_oeis_a290251
