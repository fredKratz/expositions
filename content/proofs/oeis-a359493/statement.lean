import Mathlib

/-!
# A359493: Numbers k such that the bottom entry in the ratio d(i)/d(i+1) triangle of the elements in the divisors of n, where d(1) < d(2) < ... < d(q) denote the divisors of k, is equal to 1.

Source: https://oeis.org/A359493
Credit: @sobrien032

Definition (Michel Lagneau, 2023; offset 1,2): for a positive integer `k`, the top row consists
of the positive divisors of `k` in increasing order. The name's `n` and `k` refer to the same
input, as in the worked examples at 100 and 6 and the revision history's definition for `k > 0`.
Each new row takes the rational quotient of the left entry by the right entry of each adjacent
pair in the preceding row. For `q` divisors there are `q - 1` such steps, leaving the singleton
bottom row. For `k = 1`, the top row `[1]` is also the bottom row. A359493 lists the qualifying
`k` in increasing order, starting with 1. The second offset component gives the index of the
first term greater than 1, namely 4. The optional bottom entry is used for the empty list at
`k = 0`, which is outside the sequence's domain.

A124581 (offset 1,1) lists the abundant cubes in increasing order, starting with 216. An abundant
cube is a positive integer cube whose positive proper divisors, excluding the number itself,
sum to more than the cube. The second offset component is 1 because 216 is already greater
than 1. Both sequences are represented by membership predicates because the conjecture is
about which values occur, with no restriction on their positions.

"Observation according to a comment by Bernard Schott: 216, 1000, 1728, 2744, 5832, ... are the first terms of A124581 (abundant cubes), hence the following conjecture: terms in A124581 do not belong to this sequence."

The entry also separately states that A359493 is a subsequence of A001597 (perfect powers),
with 216, 1000, and 1728 absent from A359493. That comment supplies context for the conjecture.
-/

namespace OMA.S_oeis_a359493

/-- The positive divisors in increasing order, viewed as rational numbers. -/
def divisorRow (k : ℕ) : List ℚ :=
  k.divisors.sort.map (fun d : ℕ => (d : ℚ))

/-- Take the specified number of adjacent left-over-right quotient steps. -/
def ratioRow : ℕ → List ℚ → List ℚ
  | 0, row => row
  | steps + 1, row => ratioRow steps (List.zipWith (· / ·) row row.tail)

/-- The sole entry in the final row for a positive input. -/
def bottom (k : ℕ) : Option ℚ :=
  let row := divisorRow k
  (ratioRow (row.length - 1) row).head?

/-- A359493 lists the positive inputs whose bottom entry is 1. -/
def IsA359493 (k : ℕ) : Prop := 0 < k ∧ bottom k = some 1

/-- A124581 lists the positive cubes that are themselves abundant. -/
def IsA124581 (k : ℕ) : Prop := (∃ m : ℕ, 0 < m ∧ k = m ^ 3) ∧ k.Abundant

/-- No term of A124581 occurs in A359493. -/
theorem main : ∀ k : ℕ, IsA124581 k → ¬ IsA359493 k := by
  sorry

end OMA.S_oeis_a359493
