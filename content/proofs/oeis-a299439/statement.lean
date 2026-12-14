import Mathlib

/-!
# A299439: a(n) is the smallest number k such that there exists n numbers in the range [1..k]
whose product is equal to its sum.

Source: https://oeis.org/A299439
Credit: @Squee451

Data (offset 1): 1, 2, 3, 4, 2, 6, 4, 3, 5, 4, 4, 2, 3, 5, 8, 6, 5, 4, 3, 7, 3, 8, 5, 24, 4, 4, 2, ...

The entry's comments (Chai Wah Wu): Numbers n such that a(n) = n: 1, 2, 3, 4, 6, 24, 114, 174,
444, ... Conjecture: the next number for which a(n) = n is 4354 (see A299438).

So the conjecture is: a(4354) = 4354, and a(n) ≠ n for every n with 444 < n < 4354.

Conventions.
* The n numbers may repeat (the entry's examples: n = 5: (1, 1, 2, 2, 2)). They are given as a
  function `Fin n → ℕ` with values in `[1, k]`, as in the statement of the companion entry A299438.
* `a(n) = m` is written `IsLeast {k | Represents k n} m`.

Note. As written the conjecture is false: for n = 4354 the numbers 1 (4352 times), 4 and 1452 have
sum 4352 + 4 + 1452 = 5808 and product 4 * 1452 = 5808, so a(4354) ≤ 1452. (More generally n - 2
ones together with x and y work whenever (x-1)(y-1) = n-1, and 4353 = 3 * 1451.) The statement is
the literal conjecture.
-/

namespace OMA.S_oeis_a299439

/-- There are `n` numbers in the range `[1..k]` whose product equals their sum. -/
def Represents (k n : ℕ) : Prop :=
  ∃ v : Fin n → ℕ, (∀ j, 1 ≤ v j ∧ v j ≤ k) ∧ ∏ j, v j = ∑ j, v j

theorem main :
    IsLeast {k : ℕ | Represents k 4354} 4354 ∧
    ∀ n : ℕ, 444 < n → n < 4354 → ¬ IsLeast {k : ℕ | Represents k n} n := by
  sorry

end OMA.S_oeis_a299439
