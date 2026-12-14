import Mathlib

/-!
# OEIS A347140: a tag automaton

Source: https://oeis.org/A347140
Credit: Sudharsan Rajendiran

Start with a positive integer `K`, written in decimal (with `K = 1..9` written as `01..09`). At each
step, add the first two digits of the current state, append the decimal digits of the sum at the
end, and remove the first digit. `a(K)` is the number of steps until the digit string of `K`
reappears in the full (unerased) string, and `a(K) = 0` if it never reappears. Hans Havermann
conjectured (Aug 21 2021) that `a(K) = 0` whenever the string of `K` contains one of the substrings
00, 20, 30, 40, 50, 60, 70, 80, 90, 132, 232, 356, 358, 532, 534, 632, 634, 635, 656, 732, 734,
832, 834, 835, 932, 934, 935, 958.

Conventions: digit strings are lists of digits, most significant first. The automaton state is the
pair (full string written so far, current state). `K` reappears iff its string occurs as a
contiguous block (`List.IsInfix`) of the full string with the first digit dropped (i.e. at a
position other than the initial one); this matches the worked examples `a(9) = 4` and `a(1) = 35`.
So the conjecture says that for such `K` no full string ever contains a second occurrence.
-/

namespace OMA.S_oeis_a347140

/-- The starting digit string of `K`: two digits `0, K` if `K < 10`, else the decimal digits. -/
def str (K : ℕ) : List ℕ := if K < 10 then [0, K] else (Nat.digits 10 K).reverse

/-- The digits (most significant first) of the sum of the first two digits of the state. -/
def app (s : List ℕ) : List ℕ :=
  match s with
  | d1 :: d2 :: _ => if d1 + d2 = 0 then [0] else (Nat.digits 10 (d1 + d2)).reverse
  | _ => []

/-- One step on (full string, current state): append the sum digits to both, drop the first digit
of the state. -/
def step (p : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (p.1 ++ app p.2, (p.2 ++ app p.2).tail)

/-- The forbidden substrings of Havermann's conjecture. -/
def pats : List (List ℕ) :=
  [[0, 0], [2, 0], [3, 0], [4, 0], [5, 0], [6, 0], [7, 0], [8, 0], [9, 0],
   [1, 3, 2], [2, 3, 2], [3, 5, 6], [3, 5, 8], [5, 3, 2], [5, 3, 4], [6, 3, 2], [6, 3, 4],
   [6, 3, 5], [6, 5, 6], [7, 3, 2], [7, 3, 4], [8, 3, 2], [8, 3, 4], [8, 3, 5], [9, 3, 2],
   [9, 3, 4], [9, 3, 5], [9, 5, 8]]

/-- If the string of `K` contains a forbidden substring, then `K` never reappears, i.e.
`a(K) = 0`. -/
theorem main : ∀ K : ℕ, 1 ≤ K → (∃ p ∈ pats, p <:+: str K) →
    ∀ m : ℕ, ¬ str K <:+: ((step^[m] (str K, str K)).1.drop 1) := by
  sorry

end OMA.S_oeis_a347140
