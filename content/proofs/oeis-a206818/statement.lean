import Mathlib

/-!
# A206818: Position of n+(n+1)/log(n+1) in the joint ranking of {j+pi(j)} and {k+(k+1)/log(k+1)}.

Source: https://oeis.org/A206818 (the identical comment is on its complement A206815)
Credit: @rantech-za

Comment (Clark Kimberling, Feb 17 2012): the sequences A206815, A206818, A206827, A206828
illustrate the closeness of {j+pi(j)} to {k+(k+1)/log(k+1)}, as suggested by the prime number
theorem and the conjecture that all the terms of A206827 and A206828 are in the set {1,2,3}.

Reading of the A-numbers. The OEIS entries that now carry the numbers A206827 and A206828 are
unrelated sequences (counts of solutions of congruences, Feb 15 2012) whose data contain 0, 8, 9,
11 and 37, so the literal reading is refuted by their own data. The Mathematica program of A206815
and A206818 labels as A206827 and A206828 the first differences d1(n) = p(1,n+1) - p(1,n) and
d2(n) = p(2,n+1) - p(2,n) of the two position sequences A206815 and A206818, and the comment is
about the closeness of the two sets. We state the conjecture for those two difference sequences,
for every n >= 1 (the bound z = 500 in the program is only a computation cutoff).

Conventions: j and k range over the positive integers (offset 1, as in the program); pi is
Nat.primeCounting (number of primes <= j); log is the natural logarithm. The position of a real
number v of the union is its rank in the increasingly sorted union of the two sets, that is, the
number of elements of the union that are <= v (Sort[Union[...]] removes duplicates, as a set union
does).
-/

namespace OMA.S_oeis_a206818

open Real

/-- The first set: j + pi(j) for j >= 1. -/
def f1 (j : ℕ) : ℝ := (j : ℝ) + (Nat.primeCounting j : ℝ)

/-- The second set: k + (k+1)/log(k+1) for k >= 1. -/
noncomputable def f2 (k : ℕ) : ℝ := (k : ℝ) + ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1)

/-- The union {j + pi(j) : j >= 1} ∪ {k + (k+1)/log(k+1) : k >= 1}. -/
def U : Set ℝ := {x | (∃ j : ℕ, 1 ≤ j ∧ f1 j = x) ∨ (∃ k : ℕ, 1 ≤ k ∧ f2 k = x)}

/-- Position of v in the joint ranking: the number of elements of the union that are <= v. -/
noncomputable def pos (v : ℝ) : ℕ := {x ∈ U | x ≤ v}.ncard

/-- A206815(n): position of n + pi(n) in the joint ranking. -/
noncomputable def p1 (n : ℕ) : ℕ := pos (f1 n)

/-- A206818(n): position of n + (n+1)/log(n+1) in the joint ranking. -/
noncomputable def p2 (n : ℕ) : ℕ := pos (f2 n)

/-- d1(n) = A206815(n+1) - A206815(n) (labelled A206827 in the program). -/
noncomputable def d1 (n : ℕ) : ℤ := (p1 (n + 1) : ℤ) - (p1 n : ℤ)

/-- d2(n) = A206818(n+1) - A206818(n) (labelled A206828 in the program). -/
noncomputable def d2 (n : ℕ) : ℤ := (p2 (n + 1) : ℤ) - (p2 n : ℤ)

/-- Conjecture (Kimberling): every term of both difference sequences lies in {1,2,3}. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → d1 n = 1 ∨ d1 n = 2 ∨ d1 n = 3) ∧
    (∀ n : ℕ, 1 ≤ n → d2 n = 1 ∨ d2 n = 2 ∨ d2 n = 3) := by
  sorry

end OMA.S_oeis_a206818
