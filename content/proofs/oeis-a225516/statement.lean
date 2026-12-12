import Mathlib

/-!
# OEIS A225516: primes corresponding to terms of A225430

Source: https://oeis.org/A225516
Credit: @max-otc

Claim: the sequence a(n), n ≥ 1, is a permutation of all primes > 3.
Conventions: q m is the odd part of the digit sum of m^2. A225430 lists the m for which q m is
prime and has not occurred for any smaller m, in increasing order. a n is q at the n-th such m
(offset 1). 'Permutation' is stated as a bijection from {n ≥ 1} onto {p prime, p ≥ 5}.
-/

namespace OMA.S_oeis_a225516

/-- Odd part of the sum of decimal digits of m^2. -/
def q (m : ℕ) : ℕ :=
  let s := (Nat.digits 10 (m ^ 2)).sum
  s / 2 ^ (padicValNat 2 s)

/-- m is a term of A225430: q m is prime and first appears at m. -/
def isNew (m : ℕ) : Prop :=
  (q m).Prime ∧ ∀ k < m, q k ≠ q m

/-- A225516: a n is the prime q m at the n-th (1-indexed) term m of A225430. -/
noncomputable def a (n : ℕ) : ℕ := q (Nat.nth isNew (n - 1))

theorem main : Set.BijOn a (Set.Ici 1) {p : ℕ | p.Prime ∧ 5 ≤ p} := by
  sorry

end OMA.S_oeis_a225516
