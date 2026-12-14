import Mathlib

/-!
# OEIS A235146: least k needing n iterations of factor-and-reverse-bits to reach a cycle

Source: https://oeis.org/A235146
Credit: Sudharsan Rajendiran

A235027 reverses the bits of the odd prime divisors of n (with 2 -> 2) and multiplies them back
together (a(0) = 0, a(1) = 1). A235145(k) is the number of iterations of A235027 starting from k
before a fixed point or a cycle of length 2 is reached, and A235146(n) (offset 0) is the least k with
A235145(k) = n: 0, 19, 139, 719, 4793, 23773, ...

Antti Karttunen conjectured (Jan 2014) that the terms after 0 belong to the subset of the primes p in
A204219 (primes whose binary reversal is not prime) for which A056539(p) > p, where A056539 reverses
the bits of n and also complements them if the number of runs in the binary expansion of n (A005811)
is even. We state: for every n >= 1, the least k with A235145(k) = n is a prime whose binary reversal
is not prime and satisfies A056539(k) > k.

Conventions: A235145(k) is formalized as the preperiod of k under A235027, i.e. the least j such that
A235027^[j](k) is periodic (A235027^[j+m](k) = A235027^[j](k) for some m >= 1), which is what the
entry's PARI program computes. The least k is expressed with `IsLeast`, so no existence is assumed.
Binary reversal is `Nat.ofDigits 2 (Nat.digits 2 n).reverse`; runs are counted by `List.destutter`.
-/

namespace OMA.S_oeis_a235146

/-- Reverse the binary digits of n. -/
def revbits (n : ℕ) : ℕ := Nat.ofDigits 2 (Nat.digits 2 n).reverse

/-- A056539(n): reverse the bits of n, and also complement them if the run count of n is even. -/
def A056539 (n : ℕ) : ℕ :=
  if Even ((Nat.digits 2 n).destutter (· ≠ ·)).length then
    Nat.ofDigits 2 ((Nat.digits 2 n).reverse.map (fun b => 1 - b))
  else revbits n

/-- A235027(n): replace each odd prime divisor p of n by revbits p (keeping 2), with multiplicity. -/
def A235027 (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (if p = 2 then 2 else revbits p) ^ n.factorization p

/-- A235145(k): the number of iterations of A235027 from k before a cycle is reached. -/
noncomputable def A235145 (k : ℕ) : ℕ :=
  sInf {j : ℕ | ∃ m : ℕ, 1 ≤ m ∧ A235027^[j + m] k = A235027^[j] k}

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, IsLeast {k : ℕ | A235145 k = n} k →
      k.Prime ∧ ¬ (revbits k).Prime ∧ k < A056539 k := by
  sorry

end OMA.S_oeis_a235146
