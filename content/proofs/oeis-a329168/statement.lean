import Mathlib

/-!
# A329168: Numbers m that divide 4^(m + 1) + 1 (the chain conjecture; it is FALSE)

Source: https://oeis.org/A329168
Credit: @xor2k

Jinyuan Wang (Nov 16 2019), in the comment section of A329168:
  Conjecture: For k > 1, if f(1) = p(1) equals one of the prime factors of k^2 + 1, p(i+1) equals
  one of the prime factors of k^(f(i)+1) + 1 greater than p(i), f(i+1) = f(i)*p(i+1), then
  k^(f(i) + 1) == -1 (mod f(i)) for all integers i. (Especially in this sequence, k = 4, so
  {f(i)} can be 17, 4097, 4298117633, ...)

The conjecture is false, and `main` below states it as written; the deliverable is a disproof.
Counterexample used: k = 8, p(1) = 13 (8^2 + 1 = 5 * 13), p(2) = 29 (a prime factor of 8^14 + 1,
in fact the smallest one above 13), p(3) = 37 (a prime factor of 8^378 + 1, the smallest one
above 29), so f(1) = 13, f(2) = 377, f(3) = 13949, and 8^13950 mod 13949 = 11062, not 13948
(8^13950 is 12 mod 13 and 13 mod 29). The claim always holds for i = 1 and i = 2 and fails
first at i = 3.

Conventions and reading choices:
* k ranges over all integers greater than 1, as the sentence says (For k > 1); the remark in
  parentheses only specializes to k = 4. In the case k = 4 the claim fails as well:
  p = 17, 433, 26177 (433 divides 4^18 + 1, 26177 divides 4^7362 + 1), f(3) = 192688897 and
  4^(f(3)+1) mod f(3) = 76541547; f(2) = 7361 is a term of A329168 and 192688897 is not.
* one of the prime factors is read as an arbitrary choice: the claim is for every chain. The
  counterexample chain 13, 29, 37 for k = 8 also takes the smallest admissible prime at each
  step, so the claim fails too under the reading that p(i+1) is the smallest prime factor of
  k^(f(i)+1) + 1 greater than p(i). (Other failures of that reading: k = 2 with 5, 13, 397, 409;
  k = 10 with 101, 409, 541; and for k = 4 itself the smallest-prime chain 17, 241, 1049089,
  33975937 fails at i = 4, the residue of 4^(f(4)+1) modulo 1049089 being 382049.)
* A chain is given by its first n members: p, f are functions on the naturals of which only the
  values at 1, ..., n are constrained, and the conclusion is claimed for 1 ≤ i ≤ n. The
  congruence for f(i) involves only p(1), ..., p(i), so nothing is lost; moreover every finite
  chain extends to an infinite one (by Zsigmondy's theorem k^(f(i)+1) + 1 has a prime factor
  that is 1 modulo 2(f(i)+1), hence greater than p(i)), so the reading with infinite chains is
  equivalent.
* for all integers i means for all i ≥ 1 (the indices of the chain). The congruence is stated
  in the integers.
* The other conjecture of the same comment section (infinitely many solutions m for every k)
  is a separate statement and is not included.

Numerical check (Python, pow with modulus): the four chains above were verified (primality,
divisibility, strict increase, minimality where claimed) and the final residues computed.
The sequence A329168 itself is not defined here; from the DATA of the entry (1, 17, 4097, 7361,
85073, 658529, ...) only the facts that 4097 = 17 * 241 and 7361 = 17 * 433 are terms were
compared with the chain values f(2) for k = 4: identical.
-/

namespace OMA.S_oeis_a329168

/-- Wang's chain conjecture as written (false; k = 8, p = 13, 29, 37 is a counterexample). -/
theorem main : ∀ k : ℕ, 1 < k → ∀ (n : ℕ) (p f : ℕ → ℕ),
    f 1 = p 1 → (p 1).Prime → p 1 ∣ k ^ 2 + 1 →
    (∀ i : ℕ, 1 ≤ i → i < n →
      (p (i + 1)).Prime ∧ p (i + 1) ∣ k ^ (f i + 1) + 1 ∧ p i < p (i + 1) ∧
        f (i + 1) = f i * p (i + 1)) →
    ∀ i : ℕ, 1 ≤ i → i ≤ n → (k : ℤ) ^ (f i + 1) ≡ -1 [ZMOD (f i : ℤ)] := by
  sorry

end OMA.S_oeis_a329168
