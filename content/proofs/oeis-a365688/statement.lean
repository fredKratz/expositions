import Mathlib

/-!
# A365688: Primitive solutions k to k^2 = u^4 + v^4 + w^4, with u, v, w > 0.

Source: https://oeis.org/A365688
Credit: @xor2k

Jon E. Schoenfield (Sep 28 2023), in the comment section of A365688, after proving that
k mod 40 = 1, 9, 31, or 39, that exactly two of u,v,w are even and that exactly two of u,v,w are
divisible by 5:
  Conjectures:
  (1) k mod 8 = 1 (hence k mod 40 is 1 or 9).
  (2) Of u,v,w, the two even numbers are divisible by 4.

Conventions:
* As in the entry, a solution is primitive if gcd(u,v,w) = 1, and u, v, w are positive integers
  (k is then a positive integer too; here k is a natural number).
* Both conjectures are stated together, as a claim about every primitive solution (k,u,v,w); the
  list of the values k (the sequence itself) is not needed and is not indexed.
* Conjecture (1) is stated with its consequence: k mod 8 = 1 and k mod 40 is 1 or 9.
* Conjecture (2) speaks of the two even numbers among u,v,w; it is stated in full as: exactly one
  of u,v,w is odd and the other two are divisible by 4 (the three cases name the odd one). That
  exactly two are even is proved in the comment itself; it is included so that the phrase
  the two even numbers has its literal meaning.

Numerical check: a brute force search over 1 <= u <= v <= w <= 1780 with gcd(u,v,w) = 1 (complete
for k <= 3168400) finds exactly 30 solutions, with k = 481, 24961, 28721, 65441, 69121, 113241,
345761, 362401, 384161, 530881, 620321, 854401, 882889, 909321, 1094481, 1163249, 1305281, 1697761,
1855841, 2074281, ..., 3151281; compared with DATA: identical for all 30 terms. The first solutions
are (481,12,15,20), (24961,60,65,156), (28721,60,135,148); all 30 satisfy both conjectures.
-/

namespace OMA.S_oeis_a365688

/-- Schoenfield's conjectures (1) and (2) for every primitive solution of k^2 = u^4 + v^4 + w^4
in positive integers. -/
theorem main : ∀ k u v w : ℕ, 0 < u → 0 < v → 0 < w → Nat.gcd (Nat.gcd u v) w = 1 →
    k ^ 2 = u ^ 4 + v ^ 4 + w ^ 4 →
    k % 8 = 1 ∧ (k % 40 = 1 ∨ k % 40 = 9) ∧
      ((Odd u ∧ 4 ∣ v ∧ 4 ∣ w) ∨ (4 ∣ u ∧ Odd v ∧ 4 ∣ w) ∨ (4 ∣ u ∧ 4 ∣ v ∧ Odd w)) := by
  sorry

end OMA.S_oeis_a365688
