import OMAStatements.S_oeis_a348511
import Mathlib

/-! Disproof of the squarefreeness conjecture in OEIS A348511.

A348511 lists the k for which some iterate of the prime shift (A003961) starting at k equals
2 k + 1; the conjecture says that 4 is the only term that is not squarefree.

The number k = 33045325117325 = 5^2 * 541 * 599 * 877 * 4651 is not squarefree, it is not 4,
and already one prime shift gives 7^2 * 547 * 601 * 881 * 4657 = 66090650234651 = 2 * k + 1.
(The next primes after 5, 541, 599, 877, 4651 are 7, 547, 601, 881, 4657.)
So k is a term of A348511 (and of its subsequence A348514) that is divisible by 25.

The prime shift is completely multiplicative on nonzero arguments, because it is the product of
`nextPrime p ^ e` over the factorization, and the factorization of a product is the sum of the
factorizations. This reduces the computation to the five prime powers.

The counterexample was found by a computer search: for a candidate cofactor m with
shift(m) < 2 m, the last prime P and its gap g must satisfy P * (2 m - shift(m)) = g * shift(m) - 1.

Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)
-/

namespace OMA.S_oeis_a348511

lemma primeShift_eq (n : ℕ) :
    primeShift n = n.factorization.prod (fun p e => nextPrime p ^ e) := by
  unfold primeShift
  rw [Finsupp.prod, Nat.support_factorization]

lemma primeShift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeShift (a * b) = primeShift a * primeShift b := by
  rw [primeShift_eq, primeShift_eq, primeShift_eq, Nat.factorization_mul ha hb,
    Finsupp.prod_add_index']
  · intro p
    simp
  · intro p e₁ e₂
    exact pow_add _ _ _

lemma primeShift_prime_pow {p e : ℕ} (hp : p.Prime) :
    primeShift (p ^ e) = nextPrime p ^ e := by
  rw [primeShift_eq, hp.factorization_pow, Finsupp.prod_single_index]
  simp

lemma primeShift_prime {p : ℕ} (hp : p.Prime) : primeShift p = nextPrime p := by
  have h := primeShift_prime_pow (e := 1) hp
  simpa using h

lemma nextPrime_eq {p q : ℕ} (hq : q.Prime) (hlt : p < q)
    (hbetween : ∀ n : ℕ, p < n → n < q → ¬ n.Prime) : nextPrime p = q := by
  unfold nextPrime
  rw [Nat.find_eq_iff]
  refine ⟨⟨hlt, hq⟩, ?_⟩
  intro n hn h
  exact hbetween n h.1 hn h.2

lemma nextPrime_5 : nextPrime 5 = 7 := by
  apply nextPrime_eq (by norm_num) (by norm_num)
  intro n h1 h2
  interval_cases n
  all_goals norm_num

lemma nextPrime_541 : nextPrime 541 = 547 := by
  apply nextPrime_eq (by norm_num) (by norm_num)
  intro n h1 h2
  interval_cases n
  all_goals norm_num

lemma nextPrime_599 : nextPrime 599 = 601 := by
  apply nextPrime_eq (by norm_num) (by norm_num)
  intro n h1 h2
  interval_cases n
  all_goals norm_num

lemma nextPrime_877 : nextPrime 877 = 881 := by
  apply nextPrime_eq (by norm_num) (by norm_num)
  intro n h1 h2
  interval_cases n
  all_goals norm_num

lemma nextPrime_4651 : nextPrime 4651 = 4657 := by
  apply nextPrime_eq (by norm_num) (by norm_num)
  intro n h1 h2
  interval_cases n
  all_goals norm_num

lemma primeShift_counterexample : primeShift 33045325117325 = 2 * 33045325117325 + 1 := by
  have hk : (33045325117325 : ℕ) = 5 ^ 2 * (541 * (599 * (877 * 4651))) := by norm_num
  have h5 : Nat.Prime 5 := by norm_num
  have h541 : Nat.Prime 541 := by norm_num
  have h599 : Nat.Prime 599 := by norm_num
  have h877 : Nat.Prime 877 := by norm_num
  have h4651 : Nat.Prime 4651 := by norm_num
  rw [hk, primeShift_mul (by norm_num) (by norm_num), primeShift_mul (by norm_num) (by norm_num),
    primeShift_mul (by norm_num) (by norm_num), primeShift_mul (by norm_num) (by norm_num),
    primeShift_prime_pow h5, primeShift_prime h541, primeShift_prime h599, primeShift_prime h877,
    primeShift_prime h4651, nextPrime_5, nextPrime_541, nextPrime_599, nextPrime_877,
    nextPrime_4651]
  norm_num

end OMA.S_oeis_a348511

open OMA.S_oeis_a348511 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348511.main) := by
  intro h
  have hsq : Squarefree (33045325117325 : ℕ) :=
    h 33045325117325 (by norm_num) (by norm_num) ⟨1, by simpa using primeShift_counterexample⟩
  have hunit : IsUnit (5 : ℕ) := hsq 5 (by norm_num)
  rw [Nat.isUnit_iff] at hunit
  norm_num at hunit
