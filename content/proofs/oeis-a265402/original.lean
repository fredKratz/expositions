import OMAStatements.S_oeis_a265402
import Mathlib

/-!
# A265402: complete assembly of the gcd characterization

Source: https://oeis.org/A265402 (Chai Wah Wu, October 2026).
Assembly: asternberg (Codex).
The root reduction is MattGaiser's A265402.R1; the small-support reduction is
by theterabites. The Lucas/Kummer proof of R1.H2 is amp2600's merged PR #39310.
The remaining CRT argument is leapingturtlefrog's PR #164072, head
194072c95ea69742900c2655e8ae80b6136c7aba. That argument handles three or more
prime factors, so it supplies both support-cardinality steps at once.
All donor arguments are retained below. This is a full reduction-tree assembly;
no independent discovery or priority over the donor authors is claimed.
-/


-- Reduction oeis-a265402.R1 of A265402: gcd_{k=1..n-1} C(2n,2k) = n iff n is prime and 2n-1 is not a prime power.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: for 2n-1 = q^e the prime q divides every C(2n,2k), so the gcd is not n; for a prime n with
-- 2n-1 not a prime power the gcd is exactly n (Lucas: C(q^a r, q^a) = r mod q). What is left is the composite
-- case. By Kummer/Lucas, n dividing every C(2n,2k) forces 2n = p + p^s for each prime p dividing n (H2), and the
-- remaining exponential Diophantine question (H1) has, below 2n = 10^20, only the solution n = 15 (2n-1 = 29).

namespace OMA.R_oeis_a265402_R1

-- Diophantine core: a composite n with 2n = p + p^s (s >= 2) for every prime p dividing n has 2n-1 a prime power.
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) → IsPrimePow (2 * n - 1)

-- Kummer step: if a composite n divides every C(2n,2k) (1 <= k <= n-1), then 2n = p + p^s (s >= 2) for each prime p | n.
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime →
    (∀ k ∈ Finset.Icc 1 (n - 1), n ∣ (2 * n).choose (2 * k)) →
      ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s

lemma gcd_dvd_two (n : ℕ) (hn : 2 ≤ n) :
    (Finset.Icc 1 (n - 1)).gcd (fun k => (2 * n).choose (2 * k)) ∣ n * (2 * n - 1) := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
  have h := Finset.gcd_dvd (f := fun k => (2 * n).choose (2 * k)) h1
  have hc : (2 * n).choose (2 * 1) = n * (2 * n - 1) := by
    rw [Nat.choose_two_right]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : 2 * (m + 1) * (2 * (m + 1) - 1) = 2 * ((m + 1) * (2 * (m + 1) - 1)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  simpa [hc] using h

-- If 2n-1 = q^e then q divides every C(2n,2k), 1 <= k <= n-1.
lemma prime_dvd_choose_of_pow (n q e k : ℕ) (hq : q.Prime) (he : q ^ e = 2 * n - 1)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) : q ∣ (2 * n).choose (2 * k) := by
  have hn2 : 2 * n = q ^ e + 1 := by omega
  have hk : 2 * k = (2 * k - 1) + 1 := by omega
  rw [hn2, hk, Nat.choose_succ_succ]
  apply dvd_add
  · exact hq.dvd_choose_pow (by omega) (by omega)
  · apply hq.dvd_choose_pow (by omega)
    intro h
    -- q^e = 2n-1 is odd while 2k is even
    omega

lemma not_isPrimePow_of_gcd_eq (n : ℕ) (hn : 2 ≤ n)
    (hG : (Finset.Icc 1 (n - 1)).gcd (fun k => (2 * n).choose (2 * k)) = n) :
    ¬ IsPrimePow (2 * n - 1) := by
  rw [isPrimePow_nat_iff]
  rintro ⟨q, e, hq, he0, he⟩
  have hqG : q ∣ (Finset.Icc 1 (n - 1)).gcd (fun k => (2 * n).choose (2 * k)) := by
    apply Finset.dvd_gcd
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact prime_dvd_choose_of_pow n q e k hq he hk.1 hk.2
  rw [hG] at hqG
  have hqm : q ∣ 2 * n - 1 := by rw [← he]; exact dvd_pow_self q (by omega)
  have h2n : q ∣ 2 * n := Dvd.dvd.mul_left hqG 2
  have : q ∣ 2 * n - (2 * n - 1) := Nat.dvd_sub h2n hqm
  rw [show 2 * n - (2 * n - 1) = 1 by omega] at this
  exact hq.one_lt.ne' (Nat.dvd_one.mp this)

-- The identity 2n * C(2n-1, j-1) = C(2n, j) * j.
lemma choose_identity (n j : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) :
    2 * n * (2 * n - 1).choose (j - 1) = (2 * n).choose j * j := by
  have := Nat.add_one_mul_choose_eq (2 * n - 1) (j - 1)
  rwa [show 2 * n - 1 + 1 = 2 * n by omega, show j - 1 + 1 = j by omega] at this

-- Lucas: C(q^a r, q^a) = r (mod q).
lemma choose_pow_mul_modEq (q : ℕ) (hq : q.Prime) (r : ℕ) :
    ∀ a : ℕ, (q ^ a * r).choose (q ^ a) ≡ r [MOD q] := by
  haveI := Fact.mk hq
  intro a
  induction a with
  | zero => simpa using Nat.ModEq.refl r
  | succ a ih =>
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := q ^ (a + 1) * r)
      (k := q ^ (a + 1)) (p := q)
    have h1 : q ^ (a + 1) * r % q = 0 := by
      rw [pow_succ]; exact Nat.mod_eq_zero_of_dvd ⟨q ^ a * r, by ring⟩
    have h2 : q ^ (a + 1) % q = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self q (by omega))
    have h3 : q ^ (a + 1) * r / q = q ^ a * r := by
      rw [pow_succ, show q ^ a * q * r = q * (q ^ a * r) by ring]
      exact Nat.mul_div_cancel_left _ hq.pos
    have h4 : q ^ (a + 1) / q = q ^ a := by
      rw [pow_succ]; exact Nat.mul_div_cancel _ hq.pos
    rw [h1, h2, h3, h4, Nat.choose_zero_right, one_mul] at hl
    exact hl.trans ih

lemma gcd_coprime (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ IsPrimePow (2 * n - 1)) :
    Nat.Coprime ((Finset.Icc 1 (n - 1)).gcd (fun k => (2 * n).choose (2 * k))) (2 * n - 1) := by
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro q hq hqm hqG
  set m := 2 * n - 1 with hm
  have hm0 : m ≠ 0 := by omega
  set a := m.factorization q with ha
  have ha1 : 1 ≤ a := (hq.dvd_iff_one_le_factorization hm0).mp hqm
  set Q := q ^ a with hQ
  have hQm : Q ∣ m := Nat.ordProj_dvd m q
  obtain ⟨r, hr⟩ := hQm
  have hcop : Nat.Coprime q (m / Q) := Nat.coprime_ordCompl hq hm0
  have hrQ : m / Q = r := by
    rw [hr]; exact Nat.mul_div_cancel_left r (by rw [hQ]; exact pow_pos hq.pos a)
  rw [hrQ] at hcop
  have hQne : Q ≠ m := by
    intro h
    apply hnp
    rw [isPrimePow_nat_iff]
    exact ⟨q, a, hq, by omega, h⟩
  have hr2 : 2 ≤ r := by
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r
      · omega
      · exact absurd (by rw [hr, mul_one]) hQne
    · exact h
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ hq.pos
  have hQodd : Q % 2 = 1 := by
    rcases Nat.even_or_odd Q with h | h
    · exfalso
      have : 2 ∣ m := hr ▸ Dvd.dvd.mul_right (even_iff_two_dvd.mp h) r
      omega
    · exact Nat.odd_iff.mp h
  have hQle : 2 * Q ≤ m := by rw [hr]; nlinarith
  set k := (Q + 1) / 2 with hk
  have hk2 : 2 * k = Q + 1 := by omega
  have hkmem : k ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hqC : q ∣ (2 * n).choose (2 * k) := hqG.trans (Finset.gcd_dvd hkmem)
  have hid := choose_identity n (2 * k) (by omega) (by omega)
  rw [show 2 * k - 1 = Q by omega] at hid
  have hq2 : q ∣ 2 * n * (2 * n - 1).choose Q := by
    rw [hid]; exact Dvd.dvd.mul_right hqC _
  have hqn : ¬ q ∣ 2 * n := by
    intro h
    have : q ∣ 2 * n - (2 * n - 1) := Nat.dvd_sub h hqm
    rw [show 2 * n - (2 * n - 1) = 1 by omega] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  have hqc : q ∣ m.choose Q := (hq.dvd_mul.mp hq2).resolve_left hqn
  have hmod := choose_pow_mul_modEq q hq r a
  rw [← hQ, ← hr] at hmod
  have : q ∣ r := (Nat.modEq_zero_iff_dvd.mp ((hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqc))))
  exact absurd (Nat.Coprime.coprime_dvd_right this hcop |>.symm) (by
    rw [Nat.coprime_self]; exact hq.one_lt.ne')

lemma gcd_eq_of_prime (p : ℕ) (hp : p.Prime) (hnp : ¬ IsPrimePow (2 * p - 1)) :
    (Finset.Icc 1 (p - 1)).gcd (fun k => (2 * p).choose (2 * k)) = p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp3 : p ≠ 2 := by
    rintro rfl; exact hnp (Nat.prime_three.isPrimePow : IsPrimePow 3)
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp3
    · exact h
  have hpG : p ∣ (Finset.Icc 1 (p - 1)).gcd (fun k => (2 * p).choose (2 * k)) := by
    apply Finset.dvd_gcd
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hid := choose_identity p (2 * k) (by omega) (by omega)
    have h1 : p ∣ (2 * p).choose (2 * k) * (2 * k) := by
      rw [← hid]; exact Dvd.dvd.mul_right (dvd_mul_left p 2) _
    rcases hp.dvd_mul.mp h1 with h | h
    · exact h
    · exfalso
      rcases hp.dvd_mul.mp h with h' | h'
      · have := Nat.le_of_dvd (by norm_num) h'; omega
      · have := Nat.le_of_dvd (by omega) h'; omega
  have hGd := gcd_dvd_two p hp2
  have hcop := gcd_coprime p hp2 hnp
  have : (Finset.Icc 1 (p - 1)).gcd (fun k => (2 * p).choose (2 * k)) ∣ p :=
    hcop.dvd_of_dvd_mul_right hGd
  exact Nat.dvd_antisymm this hpG

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a265402.main := by
  intro h1 h2 n hn
  constructor
  · intro hG
    have hn2 : 2 ≤ n := by
      rcases Nat.lt_or_ge n 2 with h | h
      · have : n = 1 := by omega
        subst this
        simp at hG
      · exact h
    have hnpp := not_isPrimePow_of_gcd_eq n hn2 hG
    refine ⟨?_, hnpp⟩
    by_contra hnp
    apply hnpp
    apply h1 n (by omega) hnp
    apply h2 n (by omega) hnp
    intro k hk
    have hd := Finset.gcd_dvd (f := fun k => (2 * n).choose (2 * k)) hk
    rw [hG] at hd
    exact hd
  · rintro ⟨hp, hnp⟩
    exact gcd_eq_of_prime n hp hnp

end OMA.R_oeis_a265402_R1


-- Reduction oeis-a265402.R1.H1.R1 of step oeis-a265402.R1.H1
-- Credit: @theterabites
--
-- Split by the number r of distinct prime factors of n.
-- Proved here: the condition 2n = p + p^s (s >= 2) forbids p^2 | 2n, so n is odd and squarefree;
-- r = 1 is impossible, and r = 2 forces n = 15 (q^(t-1) = 2p - 1 < 2q gives q = 2p - 1, then
-- p | 4p - 3 gives p = 3), where 2n - 1 = 29 is prime.
-- H1: the case r = 3 (elementary: the largest prime s has s^g = 2pq - 1 < 2s^2, so g is 1 or 2,
--     and both cases lead to a contradiction).
-- H2: the case r >= 4 (the open Diophantine core; only n = 15 is known overall).

namespace OMA.R_oeis_a265402_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n.primeFactors.card = 3 →
    (∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) → IsPrimePow (2 * n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2 * n = p + p ^ s) → IsPrimePow (2 * n - 1)

lemma sq_not_dvd {n p s : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (h : 2 * n = p + p ^ s)
    (h2 : p ^ 2 ∣ 2 * n) : False := by
  have h3 : p ^ 2 ∣ p ^ s := pow_dvd_pow p hs
  have h4 : p ^ 2 ∣ p := by
    have h5 : p ^ 2 ∣ 2 * n - p ^ s := Nat.dvd_sub h2 h3
    rwa [h, Nat.add_sub_cancel] at h5
  have h6 := Nat.le_of_dvd hp.pos h4
  have h7 : p ^ 2 = p * p := sq p
  have h8 := hp.two_le
  nlinarith

lemma two_case {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hs : ∃ s : ℕ, 2 ≤ s ∧ 2 * (p * q) = p + p ^ s)
    (ht : ∃ t : ℕ, 2 ≤ t ∧ 2 * (p * q) = q + q ^ t) : p * q = 15 := by
  obtain ⟨s, hs2, hs⟩ := hs
  obtain ⟨t, ht2, ht⟩ := ht
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
  have hA : 2 * q = 1 + p ^ a := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [pow_succ] at hs
    linarith
  have hB : 2 * p = 1 + q ^ b := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [pow_succ] at ht
    linarith
  have hq2 := hq.two_le
  have hb : b = 1 := by
    by_contra hb
    have hb2 : 2 ≤ b := by omega
    have h1 : q ^ 2 ≤ q ^ b := Nat.pow_le_pow_right (by omega) hb2
    have h2 : q ^ 2 = q * q := sq q
    nlinarith
  subst hb
  rw [pow_one] at hB
  have hdvd : p ∣ p ^ a := dvd_pow_self p (by omega)
  have h4 : p ∣ p ^ a + 3 := ⟨4, by omega⟩
  have h3 : p ∣ 3 := (Nat.dvd_add_right hdvd).mp h4
  have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
  subst hp3
  have : q = 5 := by omega
  subst this
  rfl

theorem main : H1 → H2 → OMA.R_oeis_a265402_R1.H1 := by
  intro h1 h2 n hn hnp h
  have hn0 : n ≠ 0 := by omega
  have hsq : ∀ p : ℕ, p.Prime → p ^ 2 ∣ n → False := by
    intro p hp hpn
    obtain ⟨s, hs, hps⟩ := h p hp (dvd_trans (dvd_pow_self p (by norm_num)) hpn)
    exact sq_not_dvd hp hs hps (Dvd.dvd.mul_left hpn 2)
  rcases Nat.lt_or_ge n.primeFactors.card 3 with hc | hc
  · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    obtain ⟨m, rfl⟩ := hpn
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hnp (by simpa using hp)
    have hm0 : m ≠ 0 := by rintro rfl; simp at hn0
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
    obtain ⟨k, rfl⟩ := hqm
    have hpq : p ≠ q := by
      rintro rfl
      exact hsq p hp ⟨k, by ring⟩
    have hk : k = 1 := by
      by_contra hk1
      obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hk1
      obtain ⟨l, rfl⟩ := hrk
      have hrp : r ≠ p := by
        rintro rfl
        exact hsq r hr ⟨q * l, by ring⟩
      have hrq : r ≠ q := by
        rintro rfl
        exact hsq r hr ⟨p * l, by ring⟩
      have hsub : ({p, q, r} : Finset ℕ) ⊆ (p * (q * (r * l))).primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Nat.mem_primeFactors]
        refine ⟨?_, ?_, hn0⟩
        · rcases hx with rfl | rfl | rfl <;> assumption
        · rcases hx with rfl | rfl | rfl
          · exact ⟨q * (r * l), rfl⟩
          · exact ⟨p * (r * l), by ring⟩
          · exact ⟨p * q * l, by ring⟩
      have h3 : ({p, q, r} : Finset ℕ).card = 3 :=
        Finset.card_eq_three.mpr ⟨p, q, r, hpq, hrp.symm, hrq.symm, rfl⟩
      have := Finset.card_le_card hsub
      omega
    subst hk
    rw [mul_one] at h ⊢
    have hP := h p hp ⟨q, rfl⟩
    have hQ := h q hq ⟨p, by ring⟩
    have h15 : p * q = 15 := by
      rcases lt_or_gt_of_ne hpq with hlt | hlt
      · exact two_case hp hq hlt hP hQ
      · rw [show p * q = q * p from mul_comm p q] at hP hQ ⊢
        exact two_case hq hp hlt hQ hP
    rw [h15]
    exact (by norm_num : Nat.Prime 29).isPrimePow
  · rcases Nat.lt_or_ge n.primeFactors.card 4 with hc4 | hc4
    · exact h1 n (by omega) h
    · exact h2 n hc4 h

end OMA.R_oeis_a265402_R1_H1_R1

namespace FactoryA265402.CRT

-- Step oeis-a265402.R1.H1.R1.H2 of the Left to Solve reduction tree for OEIS A265402.
-- Conjecture (Chai Wah Wu, OEIS A265402, Oct 2026): gcd over 1 <= k < n of C(2n, 2k) equals n
--   exactly when n is prime and 2n - 1 is not a prime power. https://oeis.org/A265402
-- The reduction tree is MattGaiser's (oeis-a265402.R1) and theterabites' (oeis-a265402.R1.H1.R1,
--   which also gives `sq_not_dvd`, used below). This file proves its remaining open leaf.
-- Found and formalized with AI assistance.

/-!
# The case of at least three distinct prime factors

Step H2 asks that 2n - 1 be a prime power when n has at least four distinct prime factors and
every prime p dividing n has some s >= 2 with 2n = p + p^s. We show these hypotheses are
already inconsistent when n has at least three distinct prime factors (so the argument also
covers the reduction's H1; its comment calling H2 "the open Diophantine core" predates this proof).

By `sq_not_dvd` in the parent reduction `OMA.R_oeis_a265402_R1_H1_R1`, p^2 never divides 2n,
so n is squarefree, and n is odd (an even n would give 4 | 2n). Write w(p) = (2n/p)^2 and let
S be the sum of w(p) over the prime divisors of n. Then S/n^2 is a sum of terms 4/p^2 over odd
primes p, and comparison with 4/(2k+1)^2 < 1/k - 1/(k+1) gives S < n^2.
Modulo p^2 only w(p) survives. If every exponent s is at least 3, each w(p) is 1 modulo p^2,
so by the Chinese remainder theorem S ≡ 1 modulo n^2, contradicting 1 < S < n^2.
Otherwise exactly one prime P has s = 2 (x + x^2 is strictly increasing), and then
S ≡ 1 + 2P w(P) modulo n^2; the estimate `correction_lt` gives 1 + 2P w(P) < S < n^2,
so the two cannot be congruent. Hence no such n exists.
-/

namespace OMAProof.A265402Many

/-- The term `(2 * (n / p)) ^ 2` attached to a prime factor `p` of `n`. -/
def weight (n p : ℕ) : ℕ := (2 * (n / p)) ^ 2

/-- The sum `S` of `weight n p` over the prime factors `p` of `n`. -/
def total (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, weight n p

/-- Telescoping bound: `4 / (2 * k + 3) ^ 2 ≤ 1 / (k + 1) - 1 / (k + 2)`, summed over `k < m`. -/
lemma reciprocal_bound (m : ℕ) :
    (∑ k ∈ Finset.range m, (4 : ℚ) / (2 * (k : ℚ) + 3)^2) ≤ 1 - 1 / ((m : ℚ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : (4 : ℚ) / (2 * (m : ℚ) + 3)^2 ≤
        1 / ((m : ℚ) + 1) - 1 / ((m : ℚ) + 1 + 1) := by
      have hm : 0 ≤ (m : ℚ) := by positivity
      field_simp
      nlinarith
    linarith

/-- For positive odd n, the sum of the weights (2(n/p))² over its prime divisors is less
than n². After division by n², the bound follows by summing 4/(2k+1)² ≤ 1/k - 1/(k+1) over a
finite range starting at k = 1. -/
lemma total_lt {n : ℕ} (hn : 0 < n) (ho : Odd n) : total n < n ^ 2 := by
  have sub : n.primeFactors ⊆ (Finset.range n).image (fun k : ℕ => (2*k+3 : ℕ)) := by
    intro p hp
    have ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hle := Nat.le_of_dvd hn hd
    have hpne : p ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (he ▸ hd))
    have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two hpne)
    have := hpr.two_le
    exact Finset.mem_image.mpr ⟨(p-3)/2, Finset.mem_range.mpr (by omega), by omega⟩
  have hsum : (∑ p ∈ n.primeFactors, (4 : ℚ) / (p : ℚ)^2) < 1 := by
    calc
      _ ≤ ∑ p ∈ (Finset.range n).image (fun k : ℕ => (2*k+3 : ℕ)), (4 : ℚ) / (p : ℚ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Finset.range n, (4 : ℚ) / (2 * (k : ℚ) + 3)^2 := by
        rw [Finset.sum_image (fun a _ b _ hab => by omega)]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ 1 - 1 / ((n : ℚ) + 1) := reciprocal_bound n
      _ < 1 := sub_lt_self _ (by positivity)
  have eq : (total n : ℚ) = (∑ p ∈ n.primeFactors, (4 : ℚ) / (p : ℚ)^2) * (n : ℚ)^2 := by
    rw [total, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpr.pos
    simp only [weight, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_div hd (by positivity : (p : ℚ) ≠ 0)]
    field_simp
    ring
  have hh := mul_lt_mul_of_pos_right hsum (by positivity : (0 : ℚ) < (n : ℚ)^2)
  rw [← eq, one_mul] at hh
  exact_mod_cast hh

/-- The `q`-term vanishes modulo `p ^ 2` for prime factors `p ≠ q`. -/
lemma cross {n p q : ℕ} (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    weight n q ≡ 0 [MOD p^2] := by
  obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨qp, qd, _⟩ := Nat.mem_primeFactors.mp hq
  have hdiv : p ∣ n / q * q := by rwa [Nat.div_mul_cancel qd]
  have hd := (pp.dvd_mul.mp hdiv).resolve_right
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq pp qp).mp h))
  exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd (Dvd.dvd.mul_left hd 2) 2)

lemma total_mod {n p : ℕ} (hp : p ∈ n.primeFactors) : total n ≡ weight n p [MOD p^2] :=
  Nat.sum_modEq_single (fun h => False.elim (h hp)) (fun _ hq hne => cross hp hq hne.symm)

lemma crt_aux {a b : ℕ} (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime)
    (h : ∀ p ∈ t, a ≡ b [MOD p^2]) : a ≡ b [MOD ∏ p ∈ t, p^2] := by
  induction t using Finset.induction_on with
  | empty => simpa using (Nat.modEq_one : a ≡ b [MOD 1])
  | @insert p t hn ih =>
    rw [Finset.prod_insert hn]
    have hco : Nat.Coprime (p^2) (∏ q ∈ t, q^2) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.coprime_pow_primes 2 2 (ht p (by simp)) (ht q (by simp [hq]))
        (fun he => hn (he ▸ hq))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨h p (by simp), ih (fun q hq => ht q (by simp [hq])) (fun q hq => h q (by simp [hq]))⟩

lemma crt {n a b : ℕ} (hs : Squarefree n) (h : ∀ p ∈ n.primeFactors, a ≡ b [MOD p^2]) :
    a ≡ b [MOD n^2] := by
  have hh := crt_aux n.primeFactors (fun _ => Nat.prime_of_mem_primeFactors) h
  rwa [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hs] at hh

/-- If `2 * n = p + p ^ (e + 1)` and `p` is a prime factor of `n`, then
`2 * (n / p) = 1 + p ^ e`. -/
lemma quotient_eq {n p e : ℕ} (hp : p ∈ n.primeFactors) (h : 2*n = p + p^(e+1)) :
    2*(n/p) = 1 + p^e := by
  obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.eq_of_mul_eq_mul_right pp.pos
  rw [mul_assoc, Nat.div_mul_cancel pd, h, add_mul, one_mul, pow_succ]

/-- If `2 * n = p + p ^ s` with `s ≥ 3`, then `2 * (n / p) = 1 + p ^ (s - 1)`, so the `p`-term
is `1` modulo `p ^ 2`. -/
lemma ordinary_mod {n p s : ℕ} (hp : p ∈ n.primeFactors) (h : 2*n = p + p^s) (hs : 3 ≤ s) :
    weight n p ≡ 1 [MOD p^2] := by
  obtain ⟨k, rfl⟩ : ∃ k, s = (k+2)+1 := ⟨s-3, by omega⟩
  rw [weight, quotient_eq hp h]
  have hzero : p^(k+2) ≡ 0 [MOD p^2] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
  simpa using ((Nat.ModEq.refl 1).add hzero).pow 2

/-- If `2 * n = p + p ^ 2`, the `p`-term is `(1 + p) ^ 2 ≡ 1 + 2 * p`, which equals
`1 + 2 * p * weight n p` modulo `p ^ 2`. -/
lemma special_mod {n p : ℕ} (hp : p ∈ n.primeFactors) (h : 2*n = p+p^2) :
    weight n p ≡ 1 + 2*p*weight n p [MOD p^2] := by
  have he := quotient_eq (e := 1) hp h
  rw [weight, he, pow_one]
  apply Nat.modEq_of_dvd
  refine ⟨(2*(p:ℤ) + 3), ?_⟩
  push_cast
  ring

lemma two_other {n P : ℕ} (hc : 3 ≤ n.primeFactors.card) (hP : P ∈ n.primeFactors) :
    ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p < q ∧ p ≠ P ∧ q ≠ P := by
  have hcard := Finset.card_erase_of_mem hP
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Finset.one_lt_card.mp (show 1 < (n.primeFactors.erase P).card by omega)
  obtain ⟨hxP, hx⟩ := Finset.mem_erase.mp hx
  obtain ⟨hyP, hy⟩ := Finset.mem_erase.mp hy
  rcases lt_or_gt_of_ne hxy with hl | hl
  · exact ⟨x, hx, y, hy, hl, hxP, hyP⟩
  · exact ⟨y, hy, x, hx, hl, hyP, hxP⟩

/-- If `2 * n = P + P ^ 2` and `p < q` are two other prime factors, then
`P + 1 = 2 * (n / P) ≥ 2 * p * q ≥ 2 * p ^ 2 + 2 * p`, so `P > 2 * p ^ 2` and
`weight n p > 2 * P * weight n P`. Both are even, so `weight n p`, hence `total n`, exceeds
`1 + 2 * P * weight n P`. -/
lemma correction_lt {n P : ℕ} (hc : 3 ≤ n.primeFactors.card) (hP : P ∈ n.primeFactors)
    (he : 2*n = P + P^2) : 1 + 2*P*weight n P < total n := by
  obtain ⟨p, hp, q, hq, hpq, hpP, hqP⟩ := two_other hc hP
  have ⟨pP, dP, hn⟩ := Nat.mem_primeFactors.mp hP
  have ⟨pp, dp, _⟩ := Nat.mem_primeFactors.mp hp
  have ⟨pq, dq, _⟩ := Nat.mem_primeFactors.mp hq
  have hdiv (r : ℕ) (hr : r.Prime) (hd : r ∣ n) (hne : r ≠ P) : r ∣ n/P := by
    have hh : r ∣ n/P * P := by rwa [Nat.div_mul_cancel dP]
    exact (hr.dvd_mul.mp hh).resolve_right (fun h => hne ((Nat.prime_dvd_prime_iff_eq hr pP).mp h))
  have hpqdiv := ((Nat.coprime_primes pp pq).mpr hpq.ne).mul_dvd_of_dvd_of_dvd
    (hdiv p pp dp hpP) (hdiv q pq dq hqP)
  have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) dP) pP.pos) hpqdiv
  have hPe := quotient_eq (e := 1) hP he
  rw [pow_one] at hPe
  have hpl : 2 * p^2 < P := by nlinarith [Nat.mul_le_mul_left p (show p+1 ≤ q by omega), pp.two_le]
  have hrel : (2*(n/p))*p = (2*(n/P))*P := by
    simp [mul_assoc, Nat.div_mul_cancel dp, Nat.div_mul_cancel dP]
  have hscaled : 2*P * weight n P * p^2 < weight n p * p^2 := by
    calc
      _ = (2*(n/P))^2 * P * (2*p^2) := by unfold weight; ring
      _ < (2*(n/P))^2 * P * P :=
        Nat.mul_lt_mul_of_pos_left hpl (by have := pP.pos; rw [hPe]; positivity)
      _ = ((2*(n/P))*P)^2 := by ring
      _ = ((2*(n/p))*p)^2 := by rw [hrel]
      _ = _ := by unfold weight; ring
  have hlt := Nat.lt_of_mul_lt_mul_right hscaled
  have hgap : 1 + 2*P*weight n P < weight n p := by
    have heven (q : ℕ) : weight n q = 2*(2*(n/q)^2) := by unfold weight; ring
    rw [heven p, heven P] at hlt ⊢
    have hid : 2*P*(2*(2*(n/P)^2)) = 2*(P*(2*(2*(n/P)^2))) := by ring
    omega
  exact lt_of_lt_of_le hgap (Finset.single_le_sum (f := weight n) (fun _ _ => Nat.zero_le _) hp)

lemma many_impossible {n : ℕ} (hc : 3 ≤ n.primeFactors.card) (ho : Odd n) (hsq : Squarefree n)
    (cond : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2*n = p+p^s) : False := by
  have hlt := total_lt (Nat.pos_of_ne_zero hsq.ne_zero) ho
  have ordinary (p : ℕ) (hp : p ∈ n.primeFactors) (h : 2*n ≠ p+p^2) : total n ≡ 1 [MOD p^2] := by
    obtain ⟨s, hs, he⟩ := cond p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    exact (total_mod hp).trans
      (ordinary_mod hp he (by by_contra! hh; exact h (by rwa [show s = 2 by omega] at he)))
  by_cases hex : ∃ P ∈ n.primeFactors, 2*n = P+P^2
  · obtain ⟨P, hP, he⟩ := hex
    have hm : total n ≡ 1 + 2*P*weight n P [MOD n^2] := by
      apply crt hsq
      intro q hq
      by_cases h : q = P
      · subst q; exact (total_mod hP).trans (special_mod hP he)
      · have hne : 2*n ≠ q+q^2 := by
          intro heq
          rcases lt_or_gt_of_ne h with hl | hl <;> nlinarith [Nat.pow_le_pow_left hl.le 2]
        have hz := (cross hq hP h).mul_left (2*P)
        exact (ordinary q hq hne).trans (by simpa using ((Nat.ModEq.refl 1).add hz).symm)
    have hgap := correction_lt hc hP he
    have := hm.symm.add_le_of_lt hgap
    omega
  · have hm : total n ≡ 1 [MOD n^2] := crt hsq (fun p hp => ordinary p hp (fun h => hex ⟨p,hp,h⟩))
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < n.primeFactors.card by omega)
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hdpos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hd)
      (Nat.prime_of_mem_primeFactors hp).pos
    have hw : 1 < weight n p := by unfold weight; nlinarith
    have hh : weight n p ≤ total n :=
      Finset.single_le_sum (f := weight n) (fun _ _ => Nat.zero_le _) hp
    have := hm.symm.add_le_of_lt (lt_of_lt_of_le hw hh)
    omega

end OMAProof.A265402Many

namespace OMAProof.A265402Many

/-- The hypotheses are contradictory, so `IsPrimePow (2 * n - 1)` holds vacuously. -/
lemma eliminate_many (n : ℕ) (hc : 3 ≤ n.primeFactors.card)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → ∃ s : ℕ, 2 ≤ s ∧ 2*n = p+p^s) : IsPrimePow (2*n-1) := by
  exfalso
  have hnsq (p : ℕ) (pp : p.Prime) (hd : p ∣ n) : ¬ p^2 ∣ 2*n := by
    obtain ⟨s, hs, he⟩ := h p pp hd
    exact OMA.R_oeis_a265402_R1_H1_R1.sq_not_dvd pp hs he
  have hodd : Odd n := by
    by_contra hn
    obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
    exact hnsq 2 Nat.prime_two ⟨k, by omega⟩ ⟨k, by omega⟩
  have hsq : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p pp hd
    exact hnsq p pp (dvd_trans (dvd_mul_right p p) hd) (Dvd.dvd.mul_left (by rwa [sq] : p^2 ∣ n) 2)
  exact many_impossible hc hodd hsq h

end OMAProof.A265402Many

/-- Step `H2`: the hypotheses are contradictory once `n` has at least 3 distinct prime factors,
so the conclusion holds vacuously. -/
theorem solution : OMA.R_oeis_a265402_R1_H1_R1.H2 :=
  fun n hc => OMAProof.A265402Many.eliminate_many n (by omega)

end FactoryA265402.CRT

namespace FactoryA265402.Lucas

/-!
Proof of `OMA.R_oeis_a265402_R1.H2`.
Let n be composite with n dividing every C(2n,2k), 1 <= k <= n-1, and let p be a prime factor of n.
If p = 2, then 6 C(2n,4) = n (n-1) (2n-1) (2n-3), so C(2n,4)/n would be (odd)/6: impossible.
For odd p write 2n = p^v t with p not dividing t. If v >= 2, take k = p^(v-1): from
k C(2n,2k) = n C(2n-1,2k-1) we get p | C(2n-1,2k-1), contradicting Lucas, because the lowest v
base-p digits of 2n-1 and of 2k-1 are all p-1 except the last digit 1 of 2k-1.
If v = 1, Lucas gives C(pt,pm) = C(t,m) mod p, so p | C(t,m) for every even m in (0,t).
With t = pa + r, the case r >= 2 fails at m = 2, and for r = 1 the conditions force
p | C(a,b) for all 0 < b < a, so a is a power of p and 2n = p + p^s with s >= 2.
-/

namespace OMAProof.A265402H2

open Nat

/-- One step of Lucas's theorem with explicit last digits. -/
lemma luc {p : ℕ} (hp : p.Prime) (a r b s : ℕ) (hr : r < p) (hs : s < p) :
    choose (p * a + r) (p * b + s) ≡ choose r s * choose a b [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have h := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (p * a + r) (p * b + s) p _
  have e1 : (p * a + r) % p = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have e2 : (p * b + s) % p = s := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have e3 : (p * a + r) / p = a := by
    rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr, add_zero]
  have e4 : (p * b + s) / p = b := by
    rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hs, add_zero]
  rwa [e1, e2, e3, e4] at h

lemma dvd_iff_of_modEq {p a b : ℕ} (h : a ≡ b [MOD p]) : p ∣ a ↔ p ∣ b :=
  h.dvd_iff dvd_rfl

/-- Below the prime, binomial coefficients are prime to it. -/
lemma not_dvd_choose_lt {p r k : ℕ} (hp : p.Prime) (hr : r < p) (hk : k ≤ r) :
    ¬ p ∣ choose r k := by
  intro h
  have h1 := Nat.choose_mul_factorial_mul_factorial hk
  have h2 : p ∣ r ! := by
    rw [← h1]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
  exact absurd ((hp.dvd_factorial).mp h2) (by omega)

/-- If p divides all inner binomial coefficients of a, then a is a power of p. -/
lemma pow_of_dvd_choose {p : ℕ} (hp : p.Prime) :
    ∀ a : ℕ, 1 ≤ a → (∀ b, 0 < b → b < a → p ∣ choose a b) → ∃ j, a = p ^ j := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha hdiv
    by_cases hap : a < p
    · by_cases ha1 : a = 1
      · exact ⟨0, by simp [ha1]⟩
      · exfalso
        have := hdiv 1 one_pos (by omega)
        rw [Nat.choose_one_right] at this
        exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
    · have hp1 := hp.two_le
      set c := a / p with hc
      set d := a % p with hd
      have hdec : p * c + d = a := Nat.div_add_mod a p
      have hdp : d < p := Nat.mod_lt _ hp.pos
      have hc1 : 1 ≤ c := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
      by_cases hd0 : d = 0
      · have hca : c < a := by
          have : p * c = a := by omega
          nlinarith
        have hcdiv : ∀ b, 0 < b → b < c → p ∣ choose c b := by
          intro b hb hbc
          have hb' : 0 < p * b := Nat.mul_pos hp.pos hb
          have hbc' : p * b < a := by
            have := Nat.mul_lt_mul_of_pos_left hbc hp.pos
            omega
          have h := hdiv (p * b) hb' hbc'
          have hl := luc hp c 0 b 0 hp.pos hp.pos
          rw [Nat.choose_self, one_mul, add_zero, add_zero] at hl
          rw [← hdec, hd0, add_zero] at h
          exact (dvd_iff_of_modEq hl).mp h
        obtain ⟨j, hj⟩ := ih c hca hc1 hcdiv
        exact ⟨j + 1, by rw [← hdec, hd0, add_zero, hj, pow_succ, mul_comm]⟩
      · exfalso
        have hb : 0 < p * c := Nat.mul_pos hp.pos hc1
        have hba : p * c < a := by omega
        have h := hdiv (p * c) hb hba
        have hl := luc hp c d c 0 hdp hp.pos
        rw [Nat.choose_zero_right, one_mul, Nat.choose_self, add_zero, hdec] at hl
        have := (dvd_iff_of_modEq hl).mp h
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- The core digit analysis in the case v = 1. -/
lemma core {p t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpt : ¬ p ∣ t) (ht2 : t ≠ 2)
    (hte : Even t) (ht0 : t ≠ 0)
    (hdiv : ∀ m, Even m → 0 < m → m < t → p ∣ choose t m) : ∃ j, 1 ≤ j ∧ t = 1 + p ^ j := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  set a := t / p with ha
  set r := t % p with hr
  have hdec : p * a + r = t := Nat.div_add_mod t p
  have hrp : r < p := Nat.mod_lt _ hp.pos
  have hr0 : r ≠ 0 := fun h => hpt (Nat.dvd_of_mod_eq_zero h)
  have ht4 : 4 ≤ t := by
    obtain ⟨u, hu⟩ := hte
    omega
  by_cases hr1 : r = 1
  · have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h] at hdec
        omega
      · exact h
    have hall : ∀ b, 0 < b → b < a → p ∣ choose a b := by
      intro b hb hba
      have hpb : p * b < p * a := Nat.mul_lt_mul_of_pos_left hba hp.pos
      rcases Nat.even_or_odd b with hbe | hbo
      · have hm : Even (p * b) := hbe.mul_left p
        have h := hdiv (p * b) hm (Nat.mul_pos hp.pos hb) (by omega)
        have hl := luc hp a 1 b 0 (by omega) hp.pos
        rw [Nat.choose_zero_right, one_mul, add_zero] at hl
        rw [← hdec, hr1] at h
        exact (dvd_iff_of_modEq hl).mp h
      · have hm : Even (p * b + 1) := (hpodd.mul hbo).add_one
        have h := hdiv (p * b + 1) hm (by omega) (by omega)
        have hl := luc hp a 1 b 1 (by omega) (by omega)
        rw [Nat.choose_self, one_mul] at hl
        rw [← hdec, hr1] at h
        exact (dvd_iff_of_modEq hl).mp h
    obtain ⟨j, hj⟩ := pow_of_dvd_choose hp a ha1 hall
    refine ⟨j + 1, by omega, ?_⟩
    rw [← hdec, hr1, hj, pow_succ]
    ring
  · exfalso
    have h := hdiv 2 even_two (by omega) (by omega)
    have hl := luc hp a r 0 2 hrp (by omega)
    rw [mul_zero, zero_add, Nat.choose_zero_right, mul_one, hdec] at hl
    exact not_dvd_choose_lt hp hrp (by omega) ((dvd_iff_of_modEq hl).mp h)

/-- Lucas with all lower digits equal to p - 1. -/
lemma low_digits {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) :
    ∀ j, ¬ p ∣ choose (p ^ (j + 1) * t - 1) (2 * p ^ j - 1) := by
  intro j
  induction j with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, mul_one]
    rw [show 2 - 1 = 1 by rfl, Nat.choose_one_right]
    intro h
    have h1 : p ∣ p * t := dvd_mul_right p t
    have hpt : 1 ≤ p * t := Nat.mul_pos hp.pos ht
    have h2 : p ∣ p * t - (p * t - 1) := Nat.dvd_sub h1 h
    rw [show p * t - (p * t - 1) = 1 by omega] at h2
    exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
  | succ j ih =>
    intro h
    have hX : 1 ≤ p ^ (j + 1) * t := Nat.mul_pos (pow_pos hp.pos _) ht
    have hY : 1 ≤ 2 * p ^ j := Nat.mul_pos two_pos (pow_pos hp.pos _)
    have hp1 : 1 ≤ p := hp.pos
    have e1 : p ^ (j + 1 + 1) * t - 1 = p * (p ^ (j + 1) * t - 1) + (p - 1) := by
      have : p ^ (j + 1 + 1) * t = p * (p ^ (j + 1) * t) := by ring
      rw [this]
      obtain ⟨X, hX'⟩ : ∃ X, p ^ (j + 1) * t = X + 1 := ⟨_, (Nat.sub_add_cancel hX).symm⟩
      rw [hX', Nat.add_sub_cancel]
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
    have e2 : 2 * p ^ (j + 1) - 1 = p * (2 * p ^ j - 1) + (p - 1) := by
      have : 2 * p ^ (j + 1) = p * (2 * p ^ j) := by ring
      rw [this]
      obtain ⟨Y, hY'⟩ : ∃ Y, 2 * p ^ j = Y + 1 := ⟨_, (Nat.sub_add_cancel hY).symm⟩
      rw [hY', Nat.add_sub_cancel]
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
    rw [e1, e2] at h
    have hl := luc hp (p ^ (j + 1) * t - 1) (p - 1) (2 * p ^ j - 1) (p - 1) (by omega) (by omega)
    rw [Nat.choose_self, one_mul] at hl
    exact ih ((dvd_iff_of_modEq hl).mp h)

end OMAProof.A265402H2

open OMAProof.A265402H2 in
theorem solution : OMA.R_oeis_a265402_R1.H2 := by
  intro n hn hnp hdiv p hp hpn
  have hn0 : n ≠ 0 := by omega
  by_cases hp2 : p = 2
  · exfalso
    subst hp2
    obtain ⟨u, hu⟩ := hpn
    have hu2 : 2 ≤ u := by
      by_contra h
      interval_cases u
      · omega
      · exact hnp (by rw [hu]; exact Nat.prime_two)
    obtain ⟨q, rfl⟩ : ∃ q, u = q + 2 := ⟨u - 2, by omega⟩
    subst hu
    have hk : (2 : ℕ) ∈ Finset.Icc 1 (2 * (q + 2) - 1) := by
      rw [Finset.mem_Icc]
      omega
    obtain ⟨c, hc⟩ := hdiv 2 hk
    have hd := Nat.descFactorial_eq_factorial_mul_choose (2 * (2 * (q + 2))) (2 * 2)
    rw [hc] at hd
    have hdf : (2 * (2 * (q + 2))).descFactorial (2 * 2) =
        (4 * q + 8) * (4 * q + 7) * (4 * q + 6) * (4 * q + 5) := by
      rw [show 2 * (2 * (q + 2)) = 4 * q + 8 by ring, show 2 * 2 = 4 by rfl]
      simp [Nat.descFactorial_succ]
      ring
    rw [hdf, show Nat.factorial (2 * 2) = 24 by rfl] at hd
    have hX : (2 * q + 4) * (6 * c) = (2 * q + 4) * ((4 * q + 7) * (2 * q + 3) * (4 * q + 5)) := by
      nlinarith
    have hX' := Nat.eq_of_mul_eq_mul_left (by omega) hX
    have hodd : (4 * q + 7) * (2 * q + 3) * (4 * q + 5) =
        2 * (16 * q ^ 3 + 72 * q ^ 2 + 107 * q + 52) + 1 := by ring
    omega
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    obtain ⟨v, t, hpt, h2n⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := 2 * n) (by omega) p
      hp.one_lt.ne'
    have ht0 : t ≠ 0 := by
      rintro rfl
      omega
    have hv : v ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_mul] at h2n
      exact hpt (h2n ▸ Dvd.dvd.mul_left hpn 2)
    by_cases hv1 : v = 1
    · subst hv1
      rw [pow_one] at h2n
      have hte : Even t := by
        have h2 : 2 ∣ p * t := ⟨n, h2n.symm⟩
        rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm hp2
        · exact even_iff_two_dvd.mpr h
      have ht2 : t ≠ 2 := by
        rintro rfl
        have : n = p := by omega
        exact hnp (this ▸ hp)
      have hcore : ∀ m, Even m → 0 < m → m < t → p ∣ Nat.choose t m := by
        intro m hm hm0 hmt
        obtain ⟨b, hb⟩ := hm
        have hpm : p * m < p * t := Nat.mul_lt_mul_of_pos_left hmt hp.pos
        have hpb : p * m = p * b + p * b := by rw [hb]; ring
        have hb1 : 1 ≤ p * b := Nat.mul_pos hp.pos (by omega)
        have hk : p * b ∈ Finset.Icc 1 (n - 1) := by
          rw [Finset.mem_Icc]
          omega
        have h := dvd_trans hpn (hdiv (p * b) hk)
        rw [show 2 * n = p * t + 0 by omega, show 2 * (p * b) = p * m + 0 by omega] at h
        have hl := luc hp t 0 m 0 hp.pos hp.pos
        rw [Nat.choose_self, one_mul] at hl
        exact (dvd_iff_of_modEq hl).mp h
      obtain ⟨j, hj1, hj⟩ := core hp hp2 hpt ht2 hte ht0 hcore
      refine ⟨j + 1, by omega, ?_⟩
      rw [h2n, hj, pow_succ]
      ring
    · exfalso
      obtain ⟨j, rfl⟩ : ∃ j, v = j + 2 := ⟨v - 2, by omega⟩
      have ht1 : 1 ≤ t := by omega
      have hpk : p ^ (j + 1) < n := by
        have h3 : p ^ (j + 2) * t ≥ 3 * p ^ (j + 1) := by
          rw [pow_succ]
          have h4 : p ^ (j + 1) * 3 ≤ p ^ (j + 1) * p := Nat.mul_le_mul_left _ hp3
          have h5 : p ^ (j + 1) * p ≤ p ^ (j + 1) * p * t := Nat.le_mul_of_pos_right _ ht1
          omega
        omega
      have hk : p ^ (j + 1) ∈ Finset.Icc 1 (n - 1) := by
        rw [Finset.mem_Icc]
        exact ⟨pow_pos hp.pos _, by omega⟩
      obtain ⟨c, hc⟩ := hdiv _ hk
      have hK : 1 ≤ 2 * p ^ (j + 1) := Nat.mul_pos two_pos (pow_pos hp.pos _)
      have hid := Nat.add_one_mul_choose_eq (2 * n - 1) (2 * p ^ (j + 1) - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * n), Nat.sub_add_cancel hK, hc] at hid
      have hid2 : (2 * n) * Nat.choose (2 * n - 1) (2 * p ^ (j + 1) - 1) =
          (2 * n) * (c * p ^ (j + 1)) := by
        rw [hid]
        ring
      have hid3 := Nat.eq_of_mul_eq_mul_left (by omega) hid2
      have hdv : p ∣ Nat.choose (2 * n - 1) (2 * p ^ (j + 1) - 1) := by
        rw [hid3]
        exact Dvd.dvd.mul_left (dvd_pow_self p (by omega)) c
      rw [h2n] at hdv
      exact low_digits hp ht1 (j + 1) hdv

end FactoryA265402.Lucas

theorem OMA.solution : type_of% @OMA.S_oeis_a265402.main := by
  apply OMA.R_oeis_a265402_R1.main
  · apply OMA.R_oeis_a265402_R1_H1_R1.main
    · intro n hn
      exact FactoryA265402.CRT.OMAProof.A265402Many.eliminate_many n (by omega)
    · exact FactoryA265402.CRT.solution
  · exact FactoryA265402.Lucas.solution
