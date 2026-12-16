import OMAStatements.S_oeis_a248124
import Mathlib

/-!
# Proof of OEIS A248124 (Zhi-Wei Sun, 2014)

For every `n > 3`, there exists `m > 0` with `Nat.Coprime m n` and
`m + n ∣ catalan m + catalan n`.
-/

namespace OMA.A248124Proof

open scoped BigOperators ArithmeticFunction

/-! ### Part 1: Catalan divisibility via Legendre's formula -/

private lemma prime_dvd_catalan_of_div_gt {p k j : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ (k + 1)) (hj : 1 ≤ j) (hgt : 2 * (k / p ^ j) < (2 * k) / p ^ j) :
    p ∣ catalan k := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb : (k + 1) * catalan k = (2 * k).choose k := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom]
  have hfac : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at h
    simpa [mul_assoc] using h
  have hprod : (k + 1) * catalan k * k.factorial * k.factorial = (2 * k).factorial := by
    rw [hcb, hfac]
  have hcat_ne : catalan k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcb
    exact (Nat.choose_pos (by omega)).ne' hcb.symm
  have hval :
      padicValNat p (k + 1) + padicValNat p (catalan k) + 2 * padicValNat p k.factorial =
        padicValNat p (2 * k).factorial := by
    have hne1 : (k + 1) * catalan k ≠ 0 := mul_ne_zero (by omega : k + 1 ≠ 0) hcat_ne
    have hne2 : (k + 1) * catalan k * k.factorial ≠ 0 := mul_ne_zero hne1 (Nat.factorial_ne_zero k)
    have h1 : padicValNat p ((k + 1) * catalan k * k.factorial * k.factorial) =
        padicValNat p (2 * k).factorial := by rw [hprod]
    have hm1 := padicValNat.mul (p := p) hne2 (Nat.factorial_ne_zero k)
    have hm2 := padicValNat.mul (p := p) hne1 (Nat.factorial_ne_zero k)
    have hm3 := padicValNat.mul (p := p) (by omega : k + 1 ≠ 0) hcat_ne
    omega
  have hval_k1 : padicValNat p (k + 1) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
  let b := max (Nat.log p (2 * k) + 1) (j + 1)
  have hb1 : Nat.log p k < b := by
    have hmono : Nat.log p k ≤ Nat.log p (2 * k) := Nat.log_mono_right (by omega)
    omega
  have hb2 : Nat.log p (2 * k) < b := by omega
  rw [padicValNat_factorial hb1, padicValNat_factorial hb2] at hval
  have hsum_lt : 2 * ∑ i ∈ Finset.Ico 1 b, k / p ^ i < ∑ i ∈ Finset.Ico 1 b, (2 * k) / p ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i _
      have hdiv : 2 * (k / p ^ i) * p ^ i ≤ 2 * k := by
        have hle := Nat.div_mul_le_self k (p ^ i)
        calc 2 * (k / p ^ i) * p ^ i = 2 * (k / p ^ i * p ^ i) := by ring
          _ ≤ 2 * k := Nat.mul_le_mul_left 2 hle
      exact (Nat.le_div_iff_mul_le (pow_pos hp.pos i)).2 hdiv
    · exact ⟨j, Finset.mem_Ico.2 ⟨hj, by omega⟩, hgt⟩
  have hpos : 0 < padicValNat p (catalan k) := by omega
  by_contra hnd
  rw [padicValNat.eq_zero_of_not_dvd hnd] at hpos
  omega

private lemma two_dvd_catalan_of_two_carries {k j1 j2 : ℕ}
    (hnd4 : ¬ 4 ∣ (k + 1)) (hj1 : 1 ≤ j1) (hj2 : j1 < j2)
    (hg1 : 2 * (k / 2 ^ j1) < (2 * k) / 2 ^ j1)
    (hg2 : 2 * (k / 2 ^ j2) < (2 * k) / 2 ^ j2) :
    2 ∣ catalan k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcb : (k + 1) * catalan k = (2 * k).choose k := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom]
  have hfac : (2 * k).choose k * k.factorial * k.factorial = (2 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at h
    simpa [mul_assoc] using h
  have hprod : (k + 1) * catalan k * k.factorial * k.factorial = (2 * k).factorial := by
    rw [hcb, hfac]
  have hcat_ne : catalan k ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hcb; exact (Nat.choose_pos (by omega)).ne' hcb.symm
  have hval :
      padicValNat 2 (k + 1) + padicValNat 2 (catalan k) + 2 * padicValNat 2 k.factorial =
        padicValNat 2 (2 * k).factorial := by
    have hne1 : (k + 1) * catalan k ≠ 0 := mul_ne_zero (by omega : k + 1 ≠ 0) hcat_ne
    have hne2 : (k + 1) * catalan k * k.factorial ≠ 0 := mul_ne_zero hne1 (Nat.factorial_ne_zero k)
    have h1 : padicValNat 2 ((k + 1) * catalan k * k.factorial * k.factorial) =
        padicValNat 2 (2 * k).factorial := by rw [hprod]
    have hm1 := padicValNat.mul (p := 2) hne2 (Nat.factorial_ne_zero k)
    have hm2 := padicValNat.mul (p := 2) hne1 (Nat.factorial_ne_zero k)
    have hm3 := padicValNat.mul (p := 2) (by omega : k + 1 ≠ 0) hcat_ne
    omega
  have hval_k1 : padicValNat 2 (k + 1) ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hd : 2 ^ 2 ∣ (k + 1) := (padicValNat_dvd_iff_le (by omega : k + 1 ≠ 0)).2 (by omega)
    exact hnd4 hd
  let b := max (Nat.log 2 (2 * k) + 1) (j2 + 1)
  have hb1 : Nat.log 2 k < b := by
    have hmono : Nat.log 2 k ≤ Nat.log 2 (2 * k) := Nat.log_mono_right (by omega)
    omega
  have hb2 : Nat.log 2 (2 * k) < b := by omega
  rw [padicValNat_factorial hb1, padicValNat_factorial hb2] at hval
  have hle_all : ∀ i ∈ Finset.Ico 1 b, 2 * (k / 2 ^ i) ≤ (2 * k) / 2 ^ i := by
    intro i _
    have hdiv : 2 * (k / 2 ^ i) * 2 ^ i ≤ 2 * k := by
      have hle := Nat.div_mul_le_self k (2 ^ i)
      calc 2 * (k / 2 ^ i) * 2 ^ i = 2 * (k / 2 ^ i * 2 ^ i) := by ring
        _ ≤ 2 * k := Nat.mul_le_mul_left 2 hle
    exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < 2) i)).2 hdiv
  have hsum_add : 2 * (∑ i ∈ Finset.Ico 1 b, k / 2 ^ i) + 2 ≤ ∑ i ∈ Finset.Ico 1 b, (2 * k) / 2 ^ i := by
    rw [Finset.mul_sum]
    have h1 : j1 ∈ Finset.Ico 1 b := Finset.mem_Ico.2 ⟨hj1, by omega⟩
    have h2 : j2 ∈ (Finset.Ico 1 b).erase j1 :=
      Finset.mem_erase.2 ⟨by omega, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
    rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h1]
    rw [← Finset.add_sum_erase _ _ h2, ← Finset.add_sum_erase _ _ h2]
    have hrest : ∑ i ∈ ((Finset.Ico 1 b).erase j1).erase j2, 2 * (k / 2 ^ i) ≤
        ∑ i ∈ ((Finset.Ico 1 b).erase j1).erase j2, (2 * k) / 2 ^ i :=
      Finset.sum_le_sum (fun i hi => hle_all i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))
    omega
  have hpos : 0 < padicValNat 2 (catalan k) := by omega
  by_contra hnd
  rw [padicValNat.eq_zero_of_not_dvd hnd] at hpos
  omega

/-- Case B witness: `n + 1 < 2 * p`, `3 * p ≤ 2 * n`, `n + 2 ≤ q ≤ 2 * p - 2`. -/
private lemma two_prime_witness_B {n p q : ℕ} (hn : 4 ≤ n) (hp : p.Prime) (hq : q.Prime)
    (hp1 : n + 1 < 2 * p) (hp2 : 3 * p ≤ 2 * n) (hq1 : n + 2 ≤ q) (hq2 : q ≤ 2 * p - 2) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m n ∧ m + n ∣ catalan m + catalan n := by
  have hp_lt_n : p < n := by omega
  have hp_ge3 : 3 ≤ p := by omega
  have hlt_pq : n < p * q := by nlinarith
  let m := p * q - n
  have hmn : m + n = p * q := Nat.sub_add_cancel (le_of_lt hlt_pq)
  have hm_pos : 0 < m := by omega
  have hp_ndvd_n : ¬ p ∣ n := by
    rintro ⟨t, ht⟩
    have : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
    rcases this with rfl | rfl | ht2 <;> nlinarith
  have hq_ndvd_n : ¬ q ∣ n := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hcop : Nat.Coprime m n := by
    have hcp : Nat.Coprime p n := hp.coprime_iff_not_dvd.2 hp_ndvd_n
    have hcq : Nat.Coprime q n := hq.coprime_iff_not_dvd.2 hq_ndvd_n
    have hcpq : Nat.Coprime (p * q) n := hcp.mul_left hcq
    rw [← hmn] at hcpq
    exact Nat.coprime_add_self_left.1 hcpq
  have hp_dvd_Cn : p ∣ catalan n := by
    apply prime_dvd_catalan_of_div_gt hp (j := 1) _ (le_refl 1)
    · rw [pow_one]
      have h1 : n / p = 1 := by
        apply Nat.div_eq_of_lt_le <;> omega
      have h2 : 3 ≤ (2 * n) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
      omega
    · rintro ⟨t, ht⟩
      have : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
      rcases this with rfl | rfl | ht2 <;> nlinarith
  have hq_dvd_Cn : q ∣ catalan n := by
    apply prime_dvd_catalan_of_div_gt hq (j := 1) _ (le_refl 1)
    · rw [pow_one]
      have h1 : n / q = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : 1 ≤ (2 * n) / q := (Nat.le_div_iff_mul_le hq.pos).2 (by omega)
      omega
    · intro h
      have := Nat.le_of_dvd (by omega) h
      omega
  have hp_dvd_Cm : p ∣ catalan m := by
    apply prime_dvd_catalan_of_div_gt hp (j := 2) _ (by omega)
    · have h1 : m / p ^ 2 ≤ 1 := by
        have hq2' : q + 2 ≤ 2 * p := by omega
        have hlt : m < 2 * p ^ 2 := by nlinarith [hmn, hq2']
        exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos 2)).2 (by linarith))
      have h2 : 3 ≤ (2 * m) / p ^ 2 := by
        apply (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).2
        have h2m : 2 * m + 2 * n = 2 * (p * q) := by omega
        nlinarith [h2m, hp1, hp2, hq1]
      omega
    · intro hd
      have hrel : (m + 1) + (n - 1) = p * q := by omega
      have hpn1 : p ∣ (n - 1) := by
        have hpq : p ∣ p * q := dvd_mul_right p q
        rw [← hrel] at hpq
        exact (Nat.dvd_add_right hd).1 hpq
      rcases hpn1 with ⟨t, ht⟩
      have : t = 0 ∨ t = 1 ∨ 2 ≤ t := by omega
      rcases this with rfl | rfl | ht2 <;> nlinarith
  have hq_dvd_Cm : q ∣ catalan m := by
    apply prime_dvd_catalan_of_div_gt hq (j := 2) _ (by omega)
    · have h1 : m / q ^ 2 = 0 := Nat.div_eq_of_lt (by nlinarith [hmn])
      have h2 : 1 ≤ (2 * m) / q ^ 2 := by
        apply (Nat.le_div_iff_mul_le (pow_pos hq.pos 2)).2
        have h2m : 2 * m + 2 * n = 2 * (p * q) := by omega
        have hq2' : q + 2 ≤ 2 * p := by omega
        nlinarith [h2m, hq1, hq2']
      omega
    · intro hd
      have hrel : (m + 1) + (n - 1) = p * q := by omega
      have hqn1 : q ∣ (n - 1) := by
        have hpq : q ∣ p * q := dvd_mul_left q p
        rw [← hrel] at hpq
        exact (Nat.dvd_add_right hd).1 hpq
      have := Nat.le_of_dvd (by omega) hqn1
      omega
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (by omega)
  refine ⟨m, hm_pos, hcop, ?_⟩
  rw [hmn]
  exact hpq_cop.mul_dvd_of_dvd_of_dvd (dvd_add hp_dvd_Cm hp_dvd_Cn) (dvd_add hq_dvd_Cm hq_dvd_Cn)

/-- Case C witness: `n + 1 < p < q ≤ 2 * n` and `3 * p + 2 ≤ 2 * q`. -/
private lemma two_prime_witness_C {n p q : ℕ} (hn : 4 ≤ n) (hp : p.Prime) (hq : q.Prime)
    (hp1 : n + 1 < p) (hpq : p < q) (hq2 : q ≤ 2 * n) (hgap : 3 * p + 2 ≤ 2 * q) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m n ∧ m + n ∣ catalan m + catalan n := by
  have hlt_pq : n < p * q := by nlinarith
  let m := p * q - n
  have hmn : m + n = p * q := Nat.sub_add_cancel (le_of_lt hlt_pq)
  have hm_pos : 0 < m := by omega
  have hcop : Nat.Coprime m n := by
    have hcp : Nat.Coprime p n := hp.coprime_iff_not_dvd.2 (fun h => by
      have := Nat.le_of_dvd (by omega) h; omega)
    have hcq : Nat.Coprime q n := hq.coprime_iff_not_dvd.2 (fun h => by
      have := Nat.le_of_dvd (by omega) h; omega)
    have hcpq : Nat.Coprime (p * q) n := hcp.mul_left hcq
    rw [← hmn] at hcpq
    exact Nat.coprime_add_self_left.1 hcpq
  have hp_dvd_Cn : p ∣ catalan n := by
    apply prime_dvd_catalan_of_div_gt hp (j := 1) _ (le_refl 1)
    · rw [pow_one]
      have h1 : n / p = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : 1 ≤ (2 * n) / p := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
      omega
    · intro h; have := Nat.le_of_dvd (by omega) h; omega
  have hq_dvd_Cn : q ∣ catalan n := by
    apply prime_dvd_catalan_of_div_gt hq (j := 1) _ (le_refl 1)
    · rw [pow_one]
      have h1 : n / q = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : 1 ≤ (2 * n) / q := (Nat.le_div_iff_mul_le hq.pos).2 (by omega)
      omega
    · intro h; have := Nat.le_of_dvd (by omega) h; omega
  have hp_dvd_Cm : p ∣ catalan m := by
    apply prime_dvd_catalan_of_div_gt hp (j := 2) _ (by omega)
    · have h1 : m / p ^ 2 ≤ 1 := by
        have hq2' : q + 2 ≤ 2 * p := by omega
        have hlt : m < 2 * p ^ 2 := by nlinarith [hmn, hq2']
        exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (pow_pos hp.pos 2)).2 (by linarith))
      have h2 : 3 ≤ (2 * m) / p ^ 2 := by
        apply (Nat.le_div_iff_mul_le (pow_pos hp.pos 2)).2
        have h2m : 2 * m + 2 * n = 2 * (p * q) := by omega
        nlinarith [h2m, hp1, hgap]
      omega
    · intro hd
      have hrel : (m + 1) + (n - 1) = p * q := by omega
      have hpn1 : p ∣ (n - 1) := by
        have hpq' : p ∣ p * q := dvd_mul_right p q
        rw [← hrel] at hpq'
        exact (Nat.dvd_add_right hd).1 hpq'
      have := Nat.le_of_dvd (by omega) hpn1
      omega
  have hq_dvd_Cm : q ∣ catalan m := by
    apply prime_dvd_catalan_of_div_gt hq (j := 2) _ (by omega)
    · have h1 : m / q ^ 2 = 0 := Nat.div_eq_of_lt (by nlinarith [hmn])
      have h2 : 1 ≤ (2 * m) / q ^ 2 := by
        apply (Nat.le_div_iff_mul_le (pow_pos hq.pos 2)).2
        have h2m : 2 * m + 2 * n = 2 * (p * q) := by omega
        nlinarith [h2m, hp1, hq2]
      omega
    · intro hd
      have hrel : (m + 1) + (n - 1) = p * q := by omega
      have hqn1 : q ∣ (n - 1) := by
        have hpq' : q ∣ p * q := dvd_mul_left q p
        rw [← hrel] at hpq'
        exact (Nat.dvd_add_right hd).1 hpq'
      have := Nat.le_of_dvd (by omega) hqn1
      omega
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (by omega)
  refine ⟨m, hm_pos, hcop, ?_⟩
  rw [hmn]
  exact hpq_cop.mul_dvd_of_dvd_of_dvd (dvd_add hp_dvd_Cm hp_dvd_Cn) (dvd_add hq_dvd_Cm hq_dvd_Cn)

/-! ### Part 2: Small cases `4 ≤ n ≤ 23` and medium cases `24 ≤ n ≤ 1860` -/

private def catFast : ℕ → ℕ
  | 0 => 1
  | k + 1 => (4 * k + 2) * catFast k / (k + 2)

private lemma catFast_eq (n : ℕ) : catFast n = catalan n := by
  induction n with
  | zero => simp [catFast, catalan_zero]
  | succ k ih =>
    simp only [catFast, ih]
    have h1 : (k + 1) * catalan k = k.centralBinom := succ_mul_catalan_eq_centralBinom k
    have h2 : (k + 2) * catalan (k + 1) = (k + 1).centralBinom :=
      succ_mul_catalan_eq_centralBinom (k + 1)
    have h3 : (k + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom :=
      Nat.succ_mul_centralBinom_succ k
    have h4 : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * ((4 * k + 2) * catalan k) := by
      calc (k + 1) * ((k + 2) * catalan (k + 1))
          = (k + 1) * (k + 1).centralBinom := by rw [h2]
        _ = 2 * (2 * k + 1) * k.centralBinom := h3
        _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := by rw [h1]
        _ = (k + 1) * ((4 * k + 2) * catalan k) := by ring
    have h5 : (k + 2) * catalan (k + 1) = (4 * k + 2) * catalan k :=
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h4
    rw [← h5, Nat.mul_div_cancel_left _ (by omega)]

private def smallWitness (n m : ℕ) : Bool :=
  0 < m && Nat.gcd m n == 1 && (catFast m + catFast n) % (m + n) == 0

private lemma exists_of_smallWitness {n m : ℕ} (h : smallWitness n m = true) :
    ∃ m' : ℕ, 0 < m' ∧ Nat.Coprime m' n ∧ m' + n ∣ catalan m' + catalan n := by
  simp only [smallWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hpos, hgcd⟩, hmod⟩
  refine ⟨m, hpos, hgcd, ?_⟩
  rw [← catFast_eq m, ← catFast_eq n]
  exact Nat.dvd_of_mod_eq_zero hmod

private lemma witness_n9 :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m 9 ∧ m + 9 ∣ catalan m + catalan 9 := by
  refine ⟨4853, by omega, by decide, ?_⟩
  have h2_9 : 2 ∣ catalan 9 := two_dvd_catalan_of_two_carries (j1 := 1) (j2 := 4)
    (by decide) (by omega) (by omega) (by decide) (by decide)
  have h2_m : 2 ∣ catalan 4853 := two_dvd_catalan_of_two_carries (j1 := 3) (j2 := 5)
    (by decide) (by omega) (by omega) (by decide) (by decide)
  have h11_9 : 11 ∣ catalan 9 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 1) (by decide) (by omega) (by decide)
  have h11_m : 11 ∣ catalan 4853 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 3) (by decide) (by omega) (by decide)
  have h13_9 : 13 ∣ catalan 9 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 1) (by decide) (by omega) (by decide)
  have h13_m : 13 ∣ catalan 4853 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 2) (by decide) (by omega) (by decide)
  have h17_9 : 17 ∣ catalan 9 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 1) (by decide) (by omega) (by decide)
  have h17_m : 17 ∣ catalan 4853 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 2) (by decide) (by omega) (by decide)
  have h22 : 2 * 11 ∣ catalan 4853 + catalan 9 :=
    (by decide : Nat.Coprime 2 11).mul_dvd_of_dvd_of_dvd (dvd_add h2_m h2_9) (dvd_add h11_m h11_9)
  have h286 : 2 * 11 * 13 ∣ catalan 4853 + catalan 9 :=
    (by decide : Nat.Coprime (2 * 11) 13).mul_dvd_of_dvd_of_dvd h22 (dvd_add h13_m h13_9)
  have h4862 : 2 * 11 * 13 * 17 ∣ catalan 4853 + catalan 9 :=
    (by decide : Nat.Coprime (2 * 11 * 13) 17).mul_dvd_of_dvd_of_dvd h286 (dvd_add h17_m h17_9)
  exact h4862

private lemma witness_n13 :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m 13 ∧ m + 13 ∣ catalan m + catalan 13 := by
  refine ⟨1942, by omega, by decide, ?_⟩
  have h5_n : 5 ∣ catalan 13 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 1) (by decide) (by omega) (by decide)
  have h5_m : 5 ∣ catalan 1942 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 2) (by decide) (by omega) (by decide)
  have h17_n : 17 ∣ catalan 13 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 1) (by decide) (by omega) (by decide)
  have h17_m : 17 ∣ catalan 1942 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 2) (by decide) (by omega) (by decide)
  have h23_n : 23 ∣ catalan 13 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 1) (by decide) (by omega) (by decide)
  have h23_m : 23 ∣ catalan 1942 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 2) (by decide) (by omega) (by decide)
  have h85 : 5 * 17 ∣ catalan 1942 + catalan 13 :=
    (by decide : Nat.Coprime 5 17).mul_dvd_of_dvd_of_dvd (dvd_add h5_m h5_n) (dvd_add h17_m h17_n)
  exact (by decide : Nat.Coprime (5 * 17) 23).mul_dvd_of_dvd_of_dvd h85 (dvd_add h23_m h23_n)

private lemma witness_n14 :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m 14 ∧ m + 14 ∣ catalan m + catalan 14 := by
  refine ⟨7415, by omega, by decide, ?_⟩
  have h17_n : 17 ∣ catalan 14 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 1) (by decide) (by omega) (by decide)
  have h17_m : 17 ∣ catalan 7415 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 2) (by decide) (by omega) (by decide)
  have h19_n : 19 ∣ catalan 14 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 1) (by decide) (by omega) (by decide)
  have h19_m : 19 ∣ catalan 7415 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 2) (by decide) (by omega) (by decide)
  have h23_n : 23 ∣ catalan 14 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 1) (by decide) (by omega) (by decide)
  have h23_m : 23 ∣ catalan 7415 := prime_dvd_catalan_of_div_gt (by norm_num) (j := 3) (by decide) (by omega) (by decide)
  have h323 : 17 * 19 ∣ catalan 7415 + catalan 14 :=
    (by decide : Nat.Coprime 17 19).mul_dvd_of_dvd_of_dvd (dvd_add h17_m h17_n) (dvd_add h19_m h19_n)
  exact (by decide : Nat.Coprime (17 * 19) 23).mul_dvd_of_dvd_of_dvd h323 (dvd_add h23_m h23_n)

private lemma small_cases_4_to_23 {n : ℕ} (h4 : 4 ≤ n) (h23 : n ≤ 23) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m n ∧ m + n ∣ catalan m + catalan n := by
  interval_cases n
  · exact exists_of_smallWitness (m := 1) (by decide)
  · exact exists_of_smallWitness (m := 19) (by decide)
  · exact exists_of_smallWitness (m := 1) (by decide)
  · exact exists_of_smallWitness (m := 20) (by decide)
  · exact exists_of_smallWitness (m := 1) (by decide)
  · exact witness_n9
  · exact exists_of_smallWitness (m := 1) (by decide)
  · exact exists_of_smallWitness (m := 4) (by decide)
  · exact exists_of_smallWitness (m := 1) (by decide)
  · exact witness_n13
  · exact witness_n14
  · exact two_prime_witness_C (p := 17) (q := 29) (by omega) (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega) (by omega)
  · exact exists_of_smallWitness (m := 1) (by decide)
  · exact two_prime_witness_B (p := 11) (q := 19) (by omega) (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega) (by omega)
  · exact exists_of_smallWitness (m := 1) (by decide)
  · exact two_prime_witness_C (p := 23) (q := 37) (by omega) (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega) (by omega)
  · exact two_prime_witness_B (p := 13) (q := 23) (by omega) (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega) (by omega)
  · exact two_prime_witness_B (p := 13) (q := 23) (by omega) (by norm_num) (by norm_num)
      (by omega) (by omega) (by omega) (by omega)
  · exact exists_of_smallWitness (m := 1) (by decide)
  · exact exists_of_smallWitness (m := 17) (by decide)

private lemma medium_cases_24_to_1860 {n : ℕ} (h24 : 24 ≤ n) (h1860 : n ≤ 1860) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m n ∧ m + n ∣ catalan m + catalan n := by
  by_cases h1 : n ≤ 27
  · exact two_prime_witness_C (p := 29) (q := 47) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h2 : n ≤ 29
  · exact two_prime_witness_B (p := 17) (q := 31) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h3 : n ≤ 35
  · exact two_prime_witness_C (p := 37) (q := 59) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h4 : n ≤ 41
  · exact two_prime_witness_B (p := 23) (q := 43) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h5 : n ≤ 51
  · exact two_prime_witness_C (p := 53) (q := 83) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h6 : n ≤ 65
  · exact two_prime_witness_C (p := 67) (q := 103) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h7 : n ≤ 81
  · exact two_prime_witness_B (p := 43) (q := 83) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h8 : n ≤ 105
  · exact two_prime_witness_C (p := 107) (q := 163) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h9 : n ≤ 137
  · exact two_prime_witness_C (p := 139) (q := 211) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h10 : n ≤ 177
  · exact two_prime_witness_C (p := 179) (q := 271) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h11 : n ≤ 231
  · exact two_prime_witness_C (p := 233) (q := 353) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h12 : n ≤ 305
  · exact two_prime_witness_C (p := 307) (q := 463) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h13 : n ≤ 399
  · exact two_prime_witness_C (p := 401) (q := 607) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h14 : n ≤ 521
  · exact two_prime_witness_B (p := 263) (q := 523) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h15 : n ≤ 689
  · exact two_prime_witness_B (p := 347) (q := 691) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h16 : n ≤ 909
  · exact two_prime_witness_B (p := 457) (q := 911) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h17 : n ≤ 1199
  · exact two_prime_witness_C (p := 1201) (q := 1811) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  by_cases h18 : n ≤ 1595
  · exact two_prime_witness_C (p := 1597) (q := 2399) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  · exact two_prime_witness_B (p := 937) (q := 1867) (by omega) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)

/-! ### Part 2b: Verified Lucas primality reflection and 63-prime ladder `[1063, 3_456_001]` -/

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc, _ => acc
  | fuel + 1, base, exp, acc, m =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      powModAux fuel ((base * base) % m) (exp / 2) acc' m

private lemma powModAux_eq (fuel base exp acc m : ℕ) (hfuel : exp < 2 ^ fuel) :
    powModAux fuel base exp acc m ≡ acc * base ^ exp [MOD m] := by
  induction fuel generalizing base exp acc with
  | zero =>
    have hexp : exp = 0 := by simp at hfuel; omega
    subst hexp; simp [powModAux, Nat.ModEq.rfl]
  | succ f ih =>
    unfold powModAux
    by_cases h0 : exp = 0
    · subst h0; simp [Nat.ModEq.rfl]
    · have hne : (exp == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hhalf : exp / 2 < 2 ^ f := by rw [pow_succ'] at hfuel; omega
      have hsq : base * base % m ≡ base ^ 2 [MOD m] := by
        rw [sq]; exact Nat.mod_modEq (base * base) m
      have hpow : (base * base % m) ^ (exp / 2) ≡ (base ^ 2) ^ (exp / 2) [MOD m] := hsq.pow _
      by_cases hodd : exp % 2 = 1
      · have hbe : (exp % 2 == 1) = true := beq_iff_eq.2 hodd
        simp only [hbe, ↓reduceIte]
        have hstep := ih ((base * base) % m) (exp / 2) ((acc * base) % m) hhalf
        have hacc : (acc * base) % m ≡ acc * base [MOD m] := Nat.mod_modEq _ m
        have hcomb : (acc * base) % m * (base * base % m) ^ (exp / 2) ≡
            (acc * base) * (base ^ 2) ^ (exp / 2) [MOD m] := hacc.mul hpow
        have hexp : exp = 2 * (exp / 2) + 1 := by omega
        have heq : (acc * base) * (base ^ 2) ^ (exp / 2) = acc * base ^ exp := by
          conv_rhs => rw [hexp, pow_add, pow_one, pow_mul]
          ring
        rw [heq] at hcomb
        exact hstep.trans hcomb
      · have hbe : (exp % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbe, Bool.false_eq_true, ↓reduceIte]
        have hstep := ih ((base * base) % m) (exp / 2) acc hhalf
        have hcomb : acc * (base * base % m) ^ (exp / 2) ≡
            acc * (base ^ 2) ^ (exp / 2) [MOD m] := Nat.ModEq.mul_left acc hpow
        have hexp : exp = 2 * (exp / 2) := by omega
        have heq : acc * (base ^ 2) ^ (exp / 2) = acc * base ^ exp := by
          conv_rhs => rw [hexp, pow_mul]
        rw [heq] at hcomb
        exact hstep.trans hcomb

private def powMod (a e m : ℕ) : ℕ := powModAux 25 (a % m) e (1 % m) m

private lemma powMod_eq (a e m : ℕ) (he : e < 2 ^ 25) :
    powMod a e m % m = a ^ e % m := by
  have h1 : powMod a e m ≡ (1 % m) * (a % m) ^ e [MOD m] :=
    powModAux_eq 25 (a % m) e (1 % m) m he
  have h2 : (1 % m) * (a % m) ^ e ≡ 1 * a ^ e [MOD m] :=
    (Nat.mod_modEq 1 m).mul ((Nat.mod_modEq a m).pow e)
  have h3 : powMod a e m ≡ a ^ e [MOD m] := by simpa using h1.trans h2
  exact h3

private def stripFuel : ℕ → ℕ → ℕ → ℕ
  | 0, n, _ => n
  | fuel + 1, n, q => if n % q == 0 then stripFuel fuel (n / q) q else n

private lemma dvd_stripFuel_of_coprime {r q : ℕ} (hr : r.Prime) (hnd : ¬ r ∣ q) :
    ∀ fuel n, r ∣ n → r ∣ stripFuel fuel n q
  | 0, _, hn => hn
  | fuel + 1, n, hn => by
    unfold stripFuel
    by_cases hq : n % q = 0
    · have hbe : (n % q == 0) = true := beq_iff_eq.2 hq
      simp only [hbe, ↓reduceIte]
      apply dvd_stripFuel_of_coprime hr hnd fuel
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hq)
      rw [← hmul] at hn
      exact (hr.dvd_mul.1 hn).resolve_left hnd
    · have hbe : (n % q == 0) = false := beq_false_of_ne hq
      simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      exact hn

private def stripAll : ℕ → List ℕ → ℕ
  | n, [] => n
  | n, q :: qs => stripAll (stripFuel 25 n q) qs

private lemma dvd_stripAll_of_not_dvd {r : ℕ} (hr : r.Prime) :
    ∀ qs n, (∀ q ∈ qs, ¬ r ∣ q) → r ∣ n → r ∣ stripAll n qs
  | [], _, _, hn => hn
  | q :: qs, n, hall, hn => by
    simp only [stripAll]
    apply dvd_stripAll_of_not_dvd hr qs
    · intro q' hq'; exact hall q' (List.mem_cons_of_mem q hq')
    · exact dvd_stripFuel_of_coprime hr (hall q (List.mem_cons_self ..)) 25 n hn

private def checkLucas (p a : ℕ) (fs : List ℕ) : Bool :=
  1 < p && p < 2 ^ 25 &&
  powMod a (p - 1) p == 1 &&
  stripAll (p - 1) fs == 1 &&
  fs.all (fun q => q.Prime && powMod a ((p - 1) / q) p != 1)

private lemma prime_of_checkLucas {p a : ℕ} {fs : List ℕ} (h : checkLucas p a fs = true) :
    p.Prime := by
  simp only [checkLucas, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨hp1, hp25⟩, hpow1⟩, hstrip⟩, hfs⟩
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a : ZMod p)
  · have hm : a ^ (p - 1) % p = 1 % p := by
      rw [← powMod_eq a (p - 1) p (by omega), hpow1]
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ p).2 hm
    simpa using hcast
  · intro r hr hrdvd
    have hmem : r ∈ fs := by
      by_contra hnot
      have hnd : ∀ q ∈ fs, ¬ r ∣ q := by
        intro q hq hd
        have hqp : q.Prime := (hfs q hq).1
        have heq : q = r := (hqp.dvd_iff_eq hr.ne_one).1 hd
        exact hnot (heq ▸ hq)
      have hrd : r ∣ stripAll (p - 1) fs := dvd_stripAll_of_not_dvd hr fs (p - 1) hnd hrdvd
      rw [hstrip] at hrd
      exact hr.not_dvd_one hrd
    have hne1 : powMod a ((p - 1) / r) p ≠ 1 := (hfs r hmem).2
    intro heq
    have hcast : ((a ^ ((p - 1) / r) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
    have hm : a ^ ((p - 1) / r) % p = 1 % p := (ZMod.natCast_eq_natCast_iff' _ _ p).1 hcast
    rw [← powMod_eq a ((p - 1) / r) p (by have := Nat.div_le_self (p - 1) r; omega)] at hm
    have hp_pos : 0 < p := by omega
    have hlt_pow : powMod a ((p - 1) / r) p < p := by
      unfold powMod
      have haux : ∀ fuel b e acc, acc < p → powModAux fuel b e acc p < p := by
        intro fuel
        induction fuel with
        | zero => intro _ _ _ ha; exact ha
        | succ f ih =>
          intro b e acc ha
          unfold powModAux
          by_cases h0 : e = 0
          · simp [h0, ha]
          · have hbe : (e == 0) = false := beq_false_of_ne h0
            simp only [hbe, Bool.false_eq_true, ↓reduceIte]
            apply ih
            by_cases ho : e % 2 = 1
            · have hbo : (e % 2 == 1) = true := beq_iff_eq.2 ho
              simp only [hbo, ↓reduceIte]
              exact Nat.mod_lt _ hp_pos
            · have hbo : (e % 2 == 1) = false := beq_false_of_ne ho
              simp only [hbo, Bool.false_eq_true, ↓reduceIte]
              exact ha
      exact haux 25 _ _ _ (Nat.mod_lt _ hp_pos)
    rw [Nat.mod_eq_of_lt hlt_pow, Nat.mod_eq_of_lt hp1] at hm
    exact hne1 hm

private def ladderCerts : List (ℕ × ℕ × List ℕ) :=
  [ (1063, 3, [2, 3, 59]), (1201, 11, [2, 3, 5]), (1373, 2, [2, 7]),
    (1567, 3, [2, 3, 29]), (1801, 11, [2, 3, 5]), (2017, 5, [2, 3, 7]),
    (2251, 7, [2, 3, 5]), (2593, 7, [2, 3]), (2917, 5, [2, 3]),
    (3361, 22, [2, 3, 5, 7]), (3851, 2, [2, 5, 7, 11]), (4357, 2, [2, 3, 11]),
    (4861, 11, [2, 3, 5]), (5501, 2, [2, 5, 11]), (6301, 10, [2, 3, 5, 7]),
    (7057, 5, [2, 3, 7]), (8101, 6, [2, 3, 5]), (9241, 13, [2, 3, 5, 7, 11]),
    (10369, 13, [2, 3]), (11617, 10, [2, 3, 11]), (13313, 3, [2, 13]),
    (15361, 7, [2, 3, 5]), (17497, 5, [2, 3]), (20161, 13, [2, 3, 5, 7]),
    (23041, 11, [2, 3, 5]), (26251, 2, [2, 3, 5, 7]), (30241, 11, [2, 3, 5, 7]),
    (33751, 6, [2, 3, 5]), (38501, 2, [2, 5, 7, 11]), (44101, 6, [2, 3, 5, 7]),
    (50177, 3, [2, 7]), (57601, 7, [2, 3, 5]), (65537, 3, [2]),
    (74699, 2, [2, 13, 17]), (86017, 5, [2, 3, 7]), (96001, 7, [2, 3, 5]),
    (110251, 7, [2, 3, 5, 7]), (126001, 22, [2, 3, 5, 7]), (144061, 2, [2, 3, 5, 7]),
    (163841, 3, [2, 5]), (184321, 13, [2, 3, 5]), (211681, 13, [2, 3, 5, 7]),
    (241921, 17, [2, 3, 5, 7]), (270001, 11, [2, 3, 5]), (311041, 7, [2, 3, 5]),
    (357211, 17, [2, 3, 5, 7]), (408241, 13, [2, 3, 5, 7]), (470597, 2, [2, 7]),
    (525001, 19, [2, 3, 5, 7]), (604801, 11, [2, 3, 5, 7]), (691489, 11, [2, 3, 7]),
    (786433, 10, [2, 3]), (900001, 23, [2, 3, 5]), (1037233, 5, [2, 3, 7]),
    (1190701, 11, [2, 3, 5, 7]), (1350001, 17, [2, 3, 5]), (1543501, 13, [2, 3, 5, 7]),
    (1769473, 5, [2, 3]), (2041201, 13, [2, 3, 5, 7]), (2304961, 19, [2, 3, 5, 7]),
    (2654209, 11, [2, 3]), (3037501, 6, [2, 3, 5]), (3456001, 11, [2, 3, 5]) ]

private def checkChain : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | [_] => true
  | (p, _, _) :: (q, a, fs) :: rest =>
    p < q && 13 * q ≤ 15 * p && checkChain ((q, a, fs) :: rest)

private lemma ladder_all_prime : ∀ c ∈ ladderCerts, c.1.Prime := by
  have hall : ladderCerts.all (fun c => checkLucas c.1 c.2.1 c.2.2) = true := by decide
  intro c hc
  exact prime_of_checkLucas (List.all_eq_true.1 hall c hc)

private lemma ladder_chain_ok : checkChain ladderCerts = true := by decide

private lemma exists_prime_in_chain :
    ∀ (L : List (ℕ × ℕ × List ℕ)) (p0 plast : ℕ) (x : ℝ),
      (∀ c ∈ L, c.1.Prime) → checkChain L = true →
      L.head? = some (p0, (L.head?.map (fun c => c.2.1)).getD 0, (L.head?.map (fun c => c.2.2)).getD []) →
      (L.getLast?.map Prod.fst) = some plast →
      (p0 : ℝ) ≤ x → x < (plast : ℝ) →
      ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (15 / 13 : ℝ) * x := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ hh; simp at hh
  | cons c rest ih =>
    rcases c with ⟨p, a, fs⟩
    intro p0 plast x hpr hch hh hl hlo hhi
    simp only [List.head?, Option.map_some, Option.getD_some, Option.some.injEq, Prod.mk.injEq] at hh
    have hp0 : p = p0 := hh.1
    subst hp0
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hl
      subst hl; linarith
    | cons c2 rest2 =>
      rcases c2 with ⟨q, a2, fs2⟩
      simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at hch
      rcases hch with ⟨⟨hpq, hratio⟩, hch2⟩
      by_cases hxq : x < (q : ℝ)
      · refine ⟨q, hpr (q, a2, fs2) (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hxq, ?_⟩
        have hrat' : (13 : ℝ) * (q : ℝ) ≤ 15 * (p : ℝ) := by exact_mod_cast hratio
        linarith
      · push Not at hxq
        apply ih q plast x
        · intro z hz; exact hpr z (List.mem_cons_of_mem _ hz)
        · exact hch2
        · simp
        · simpa [List.getLast?_cons_cons] using hl
        · exact hxq
        · exact hhi

private lemma exists_prime_15_13_small {x : ℝ} (hlo : 1063 ≤ x) (hhi : x < 3456001) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (15 / 13 : ℝ) * x :=
  exists_prime_in_chain ladderCerts 1063 3456001 x ladder_all_prime ladder_chain_ok rfl rfl hlo hhi

/-! ### Part 3: Elementary Chebyshev short-interval prime theorem (`x ≥ 3_380_000`) -/

private noncomputable def T (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (n : ℝ)

private noncomputable def psi (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n

private noncomputable def theta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ)

private lemma psi_nonneg (x : ℝ) : 0 ≤ psi x :=
  Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private lemma psi_mono {x y : ℝ} (hxy : x ≤ y) : psi x ≤ psi y := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_right (Nat.floor_mono hxy)
  · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg

private lemma psi_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) : psi x = 0 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 hx
  simp [psi, hfl]

private lemma T_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) :
    T x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, psi (x / (k : ℝ)) := by
  unfold T psi
  have hlog : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      Real.log (n : ℝ) = ∑ d ∈ n.divisors, Λ d := fun n _ =>
    (ArithmeticFunction.vonMangoldt_sum).symm
  rw [Finset.sum_congr rfl hlog]
  rw [← Finset.sum_sigma (Finset.Icc 1 ⌊x⌋₊) (fun n => n.divisors) (fun p => Λ p.2),
      ← Finset.sum_sigma (Finset.Icc 1 ⌊x⌋₊) (fun k => Finset.Icc 1 ⌊x / (k : ℝ)⌋₊) (fun p => Λ p.2)]
  apply Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩)
  · intro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnx⟩, ⟨hdn, hn0⟩⟩
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdn
    have hk1 : 1 ≤ n / d := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0, zero_mul] at hmul; omega)
    have hkx : n / d ≤ ⌊x⌋₊ := le_trans (Nat.div_le_self n d) hnx
    have hdk : d ≤ ⌊x / ((n / d : ℕ) : ℝ)⌋₊ := by
      rw [Nat.le_floor_iff (div_nonneg hx (Nat.cast_nonneg _))]
      rw [le_div_iff₀ (Nat.cast_pos.2 hk1)]
      have hcast : ((d : ℝ) * ((n / d : ℕ) : ℝ)) = (n : ℝ) := by
        exact_mod_cast (by rw [mul_comm, hmul])
      rw [hcast]
      exact (Nat.le_floor_iff hx).1 hnx
    exact ⟨⟨hk1, hkx⟩, ⟨hd1, hdk⟩⟩
  · intro ⟨n1, d1⟩ hp1 ⟨n2, d2⟩ hp2 heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hq, hd⟩
    subst hd
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
    have h1 := Nat.div_mul_cancel hp1.2.1
    have h2 := Nat.div_mul_cancel hp2.2.1
    have hn : n1 = n2 := by rw [← h1, ← h2, hq]
    subst hn; rfl
  · intro ⟨k, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hk1, _⟩, ⟨hd1, hdk⟩⟩
    have hkd_le : k * d ≤ ⌊x⌋₊ := by
      rw [Nat.le_floor_iff hx]
      have hle := (Nat.le_floor_iff (div_nonneg hx (Nat.cast_nonneg _))).1 hdk
      rw [le_div_iff₀ (Nat.cast_pos.2 (by omega))] at hle
      have hcast : ((k * d : ℕ) : ℝ) = (d : ℝ) * (k : ℝ) := by push_cast; ring
      rw [hcast]; exact hle
    refine ⟨⟨k * d, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨by nlinarith, hkd_le⟩, ⟨dvd_mul_left d k, by positivity⟩⟩
    · simp [Nat.mul_div_cancel _ (by omega : 0 < d)]
  · intro _ _; rfl

private lemma log_div_le_and_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) / a ≤ Real.log (a / b) ∧ Real.log (a / b) ≤ (a - b) / b := by
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h1
    rw [Real.log_div ha.ne' hb.ne']
    have h2 : b / a - 1 = -((a - b) / a) := by field_simp; ring
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h2 : a / b - 1 = (a - b) / b := by field_simp
    linarith

private lemma T_nat_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N + 1 ≤ T N ∧ T N ≤ (N : ℝ) * Real.log N - N + Real.log N + 1 := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [T]
  | succ k hk ih =>
    have hTsucc : T ((k + 1 : ℕ) : ℝ) = T (k : ℝ) + Real.log ((k + 1 : ℕ) : ℝ) := by
      simp only [T, Nat.floor_natCast]
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hTsucc]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hlg := log_div_le_and_ge hk1_pos hk_pos
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlg
    have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hdiff] at hlg
    have hmul_lo : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlg.2 hk_pos.le
      rwa [mul_one_div_cancel hk_pos.ne'] at this
    have hmul_hi : 1 ≤ ((k + 1 : ℕ) : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) := by
      have := mul_le_mul_of_nonneg_left hlg.1 hk1_pos.le
      rwa [mul_one_div_cancel hk1_pos.ne'] at this
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    constructor
    · rw [hcast] at hmul_lo ⊢; nlinarith [ih.1, hmul_lo]
    · rw [hcast] at hmul_hi ⊢; nlinarith [ih.2, hmul_hi]

private lemma T_abs_sub_le {x : ℝ} (hx : 0 < x) :
    |T x - (x * Real.log x - x)| ≤ max 0 (Real.log x) + 1 := by
  by_cases hx1 : x < 1
  · have hT0 : T x = 0 := by
      have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.2 hx1
      simp [T, hfl]
    rw [hT0, zero_sub, abs_neg]
    have hneg : x * Real.log x - x ≤ 0 := by
      have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
      nlinarith
    have hge : -1 ≤ x * Real.log x - x := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
      rw [Real.log_inv] at h1
      have h2 : x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hx.le
      rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at h2
      linarith
    have hm : 0 ≤ max 0 (Real.log x) := le_max_left _ _
    rw [abs_of_nonpos hneg]
    linarith
  · push Not at hx1
    set N := ⌊x⌋₊
    have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).2 hx1
    have hNx : (N : ℝ) ≤ x := Nat.floor_le hx.le
    have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hTN : T x = T (N : ℝ) := by simp [T, N]
    rw [hTN]
    have hb := T_nat_bounds N hN1
    have hlg := log_div_le_and_ge hx hNpos
    rw [Real.log_div hx.ne' hNpos.ne'] at hlg
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have hlogx_ge : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hNpos hNx
    have hf_inc : (N : ℝ) * Real.log N - N ≤ x * Real.log x - x := by
      have h1 : x * (Real.log x - Real.log N) ≥ x - N := by
        have := mul_le_mul_of_nonneg_left hlg.1 hx.le
        rwa [mul_div_cancel₀ _ hx.ne'] at this
      nlinarith
    have hf_diff : x * Real.log x - x - ((N : ℝ) * Real.log N - N) ≤ Real.log x := by
      have h1 : (N : ℝ) * (Real.log x - Real.log N) ≤ x - N := by
        have := mul_le_mul_of_nonneg_left hlg.2 hNpos.le
        rwa [mul_div_cancel₀ _ hNpos.ne'] at this
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
      nlinarith
    have hmax : max 0 (Real.log x) = Real.log x := max_eq_right (Real.log_nonneg hx1)
    rw [hmax, abs_le]
    constructor <;> linarith

/-! ### Part 3b: Abel summation for Chebyshev identities -/

private lemma T_div_eq_sum_indicator {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    T (x / (d : ℝ)) =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (if d ∣ k then (1 : ℝ) else 0) * psi (x / (k : ℝ)) := by
  have hxd : 0 ≤ x / (d : ℝ) := div_nonneg hx (Nat.cast_nonneg d)
  rw [T_eq_sum_psi hxd]
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun j _ => d * j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    rcases hj with ⟨hj1, hjx⟩
    have hjx' := (Nat.le_floor_iff hxd).1 hjx
    rw [le_div_iff₀ (Nat.cast_pos.2 hd)] at hjx'
    refine ⟨⟨by nlinarith, (Nat.le_floor_iff hx).2 ?_⟩, dvd_mul_right d j⟩
    have hc : ((d * j : ℕ) : ℝ) = (j : ℝ) * (d : ℝ) := by push_cast; ring
    rw [hc]; exact hjx'
  · intro j1 _ j2 _ heq; exact Nat.eq_of_mul_eq_mul_left hd heq
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk1, hkx⟩, ⟨j, rfl⟩⟩
    have hj1 : 1 ≤ j := by
      by_contra h0; push Not at h0
      have : j = 0 := by omega
      subst this; omega
    refine ⟨j, Finset.mem_Icc.2 ⟨hj1, (Nat.le_floor_iff hxd).2 ?_⟩, rfl⟩
    rw [le_div_iff₀ (Nat.cast_pos.2 hd)]
    have hkx' := (Nat.le_floor_iff hx).1 hkx
    have hc : (j : ℝ) * (d : ℝ) = ((d * j : ℕ) : ℝ) := by push_cast; ring
    rw [hc]; exact hkx'
  · intro j _
    rw [Nat.cast_mul, div_mul_eq_div_div]

private lemma abel_sum_Icc (N : ℕ) (S : ℕ → ℤ) (f : ℕ → ℝ) (hS0 : S 0 = 0) (hfN : f (N + 1) = 0) :
    ∑ k ∈ Finset.Icc 1 N, ((S k - S (k - 1) : ℤ) : ℝ) * f k =
      ∑ k ∈ Finset.Icc 1 N, (S k : ℝ) * (f k - f (k + 1)) := by
  suffices hgen : ∀ M : ℕ,
      ∑ k ∈ Finset.Icc 1 M, ((S k - S (k - 1) : ℤ) : ℝ) * f k =
        (∑ k ∈ Finset.Icc 1 M, (S k : ℝ) * (f k - f (k + 1))) + (S M : ℝ) * f (M + 1) by
    rw [hgen N, hfN, mul_zero, add_zero]
  intro M
  induction M with
  | zero => simp [hS0]
  | succ r ihr =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ihr]
    simp only [Nat.add_sub_cancel, Int.cast_sub]
    ring

private lemma floor_sub_floor_pred (k d : ℕ) (hd : 0 < d) (hk : 1 ≤ k) :
    ((k / d : ℕ) : ℤ) - (((k - 1) / d : ℕ) : ℤ) = if d ∣ k then 1 else 0 := by
  by_cases hdiv : d ∣ k
  · rw [if_pos hdiv]
    rcases hdiv with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      by_contra h0; push Not at h0
      have : q = 0 := by omega
      subst this; omega
    have h1 : k / d = q := by rw [hq, Nat.mul_div_cancel_left q hd]
    have h2 : (k - 1) / d = q - 1 := by
      have hdq : d ≤ d * q := by nlinarith
      have hkm : k - 1 = d * (q - 1) + (d - 1) := by
        have hsub : d * (q - 1) = d * q - d := by simpa using Nat.mul_sub_left_distrib d q 1
        omega
      rw [hkm, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero]
    rw [h1, h2]; omega
  · rw [if_neg hdiv]
    have hmod_pos : 0 < k % d := Nat.pos_of_ne_zero (fun h => hdiv (Nat.dvd_of_mod_eq_zero h))
    have hmod_lt : k % d < d := Nat.mod_lt k hd
    have hkm : k - 1 = d * (k / d) + (k % d - 1) := by
      have hdm := Nat.div_add_mod k d
      omega
    have h2 : (k - 1) / d = k / d := by
      rw [hkm, Nat.mul_add_div hd]
      have hlt : k % d - 1 < d := by omega
      rw [Nat.div_eq_of_lt hlt, add_zero]
    rw [h2, sub_self]

/-! ### Part 3c: Cheb-30 and ad210 identities -/

private def S30 (k : ℕ) : ℤ :=
  (k : ℤ) - (k / 2 : ℕ) - (k / 3 : ℕ) - (k / 5 : ℕ) + (k / 30 : ℕ)

private def S210 (k : ℕ) : ℤ :=
  (k : ℤ) - (k / 2 : ℕ) - (k / 3 : ℕ) - (k / 5 : ℕ) + (k / 6 : ℕ) -
    (k / 7 : ℕ) + (k / 70 : ℕ) - (k / 210 : ℕ)

private lemma S30_mod (k : ℕ) : S30 k = S30 (k % 30) := by
  unfold S30
  have h1 : k = 30 * (k / 30) + k % 30 := (Nat.div_add_mod k 30).symm
  have h2 : k / 2 = 15 * (k / 30) + (k % 30) / 2 := by omega
  have h3 : k / 3 = 10 * (k / 30) + (k % 30) / 3 := by omega
  have h5 : k / 5 = 6 * (k / 30) + (k % 30) / 5 := by omega
  have h30 : (k % 30) / 30 = 0 := Nat.div_eq_of_lt (Nat.mod_lt k (by omega))
  omega

private lemma S210_mod (k : ℕ) : S210 k = S210 (k % 210) := by
  unfold S210
  have h1 : k = 210 * (k / 210) + k % 210 := (Nat.div_add_mod k 210).symm
  have h2 : k / 2 = 105 * (k / 210) + (k % 210) / 2 := by omega
  have h3 : k / 3 = 70 * (k / 210) + (k % 210) / 3 := by omega
  have h5 : k / 5 = 42 * (k / 210) + (k % 210) / 5 := by omega
  have h6 : k / 6 = 35 * (k / 210) + (k % 210) / 6 := by omega
  have h7 : k / 7 = 30 * (k / 210) + (k % 210) / 7 := by omega
  have h70 : k / 70 = 3 * (k / 210) + (k % 210) / 70 := by omega
  have h210 : (k % 210) / 210 = 0 := Nat.div_eq_of_lt (Nat.mod_lt k (by omega))
  omega

private lemma S30_le_one (k : ℕ) : S30 k ≤ 1 := by
  rw [S30_mod]
  have h : ∀ r : Fin 30, S30 r.val ≤ 1 := by decide
  exact h ⟨k % 30, Nat.mod_lt k (by omega)⟩

private lemma S210_bounds (k : ℕ) : 0 ≤ S210 k ∧ S210 k ≤ 2 := by
  rw [S210_mod]
  have h : ∀ (a : Fin 14) (b : Fin 15), 0 ≤ S210 (15 * a.val + b.val) ∧ S210 (15 * a.val + b.val) ≤ 2 := by
    decide
  have hlt : k % 210 < 210 := Nat.mod_lt k (by omega)
  have hEq : 15 * ((k % 210) / 15) + (k % 210) % 15 = k % 210 := Nat.div_add_mod _ 15
  have hres := h ⟨(k % 210) / 15, by omega⟩ ⟨(k % 210) % 15, Nat.mod_lt _ (by omega)⟩
  dsimp only at hres
  rwa [hEq] at hres

private lemma S210_ge_one_ranges (k : ℕ) :
    ((1 ≤ k ∧ k ≤ 9) ∨ (11 ≤ k ∧ k ≤ 14) ∨ (17 ≤ k ∧ k ≤ 20)) → 1 ≤ S210 k := by
  intro hk
  have h : ∀ r : Fin 21, ((1 ≤ r.val ∧ r.val ≤ 9) ∨ (11 ≤ r.val ∧ r.val ≤ 14) ∨ (17 ≤ r.val ∧ r.val ≤ 20)) →
      1 ≤ S210 r.val := by decide
  exact h ⟨k, by omega⟩ hk

private lemma S210_le_one_upto_72 (k : ℕ) (hk : k ≤ 72) (h13 : k ≠ 13) (h19 : k ≠ 19) :
    S210 k ≤ 1 := by
  have h : ∀ (a : Fin 8) (b : Fin 10),
      10 * a.val + b.val ≤ 72 → 10 * a.val + b.val ≠ 13 → 10 * a.val + b.val ≠ 19 →
      S210 (10 * a.val + b.val) ≤ 1 := by decide
  have hEq : 10 * (k / 10) + k % 10 = k := Nat.div_add_mod k 10
  have hres := h ⟨k / 10, by omega⟩ ⟨k % 10, Nat.mod_lt _ (by omega)⟩
  dsimp only at hres
  rw [hEq] at hres
  exact hres hk h13 h19

private lemma int_ite_one_zero_cast (P : Prop) [Decidable P] :
    (((if P then (1 : ℤ) else 0) : ℤ) : ℝ) = if P then (1 : ℝ) else 0 := by
  split_ifs <;> simp

private noncomputable def H30 (x : ℝ) : ℝ :=
  T x - T (x / 2) - T (x / 3) - T (x / 5) + T (x / 30)

private noncomputable def H210 (x : ℝ) : ℝ :=
  T x - T (x / 2) - T (x / 3) - T (x / 5) + T (x / 6) - T (x / 7) + T (x / 70) - T (x / 210)

private lemma H30_eq_abel {x : ℝ} (hx : 0 ≤ x) :
    H30 x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (S30 k : ℝ) * (psi (x / k) - psi (x / (k + 1))) := by
  unfold H30
  have hT1 : T x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) * psi (x / k) := by
    rw [T_eq_sum_psi hx]; simp
  have h2 := T_div_eq_sum_indicator hx (d := 2) (by omega); simp only [Nat.cast_ofNat] at h2
  have h3 := T_div_eq_sum_indicator hx (d := 3) (by omega); simp only [Nat.cast_ofNat] at h3
  have h5 := T_div_eq_sum_indicator hx (d := 5) (by omega); simp only [Nat.cast_ofNat] at h5
  have h30 := T_div_eq_sum_indicator hx (d := 30) (by omega); simp only [Nat.cast_ofNat] at h30
  rw [hT1, h2, h3, h5, h30]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
  have hcongr : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊,
      1 * psi (x / k) - (if 2 ∣ k then (1 : ℝ) else 0) * psi (x / k) -
        (if 3 ∣ k then (1 : ℝ) else 0) * psi (x / k) -
        (if 5 ∣ k then (1 : ℝ) else 0) * psi (x / k) +
        (if 30 ∣ k then (1 : ℝ) else 0) * psi (x / k) =
      ((S30 k - S30 (k - 1) : ℤ) : ℝ) * psi (x / k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hc : S30 k - S30 (k - 1) =
        1 - (if 2 ∣ k then 1 else 0) - (if 3 ∣ k then 1 else 0) -
          (if 5 ∣ k then 1 else 0) + (if 30 ∣ k then 1 else 0) := by
      unfold S30
      have f2 := floor_sub_floor_pred k 2 (by omega) hk1
      have f3 := floor_sub_floor_pred k 3 (by omega) hk1
      have f5 := floor_sub_floor_pred k 5 (by omega) hk1
      have f30 := floor_sub_floor_pred k 30 (by omega) hk1
      have hksub : ((k : ℤ) - ((k - 1 : ℕ) : ℤ)) = 1 := by omega
      linarith only [f2, f3, f5, f30, hksub]
    rw [hc]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_one, int_ite_one_zero_cast]
    ring
  rw [Finset.sum_congr rfl hcongr]
  have hfN : psi (x / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) = 0 := by
    apply psi_eq_zero_of_lt_one
    rw [div_lt_one (Nat.cast_pos.2 (Nat.succ_pos _))]
    push_cast; exact Nat.lt_floor_add_one x
  have h := abel_sum_Icc ⌊x⌋₊ S30 (fun k => psi (x / (k : ℝ))) (by decide) hfN
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma S210_diff (k : ℕ) (hk1 : 1 ≤ k) :
    S210 k - S210 (k - 1) =
      1 - (if 2 ∣ k then 1 else 0) - (if 3 ∣ k then 1 else 0) -
        (if 5 ∣ k then 1 else 0) + (if 6 ∣ k then 1 else 0) -
        (if 7 ∣ k then 1 else 0) + (if 70 ∣ k then 1 else 0) -
        (if 210 ∣ k then 1 else 0) := by
  unfold S210
  have f2 := floor_sub_floor_pred k 2 (by omega) hk1
  have f3 := floor_sub_floor_pred k 3 (by omega) hk1
  have f5 := floor_sub_floor_pred k 5 (by omega) hk1
  have f6 := floor_sub_floor_pred k 6 (by omega) hk1
  have f7 := floor_sub_floor_pred k 7 (by omega) hk1
  have f70 := floor_sub_floor_pred k 70 (by omega) hk1
  have f210 := floor_sub_floor_pred k 210 (by omega) hk1
  have hksub : ((k : ℤ) - ((k - 1 : ℕ) : ℤ)) = 1 := by omega
  linarith only [f2, f3, f5, f6, f7, f70, f210, hksub]

private lemma H210_eq_abel {x : ℝ} (hx : 0 ≤ x) :
    H210 x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (S210 k : ℝ) * (psi (x / k) - psi (x / (k + 1))) := by
  unfold H210
  have hT1 : T x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) * psi (x / k) := by
    rw [T_eq_sum_psi hx]; simp
  have h2 := T_div_eq_sum_indicator hx (d := 2) (by omega); simp only [Nat.cast_ofNat] at h2
  have h3 := T_div_eq_sum_indicator hx (d := 3) (by omega); simp only [Nat.cast_ofNat] at h3
  have h5 := T_div_eq_sum_indicator hx (d := 5) (by omega); simp only [Nat.cast_ofNat] at h5
  have h6 := T_div_eq_sum_indicator hx (d := 6) (by omega); simp only [Nat.cast_ofNat] at h6
  have h7 := T_div_eq_sum_indicator hx (d := 7) (by omega); simp only [Nat.cast_ofNat] at h7
  have h70 := T_div_eq_sum_indicator hx (d := 70) (by omega); simp only [Nat.cast_ofNat] at h70
  have h210 := T_div_eq_sum_indicator hx (d := 210) (by omega); simp only [Nat.cast_ofNat] at h210
  rw [hT1, h2, h3, h5, h6, h7, h70, h210]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
  have hcongr : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊,
      1 * psi (x / k) - (if 2 ∣ k then (1 : ℝ) else 0) * psi (x / k) -
        (if 3 ∣ k then (1 : ℝ) else 0) * psi (x / k) -
        (if 5 ∣ k then (1 : ℝ) else 0) * psi (x / k) +
        (if 6 ∣ k then (1 : ℝ) else 0) * psi (x / k) -
        (if 7 ∣ k then (1 : ℝ) else 0) * psi (x / k) +
        (if 70 ∣ k then (1 : ℝ) else 0) * psi (x / k) -
        (if 210 ∣ k then (1 : ℝ) else 0) * psi (x / k) =
      ((S210 k - S210 (k - 1) : ℤ) : ℝ) * psi (x / k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    rw [← sub_mul, ← sub_mul, ← sub_mul, ← add_mul, ← sub_mul, ← add_mul, ← sub_mul]
    congr 1
    rw [S210_diff k hk1]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_one, int_ite_one_zero_cast]
  rw [Finset.sum_congr rfl hcongr]
  have hfN : psi (x / ((⌊x⌋₊ + 1 : ℕ) : ℝ)) = 0 := by
    apply psi_eq_zero_of_lt_one
    rw [div_lt_one (Nat.cast_pos.2 (Nat.succ_pos _))]
    push_cast; exact Nat.lt_floor_add_one x
  have h := abel_sum_Icc ⌊x⌋₊ S210 (fun k => psi (x / (k : ℝ))) (by decide) hfN
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma sum_psi_diff_Icc (x : ℝ) (a b : ℕ) (_ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (psi (x / (k : ℝ)) - psi (x / ((k : ℝ) + 1))) =
      psi (x / (a : ℝ)) - psi (x / ((b : ℝ) + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast; ring

private lemma psi_diff_nonneg {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ psi (x / (k : ℝ)) - psi (x / ((k : ℝ) + 1)) := by
  have hle : x / ((k : ℝ) + 1) ≤ x / (k : ℝ) :=
    div_le_div_of_nonneg_left hx (Nat.cast_pos.2 (by omega)) (by linarith)
  linarith [psi_mono hle]

private lemma psi_floor_succ_eq_zero (x : ℝ) : psi (x / ((⌊x⌋₊ : ℝ) + 1)) = 0 := by
  apply psi_eq_zero_of_lt_one
  rw [div_lt_one (by positivity)]
  exact Nat.lt_floor_add_one x

private lemma H30_le_psi {x : ℝ} (hx : 0 ≤ x) : H30 x ≤ psi x := by
  rw [H30_eq_abel hx]
  by_cases hN : ⌊x⌋₊ = 0
  · simp [hN, psi_nonneg]
  · have h1 : 1 ≤ ⌊x⌋₊ := Nat.pos_of_ne_zero hN
    calc ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (S30 k : ℝ) * (psi (x / k) - psi (x / (k + 1)))
        ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) * (psi (x / k) - psi (x / (k + 1))) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          have hS : (S30 k : ℝ) ≤ 1 := by exact_mod_cast S30_le_one k
          exact mul_le_mul_of_nonneg_right hS (psi_diff_nonneg hx hk1)
      _ = psi (x / (1 : ℕ)) - psi (x / ((⌊x⌋₊ : ℝ) + 1)) := by
          simp only [one_mul]
          exact sum_psi_diff_Icc x 1 ⌊x⌋₊ (le_refl 1) h1
      _ = psi x := by
          rw [Nat.cast_one, div_one, psi_floor_succ_eq_zero, sub_zero]

private lemma H210_ge_step0 {x : ℝ} (hx : 0 ≤ x) : psi x - psi (x / 10) ≤ H210 x := by
  rw [H210_eq_abel hx]
  by_cases hN : ⌊x⌋₊ = 0
  · have hlt : x < 1 := Nat.floor_eq_zero.1 hN
    rw [psi_eq_zero_of_lt_one hlt, psi_eq_zero_of_lt_one (by linarith)]
    simp [hN]
  · have h1 : 1 ≤ ⌊x⌋₊ := Nat.pos_of_ne_zero hN
    let M := min ⌊x⌋₊ 9
    have hM1 : 1 ≤ M := by omega
    have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 ⌊x⌋₊ := Finset.Icc_subset_Icc_right (min_le_left _ _)
    calc psi x - psi (x / 10)
        ≤ psi (x / (1 : ℕ)) - psi (x / ((M : ℝ) + 1)) := by
          simp only [Nat.cast_one, div_one]
          by_cases h9 : ⌊x⌋₊ ≤ 9
          · have hM : M = ⌊x⌋₊ := min_eq_left h9
            rw [hM, psi_floor_succ_eq_zero]
            linarith [psi_nonneg (x / 10)]
          · have hM : M = 9 := min_eq_right (by omega)
            rw [hM]; norm_num
      _ = ∑ k ∈ Finset.Icc 1 M, (psi (x / k) - psi (x / (k + 1))) :=
          (sum_psi_diff_Icc x 1 M (le_refl 1) hM1).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 M, (S210 k : ℝ) * (psi (x / k) - psi (x / (k + 1))) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          have hk9 : k ≤ 9 := le_trans (Finset.mem_Icc.1 hk).2 (min_le_right _ _)
          have hS : (1 : ℝ) ≤ (S210 k : ℝ) := by exact_mod_cast S210_ge_one_ranges k (Or.inl ⟨hk1, hk9⟩)
          simpa [one_mul] using mul_le_mul_of_nonneg_right hS (psi_diff_nonneg hx hk1)
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (S210 k : ℝ) * (psi (x / k) - psi (x / (k + 1))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro k hk _
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          have hS : (0 : ℝ) ≤ (S210 k : ℝ) := by exact_mod_cast (S210_bounds k).1
          exact mul_nonneg hS (psi_diff_nonneg hx hk1)

private lemma H210_ge_step1 {x : ℝ} (hx : 21 ≤ x) :
    (psi x - psi (x / 10)) + (psi (x / 11) - psi (x / 15)) + (psi (x / 17) - psi (x / 21)) ≤ H210 x := by
  have hx0 : 0 ≤ x := by linarith
  rw [H210_eq_abel hx0]
  have h21 : 21 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  let A := Finset.Icc 1 9 ∪ Finset.Icc 11 14 ∪ Finset.Icc 17 20
  have hAsub : A ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro k hk
    simp only [A, Finset.mem_union, Finset.mem_Icc] at hk ⊢
    omega
  have hdisj1 : Disjoint (Finset.Icc 1 9) (Finset.Icc 11 14) := by decide
  have hdisj2 : Disjoint (Finset.Icc 1 9 ∪ Finset.Icc 11 14) (Finset.Icc 17 20) := by decide
  have hsumA :
      ∑ k ∈ A, (psi (x / k) - psi (x / (k + 1))) =
        (psi x - psi (x / 10)) + (psi (x / 11) - psi (x / 15)) + (psi (x / 17) - psi (x / 21)) := by
    simp only [A]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    rw [sum_psi_diff_Icc x 1 9 (by omega) (by omega),
        sum_psi_diff_Icc x 11 14 (by omega) (by omega),
        sum_psi_diff_Icc x 17 20 (by omega) (by omega)]
    norm_num
  rw [← hsumA]
  calc ∑ k ∈ A, (psi (x / k) - psi (x / (k + 1)))
      ≤ ∑ k ∈ A, (S210 k : ℝ) * (psi (x / k) - psi (x / (k + 1))) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkA : (1 ≤ k ∧ k ≤ 9) ∨ (11 ≤ k ∧ k ≤ 14) ∨ (17 ≤ k ∧ k ≤ 20) := by
          simp only [A, Finset.mem_union, Finset.mem_Icc] at hk; omega
        have hk1 : 1 ≤ k := by omega
        have hS : (1 : ℝ) ≤ (S210 k : ℝ) := by exact_mod_cast S210_ge_one_ranges k hkA
        simpa [one_mul] using mul_le_mul_of_nonneg_right hS (psi_diff_nonneg hx0 hk1)
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (S210 k : ℝ) * (psi (x / k) - psi (x / (k + 1))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hAsub
        intro k hk _
        have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
        have hS : (0 : ℝ) ≤ (S210 k : ℝ) := by exact_mod_cast (S210_bounds k).1
        exact mul_nonneg hS (psi_diff_nonneg hx0 hk1)

private lemma H210_le_step1 {x : ℝ} (hx : 73 ≤ x) :
    H210 x ≤ psi x + (psi (x / 13) - psi (x / 14)) + (psi (x / 19) - psi (x / 20)) + psi (x / 73) := by
  have hx0 : 0 ≤ x := by linarith
  rw [H210_eq_abel hx0]
  have h73 : 73 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  let w : ℕ → ℝ := fun k =>
    1 + (if k = 13 then 1 else 0) + (if k = 19 then 1 else 0) + (if 73 ≤ k then 1 else 0)
  have hSle : ∀ k ∈ Finset.Icc 1 ⌊x⌋₊, (S210 k : ℝ) ≤ w k := by
    intro k hk
    by_cases h72 : k ≤ 72
    · by_cases h13 : k = 13
      · subst h13; simp only [w]; have : (S210 13 : ℝ) ≤ 2 := by exact_mod_cast (S210_bounds 13).2
        norm_num; linarith
      · by_cases h19 : k = 19
        · subst h19; simp only [w]; have : (S210 19 : ℝ) ≤ 2 := by exact_mod_cast (S210_bounds 19).2
          norm_num; linarith
        · have h1 : (S210 k : ℝ) ≤ 1 := by exact_mod_cast S210_le_one_upto_72 k h72 h13 h19
          have : ¬ (73 ≤ k) := by omega
          simp [w, h13, h19, this, h1]
    · have h2 : (S210 k : ℝ) ≤ 2 := by exact_mod_cast (S210_bounds k).2
      have hge73 : 73 ≤ k := by omega
      have h13 : k ≠ 13 := by omega
      have h19 : k ≠ 19 := by omega
      simp only [w, h13, h19, hge73, ↓reduceIte]; linarith
  calc ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (S210 k : ℝ) * (psi (x / k) - psi (x / (k + 1)))
      ≤ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, w k * (psi (x / k) - psi (x / (k + 1))) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
        exact mul_le_mul_of_nonneg_right (hSle k hk) (psi_diff_nonneg hx0 hk1)
    _ = psi x + (psi (x / 13) - psi (x / 14)) + (psi (x / 19) - psi (x / 20)) + psi (x / 73) := by
        simp only [w, add_mul, one_mul, Finset.sum_add_distrib]
        have s1 : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (psi (x / k) - psi (x / (k + 1))) = psi x := by
          rw [sum_psi_diff_Icc x 1 ⌊x⌋₊ (le_refl 1) (by omega), Nat.cast_one, div_one,
              psi_floor_succ_eq_zero, sub_zero]
        have s13 : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (if k = 13 then (1 : ℝ) else 0) * (psi (x / k) - psi (x / (k + 1))) =
            psi (x / 13) - psi (x / 14) := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc]
          have : 1 ≤ 13 ∧ 13 ≤ ⌊x⌋₊ := by omega
          simp [this]; norm_num
        have s19 : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (if k = 19 then (1 : ℝ) else 0) * (psi (x / k) - psi (x / (k + 1))) =
            psi (x / 19) - psi (x / 20) := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_Icc]
          have : 1 ≤ 19 ∧ 19 ≤ ⌊x⌋₊ := by omega
          simp [this]; norm_num
        have s73 : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (if 73 ≤ k then (1 : ℝ) else 0) * (psi (x / k) - psi (x / (k + 1))) =
            psi (x / 73) := by
          simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
          have hfilt : (Finset.Icc 1 ⌊x⌋₊).filter (fun k => 73 ≤ k) = Finset.Icc 73 ⌊x⌋₊ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hfilt, sum_psi_diff_Icc x 73 ⌊x⌋₊ (by omega) h73, psi_floor_succ_eq_zero, sub_zero]
          norm_num
        rw [s1, s13, s19, s73]

/-! ### Part 3d: Explicit rational bounds on `A30` and `A210` -/

private noncomputable def A30 : ℝ :=
  (14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5) / 30

private noncomputable def A210 : ℝ :=
  (2 / 105 : ℝ) * (17 * Real.log 2 + 9 * Real.log 3 + 10 * Real.log 5 + 7 * Real.log 7)

private lemma A30_identity (x : ℝ) (hx : 0 < x) :
    (x * Real.log x - x) -
      ((x / 2) * Real.log (x / 2) - x / 2) -
      ((x / 3) * Real.log (x / 3) - x / 3) -
      ((x / 5) * Real.log (x / 5) - x / 5) +
      ((x / 30) * Real.log (x / 30) - x / 30) = A30 * x := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div hx.ne' (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_div hx.ne' (by norm_num : (5 : ℝ) ≠ 0),
      Real.log_div hx.ne' (by norm_num : (30 : ℝ) ≠ 0), h30]
  unfold A30; ring

private lemma A210_identity (x : ℝ) (hx : 0 < x) :
    (x * Real.log x - x) -
      ((x / 2) * Real.log (x / 2) - x / 2) -
      ((x / 3) * Real.log (x / 3) - x / 3) -
      ((x / 5) * Real.log (x / 5) - x / 5) +
      ((x / 6) * Real.log (x / 6) - x / 6) -
      ((x / 7) * Real.log (x / 7) - x / 7) +
      ((x / 70) * Real.log (x / 70) - x / 70) -
      ((x / 210) * Real.log (x / 210) - x / 210) = A210 * x := by
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    have : (6 : ℝ) = 2 * 3 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num)]
  have h70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by
    have : (70 : ℝ) = 2 * 5 * 7 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    have : (210 : ℝ) = 2 * 3 * 5 * 7 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div hx.ne' (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_div hx.ne' (by norm_num : (5 : ℝ) ≠ 0),
      Real.log_div hx.ne' (by norm_num : (6 : ℝ) ≠ 0),
      Real.log_div hx.ne' (by norm_num : (7 : ℝ) ≠ 0),
      Real.log_div hx.ne' (by norm_num : (70 : ℝ) ≠ 0),
      Real.log_div hx.ne' (by norm_num : (210 : ℝ) ≠ 0), h6, h70, h210]
  unfold A210; ring

private lemma H30_err {x : ℝ} (hx : 1 ≤ x) :
    |H30 x - A30 * x| ≤ 5 * Real.log x + 5 := by
  have hx0 : 0 < x := by linarith
  have hlog_le : ∀ d : ℝ, 1 ≤ d → max 0 (Real.log (x / d)) ≤ Real.log x := by
    intro d hd
    exact max_le (Real.log_nonneg hx) (Real.log_le_log (div_pos hx0 (by linarith)) (div_le_self hx0.le hd))
  have e1 := T_abs_sub_le hx0
  have e2 := T_abs_sub_le (div_pos hx0 (by norm_num : (0 : ℝ) < 2))
  have e3 := T_abs_sub_le (div_pos hx0 (by norm_num : (0 : ℝ) < 3))
  have e5 := T_abs_sub_le (div_pos hx0 (by norm_num : (0 : ℝ) < 5))
  have e30 := T_abs_sub_le (div_pos hx0 (by norm_num : (0 : ℝ) < 30))
  have hid := A30_identity x hx0
  have hsub : H30 x - A30 * x =
      (T x - (x * Real.log x - x)) -
      (T (x / 2) - ((x / 2) * Real.log (x / 2) - x / 2)) -
      (T (x / 3) - ((x / 3) * Real.log (x / 3) - x / 3)) -
      (T (x / 5) - ((x / 5) * Real.log (x / 5) - x / 5)) +
      (T (x / 30) - ((x / 30) * Real.log (x / 30) - x / 30)) := by
    unfold H30; linarith
  rw [hsub]
  rw [abs_le] at e1 e2 e3 e5 e30 ⊢
  have m1 : max 0 (Real.log x) = Real.log x := max_eq_right (Real.log_nonneg hx)
  have m2 := hlog_le 2 (by norm_num)
  have m3 := hlog_le 3 (by norm_num)
  have m5 := hlog_le 5 (by norm_num)
  have m30 := hlog_le 30 (by norm_num)
  constructor <;> linarith

private lemma H210_err {x : ℝ} (hx : 1 ≤ x) :
    |H210 x - A210 * x| ≤ 8 * Real.log x + 8 := by
  have hx0 : 0 < x := by linarith
  have hlog_le : ∀ d : ℝ, 1 ≤ d → max 0 (Real.log (x / d)) ≤ Real.log x := by
    intro d hd
    exact max_le (Real.log_nonneg hx) (Real.log_le_log (div_pos hx0 (by linarith)) (div_le_self hx0.le hd))
  have e1 := T_abs_sub_le hx0
  have e2 := T_abs_sub_le (div_pos hx0 (by norm_num : (0 : ℝ) < 2))
  have e3 := T_abs_sub_le (div_pos hx0 (by norm_num : (0 : ℝ) < 3))
  have e5 := T_abs_sub_le (div_pos hx0 (by norm_num : (0 : ℝ) < 5))
  have e6 := T_abs_sub_le (div_pos hx0 (by norm_num : (0 : ℝ) < 6))
  have e7 := T_abs_sub_le (div_pos hx0 (by norm_num : (0 : ℝ) < 7))
  have e70 := T_abs_sub_le (div_pos hx0 (by norm_num : (0 : ℝ) < 70))
  have e210 := T_abs_sub_le (div_pos hx0 (by norm_num : (0 : ℝ) < 210))
  have hid := A210_identity x hx0
  have hsub : H210 x - A210 * x =
      (T x - (x * Real.log x - x)) -
      (T (x / 2) - ((x / 2) * Real.log (x / 2) - x / 2)) -
      (T (x / 3) - ((x / 3) * Real.log (x / 3) - x / 3)) -
      (T (x / 5) - ((x / 5) * Real.log (x / 5) - x / 5)) +
      (T (x / 6) - ((x / 6) * Real.log (x / 6) - x / 6)) -
      (T (x / 7) - ((x / 7) * Real.log (x / 7) - x / 7)) +
      (T (x / 70) - ((x / 70) * Real.log (x / 70) - x / 70)) -
      (T (x / 210) - ((x / 210) * Real.log (x / 210) - x / 210)) := by
    unfold H210; linarith
  rw [hsub]
  rw [abs_le] at e1 e2 e3 e5 e6 e7 e70 e210 ⊢
  have m1 : max 0 (Real.log x) = Real.log x := max_eq_right (Real.log_nonneg hx)
  have m2 := hlog_le 2 (by norm_num)
  have m3 := hlog_le 3 (by norm_num)
  have m5 := hlog_le 5 (by norm_num)
  have m6 := hlog_le 6 (by norm_num)
  have m7 := hlog_le 7 (by norm_num)
  have m70 := hlog_le 70 (by norm_num)
  have m210 := hlog_le 210 (by norm_num)
  constructor <;> linarith

private lemma log_constants_bounds :
    (9212 / 10000 : ℝ) ≤ A30 ∧ (9787 / 10000 : ℝ) ≤ A210 ∧ A210 ≤ (9789 / 10000 : ℝ) := by
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h3 := log_div_le_and_ge (a := (531441 : ℝ)) (b := 524288) (by norm_num) (by norm_num)
  have h3eq : Real.log (531441 / 524288 : ℝ) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have ha : (531441 : ℝ) = 3 ^ 12 := by norm_num
    have hb : (524288 : ℝ) = 2 ^ 19 := by norm_num
    rw [ha, hb, Real.log_pow, Real.log_pow]; push_cast; ring
  rw [h3eq] at h3
  have h5 := log_div_le_and_ge (a := (128 : ℝ)) (b := 125) (by norm_num) (by norm_num)
  have h5eq : Real.log (128 / 125 : ℝ) = 7 * Real.log 2 - 3 * Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have ha : (128 : ℝ) = 2 ^ 7 := by norm_num
    have hb : (125 : ℝ) = 5 ^ 3 := by norm_num
    rw [ha, hb, Real.log_pow, Real.log_pow]; push_cast; ring
  rw [h5eq] at h5
  have h7 := log_div_le_and_ge (a := (50 : ℝ)) (b := 49) (by norm_num) (by norm_num)
  have h7eq : Real.log (50 / 49 : ℝ) = Real.log 2 + 2 * Real.log 5 - 2 * Real.log 7 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have ha : (50 : ℝ) = 2 * 5 ^ 2 := by norm_num
    have hb : (49 : ℝ) = 7 ^ 2 := by norm_num
    rw [ha, hb, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
  rw [h7eq] at h7
  unfold A30 A210
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! ### Part 3e: Step 0 and Step 1 explicit bounds on `psi` and `theta` -/

private lemma psi_lower_step0 {x : ℝ} (hx : 1 ≤ x) :
    (9212 / 10000 : ℝ) * x - 5 * Real.log x - 5 ≤ psi x := by
  have h1 := H30_le_psi (by linarith)
  have h2 := (abs_le.1 (H30_err hx)).1
  have hA := log_constants_bounds.1
  nlinarith

private lemma psi_upper_step0_aux (N : ℕ) :
    ∀ x : ℝ, 1 ≤ x → ⌊x⌋₊ ≤ N →
      psi x ≤ (10 / 9 : ℝ) * (9789 / 10000 : ℝ) * x + 2 * (Real.log x) ^ 2 + 8 * Real.log x + 10 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x hx hfl
    have hlog10_lo : (2.302 : ℝ) < Real.log 10 := by
      have h2 := Real.log_two_gt_d9
      have h5 := log_div_le_and_ge (a := (128 : ℝ)) (b := 125) (by norm_num) (by norm_num)
      have h5eq : Real.log (128 / 125 : ℝ) = 7 * Real.log 2 - 3 * Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num)]
        have ha : (128 : ℝ) = 2 ^ 7 := by norm_num
        have hb : (125 : ℝ) = 5 ^ 3 := by norm_num
        rw [ha, hb, Real.log_pow, Real.log_pow]; push_cast; ring
      rw [h5eq] at h5
      have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
        have : (10 : ℝ) = 2 * 5 := by norm_num
        rw [this, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    have hlog10_hi : Real.log 10 < (2.303 : ℝ) := by
      have h2 := Real.log_two_lt_d9
      have h5 := log_div_le_and_ge (a := (128 : ℝ)) (b := 125) (by norm_num) (by norm_num)
      have h5eq : Real.log (128 / 125 : ℝ) = 7 * Real.log 2 - 3 * Real.log 5 := by
        rw [Real.log_div (by norm_num) (by norm_num)]
        have ha : (128 : ℝ) = 2 ^ 7 := by norm_num
        have hb : (125 : ℝ) = 5 ^ 3 := by norm_num
        rw [ha, hb, Real.log_pow, Real.log_pow]; push_cast; ring
      rw [h5eq] at h5
      have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
        have : (10 : ℝ) = 2 * 5 := by norm_num
        rw [this, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    by_cases hx10 : x < 10
    · have hstep := H210_ge_step0 (by linarith : 0 ≤ x)
      have h0 : psi (x / 10) = 0 := psi_eq_zero_of_lt_one (by linarith)
      have herr := (abs_le.1 (H210_err hx)).2
      have hA := log_constants_bounds.2.2
      have hsq : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
      nlinarith
    · push Not at hx10
      have hstep := H210_ge_step0 (by linarith : 0 ≤ x)
      have herr := (abs_le.1 (H210_err hx)).2
      have hA := log_constants_bounds.2.2
      have hfl_lt : ⌊x / 10⌋₊ < N := by
        have h1 : 10 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx10)
        have h2 : ⌊x / 10⌋₊ < ⌊x⌋₊ := by
          have : x / 10 < (⌊x⌋₊ : ℝ) := by
            have hlt := Nat.lt_floor_add_one x
            have hfl10 : (10 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
            linarith
          exact (Nat.floor_lt (by linarith)).2 this
        omega
      have hih := ih ⌊x / 10⌋₊ hfl_lt (x / 10) (by linarith) (le_refl _)
      have hlogx10 : Real.log (x / 10) = Real.log x - Real.log 10 :=
        Real.log_div (by linarith) (by norm_num)
      rw [hlogx10] at hih
      have hlogx_ge : Real.log 10 ≤ Real.log x := Real.log_le_log (by norm_num) hx10
      nlinarith

private lemma psi_upper_step0 {x : ℝ} (hx : 1 ≤ x) :
    psi x ≤ (10 / 9 : ℝ) * (9789 / 10000 : ℝ) * x + 2 * (Real.log x) ^ 2 + 8 * Real.log x + 10 :=
  psi_upper_step0_aux ⌊x⌋₊ x hx (le_refl _)

private lemma psi_upper_step1 {x : ℝ} (hx : 21 ≤ x) :
    psi x ≤ (10741 / 10000 : ℝ) * x + 6 * (Real.log x) ^ 2 + 42 * Real.log x + 48 := by
  have h1 := H210_ge_step1 hx
  have herr := (abs_le.1 (H210_err (x := x) (by linarith))).2
  have hA := log_constants_bounds.2.2
  have hlog_le : ∀ d : ℝ, 1 ≤ d → d ≤ x → Real.log (x / d) ≤ Real.log x ∧ 0 ≤ Real.log (x / d) := by
    intro d hd hdx
    refine ⟨Real.log_le_log (by positivity) (div_le_self (by linarith) hd),
      Real.log_nonneg ((one_le_div (by linarith)).2 hdx)⟩
  have u10 := psi_upper_step0 (x := x / 10) (by linarith)
  have u15 := psi_upper_step0 (x := x / 15) (by linarith)
  have u21 := psi_upper_step0 (x := x / 21) (by linarith)
  have l11 := psi_lower_step0 (x := x / 11) (by linarith)
  have l17 := psi_lower_step0 (x := x / 17) (by linarith)
  have m10 := hlog_le 10 (by norm_num) (by linarith)
  have m11 := hlog_le 11 (by norm_num) (by linarith)
  have m15 := hlog_le 15 (by norm_num) (by linarith)
  have m17 := hlog_le 17 (by norm_num) (by linarith)
  have m21 := hlog_le 21 (by norm_num) (by linarith)
  have s10 : (Real.log (x / 10)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
  have s15 : (Real.log (x / 15)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
  have s21 : (Real.log (x / 21)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
  linarith [h1, herr, u10, u15, u21, l11, l17, m10.1, m11.1, m15.1, m17.1, m21.1, s10, s15, s21,
    mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ x)]

private lemma psi_lower_step1 {x : ℝ} (hx : 73 ≤ x) :
    (9347 / 10000 : ℝ) * x - 6 * (Real.log x) ^ 2 - 42 * Real.log x - 48 ≤ psi x := by
  have h1 := H210_le_step1 hx
  have herr := (abs_le.1 (H210_err (x := x) (by linarith))).1
  have hA := log_constants_bounds.2.1
  have hlog_le : ∀ d : ℝ, 1 ≤ d → d ≤ x → Real.log (x / d) ≤ Real.log x ∧ 0 ≤ Real.log (x / d) := by
    intro d hd hdx
    refine ⟨Real.log_le_log (by positivity) (div_le_self (by linarith) hd),
      Real.log_nonneg ((one_le_div (by linarith)).2 hdx)⟩
  have u13 := psi_upper_step0 (x := x / 13) (by linarith)
  have u19 := psi_upper_step0 (x := x / 19) (by linarith)
  have u73 := psi_upper_step0 (x := x / 73) (by linarith)
  have l14 := psi_lower_step0 (x := x / 14) (by linarith)
  have l20 := psi_lower_step0 (x := x / 20) (by linarith)
  have m13 := hlog_le 13 (by norm_num) (by linarith)
  have m14 := hlog_le 14 (by norm_num) (by linarith)
  have m19 := hlog_le 19 (by norm_num) (by linarith)
  have m20 := hlog_le 20 (by norm_num) (by linarith)
  have m73 := hlog_le 73 (by norm_num) (by linarith)
  have s13 : (Real.log (x / 13)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
  have s19 : (Real.log (x / 19)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
  have s73 : (Real.log (x / 73)) ^ 2 ≤ (Real.log x) ^ 2 := by nlinarith
  linarith [h1, herr, u13, u19, u73, l14, l20, m13.1, m14.1, m19.1, m20.1, m73.1, s13, s19, s73,
    mul_le_mul_of_nonneg_right hA (by linarith : 0 ≤ x)]

private lemma theta_le_psi (x : ℝ) : theta x ≤ psi x := by
  unfold theta psi
  have h1 : ∀ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) = Λ p := by
    intro p hp
    exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2).symm
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private lemma psi_sub_theta_le {y r2 r3 : ℝ} {K : ℕ}
    (hy : 1 ≤ y) (hr2 : y ≤ r2 ^ 2) (hr2_nn : 0 ≤ r2)
    (hr3 : y ≤ r3 ^ 3) (hr3_nn : 0 ≤ r3) (hK : y < (2 : ℝ) ^ (K + 1)) :
    psi y - theta y ≤ psi r2 + (K : ℝ) * psi r3 := by
  have hy0 : 0 ≤ y := by linarith
  have hsplit : psi y - theta y =
      ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Prime), Λ n := by
    unfold psi theta
    have h1 : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n =
        ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter IsPrimePow, Λ n := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊y⌋₊) IsPrimePow]
      have h0 : ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => ¬ IsPrimePow n), Λ n = 0 :=
        Finset.sum_eq_zero (fun n hn => ArithmeticFunction.vonMangoldt_eq_zero_iff.2 (Finset.mem_filter.1 hn).2)
      linarith
    rw [h1]
    have h2 : ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter IsPrimePow, Λ n =
        ∑ n ∈ ((Finset.Icc 1 ⌊y⌋₊).filter IsPrimePow).filter Nat.Prime, Λ n +
        ∑ n ∈ ((Finset.Icc 1 ⌊y⌋₊).filter IsPrimePow).filter (fun n => ¬ n.Prime), Λ n :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hf1 : ((Finset.Icc 1 ⌊y⌋₊).filter IsPrimePow).filter Nat.Prime =
        (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := by
      ext n; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.isPrimePow⟩, h.2⟩⟩
    have hf2 : ((Finset.Icc 1 ⌊y⌋₊).filter IsPrimePow).filter (fun n => ¬ n.Prime) =
        (Finset.Icc 1 ⌊y⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) := by
      ext n; simp [and_assoc]
    rw [h2, hf1, hf2]
    have hth : ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Λ n =
        ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
      Finset.sum_congr rfl (fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2)
    rw [hth]; ring
  rw [hsplit]
  let S2 := (Finset.Icc 1 ⌊r2⌋₊).filter Nat.Prime
  let S3 := (Finset.Icc 1 ⌊r3⌋₊).filter Nat.Prime
  let Img2 := S2.image (fun p => p ^ 2)
  let Img3 := ((Finset.Icc 3 K) ×ˢ S3).image (fun kp => kp.2 ^ kp.1)
  have hcov : (Finset.Icc 1 ⌊y⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆ Img2 ∪ Img3 := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨_, hny⟩, ⟨hpp, hnp⟩⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hk, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk1 : k = 1 := by omega
      subst hk1; simp at hnp; exact hnp hp
    have hpky : ((p ^ k : ℕ) : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 hny
    have hkK : k ≤ K := by
      by_contra hgt; push Not at hgt
      have h2k : (2 : ℝ) ^ (K + 1) ≤ (p : ℝ) ^ k := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        calc (2 : ℝ) ^ (K + 1) ≤ (2 : ℝ) ^ k :=
              pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hp2 k
      push_cast at hpky
      linarith
    rw [Finset.mem_union]
    by_cases heq2 : k = 2
    · left
      subst heq2
      rw [Finset.mem_image]
      refine ⟨p, ?_, rfl⟩
      simp only [S2, Finset.mem_filter, Finset.mem_Icc]
      have hpr2 : (p : ℝ) ≤ r2 := by
        push_cast at hpky
        nlinarith [hp.two_le]
      exact ⟨⟨hp.one_le, (Nat.le_floor_iff hr2_nn).2 hpr2⟩, hp⟩
    · right
      have hk3 : 3 ≤ k := by omega
      rw [Finset.mem_image]
      refine ⟨(k, p), ?_, rfl⟩
      rw [Finset.mem_product]
      simp only [Finset.mem_Icc, S3, Finset.mem_filter]
      have hp3y : (p : ℝ) ^ 3 ≤ y := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
        calc (p : ℝ) ^ 3 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ hp1 hk3
          _ = ((p ^ k : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ y := hpky
      have hpr3 : (p : ℝ) ≤ r3 := by
        by_contra hgt; push Not at hgt
        have hlt3 : r3 ^ 3 < (p : ℝ) ^ 3 := pow_lt_pow_left₀ hgt hr3_nn (by norm_num)
        linarith
      exact ⟨⟨hk3, hkK⟩, ⟨⟨hp.one_le, (Nat.le_floor_iff hr3_nn).2 hpr3⟩, hp⟩⟩
  calc ∑ n ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun n => IsPrimePow n ∧ ¬ n.Prime), Λ n
      ≤ ∑ n ∈ Img2 ∪ Img3, Λ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ (∑ n ∈ Img2, Λ n) + (∑ n ∈ Img3, Λ n) := by
        have h := Finset.sum_union_inter (s₁ := Img2) (s₂ := Img3) (f := fun n => Λ n)
        have hinter : 0 ≤ ∑ n ∈ Img2 ∩ Img3, Λ n :=
          Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        linarith
    _ ≤ psi r2 + (K : ℝ) * psi r3 := by
        have hI2 : ∑ n ∈ Img2, Λ n ≤ psi r2 := by
          calc ∑ n ∈ Img2, Λ n
              ≤ ∑ p ∈ S2, Λ (p ^ 2) :=
                Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            _ = theta r2 := by
                apply Finset.sum_congr rfl
                intro p hp
                rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
                    ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2]
            _ ≤ psi r2 := theta_le_psi r2
        have hI3 : ∑ n ∈ Img3, Λ n ≤ (K : ℝ) * psi r3 := by
          calc ∑ n ∈ Img3, Λ n
              ≤ ∑ kp ∈ (Finset.Icc 3 K) ×ˢ S3, Λ (kp.2 ^ kp.1) :=
                Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            _ = ∑ k ∈ Finset.Icc 3 K, ∑ p ∈ S3, Λ (p ^ k) := Finset.sum_product ..
            _ = ∑ _k ∈ Finset.Icc 3 K, theta r3 := by
                apply Finset.sum_congr rfl
                intro k hk
                have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.1 hk).1; omega
                apply Finset.sum_congr rfl
                intro p hp
                rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
                    ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2]
            _ = ((Finset.Icc 3 K).card : ℝ) * theta r3 := by simp
            _ ≤ (K : ℝ) * psi r3 := by
                have hcard : ((Finset.Icc 3 K).card : ℝ) ≤ (K : ℝ) := by
                  have : (Finset.Icc 3 K).card ≤ K := by rw [Nat.card_Icc]; omega
                  exact_mod_cast this
                have hth_nn : 0 ≤ theta r3 := Finset.sum_nonneg (fun p hp =>
                  Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.1 hp).2.one_le))
                calc ((Finset.Icc 3 K).card : ℝ) * theta r3
                    ≤ (K : ℝ) * theta r3 := mul_le_mul_of_nonneg_right hcard hth_nn
                  _ ≤ (K : ℝ) * psi r3 := mul_le_mul_of_nonneg_left (theta_le_psi r3) (Nat.cast_nonneg K)
        linarith

private lemma exists_prime_15_13_large {x : ℝ} (hx : 3380000 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (15 / 13 : ℝ) * x := by
  let y : ℝ := (15 / 13 : ℝ) * x
  have hy39 : (3900000 : ℝ) ≤ y := by dsimp [y]; linarith
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 ≤ y := by linarith
  let u : ℝ := y / 3900000
  have hu1 : 1 ≤ u := (one_le_div (by norm_num)).2 hy39
  let s : ℝ := Real.sqrt (Real.sqrt u)
  have hs1 : 1 ≤ s := by
    have hsq1 : 1 ≤ Real.sqrt u := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hsq1
  have hs4 : s ^ 4 = u := by
    have hsq0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    have hsq : s ^ 2 = Real.sqrt u := Real.sq_sqrt hsq0
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt u) ^ 2 := by rw [hsq]
      _ = u := Real.sq_sqrt (by linarith)
  have hy_eq : y = 3900000 * s ^ 4 := by dsimp [u] at hs4; linarith
  have hx_eq : x = 3380000 * s ^ 4 := by dsimp [y] at hy_eq; linarith
  have hl2_hi : Real.log 2 < (0.6932 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hl2_lo : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogY0 : Real.log (3900000 : ℝ) ≤ 16 := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 3900000) (by norm_num : (3900000 : ℝ) ≤ 2 ^ 22)
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlogs : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogy : Real.log y ≤ 12 + 4 * s := by
    rw [hy_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; linarith
  have hlogx : Real.log x ≤ 12 + 4 * s :=
    le_trans (Real.log_le_log (by linarith) (by dsimp [y]; linarith)) hlogy
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
  let r2 : ℝ := 1975 * s ^ 2
  let r3 : ℝ := 158 * s ^ 2
  let K : ℕ := ⌊Real.log y / Real.log 2⌋₊
  have hr2_sq : y ≤ r2 ^ 2 := by
    dsimp [r2]; rw [hy_eq]; nlinarith [sq_nonneg (s ^ 2)]
  have hr3_cu : y ≤ r3 ^ 3 := by
    dsimp [r3]; rw [hy_eq]
    have hs46 : s ^ 4 ≤ s ^ 6 := by nlinarith [sq_nonneg s]
    nlinarith
  have hK_pow : y < (2 : ℝ) ^ (K + 1) := by
    have hlt : Real.log y / Real.log 2 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have hmul : Real.log y < ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log 2)).1 hlt
      push_cast; linarith
    have hexp := Real.exp_lt_exp.2 hmul
    rw [Real.exp_log (by linarith), ← Real.log_pow, Real.exp_log (by positivity)] at hexp
    exact hexp
  have hK_le : (K : ℝ) ≤ 18 + 6 * s := by
    have h1 : (K : ℝ) ≤ Real.log y / Real.log 2 := Nat.floor_le (div_nonneg hlogy_nn (by linarith))
    have h2 : Real.log y / Real.log 2 ≤ (12 + 4 * s) / 0.693 := by
      calc Real.log y / Real.log 2 ≤ (12 + 4 * s) / Real.log 2 :=
            div_le_div_of_nonneg_right hlogy (by linarith)
        _ ≤ (12 + 4 * s) / 0.693 :=
            div_le_div_of_nonneg_left (by linarith) (by norm_num) (le_of_lt hl2_lo)
    have h3 : (12 + 4 * s) / (0.693 : ℝ) ≤ 18 + 6 * s := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have hlogr2 : Real.log r2 ≤ 6 + 2 * s := by
    dsimp [r2]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h1975 : Real.log (1975 : ℝ) ≤ 8 := by
      have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1975) (by norm_num : (1975 : ℝ) ≤ 2 ^ 11)
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    push_cast; linarith
  have hlogr3 : Real.log r3 ≤ 4 + 2 * s := by
    dsimp [r3]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h158 : Real.log (158 : ℝ) ≤ 6 := by
      have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 158) (by norm_num : (158 : ℝ) ≤ 2 ^ 8)
      rw [Real.log_pow] at h1; push_cast at h1; linarith
    push_cast; linarith
  have hs_le_s2 : s ≤ s ^ 2 := by nlinarith
  have hs2_le_s3 : s ^ 2 ≤ s ^ 3 := by nlinarith [sq_nonneg s]
  have hs3_le_s4 : s ^ 3 ≤ s ^ 4 := by nlinarith [sq_nonneg s]
  have hr2_def : r2 = 1975 * s ^ 2 := rfl
  have hr3_def : r3 = 158 * s ^ 2 := rfl
  have hpsir2 : psi r2 ≤ 2351 * s ^ 2 := by
    have h0 := psi_upper_step0 (x := r2) (by rw [hr2_def]; nlinarith only [hs1, hs_le_s2])
    have hlr_nn : 0 ≤ Real.log r2 := Real.log_nonneg (by rw [hr2_def]; nlinarith only [hs1, hs_le_s2])
    have hsq : (Real.log r2) ^ 2 ≤ (6 + 2 * s) ^ 2 := by nlinarith only [hlr_nn, hlogr2]
    have hlin : (10 / 9 : ℝ) * (9789 / 10000 : ℝ) * r2 + 2 * (6 + 2 * s) ^ 2 +
        8 * (6 + 2 * s) + 10 ≤ 2351 * s ^ 2 := by
      rw [hr2_def]; nlinarith only [hs1, hs_le_s2]
    linarith only [h0, hlogr2, hsq, hlin]
  have hpsir3 : psi r3 ≤ 302 * s ^ 2 := by
    have h0 := psi_upper_step0 (x := r3) (by rw [hr3_def]; nlinarith only [hs1, hs_le_s2])
    have hlr_nn : 0 ≤ Real.log r3 := Real.log_nonneg (by rw [hr3_def]; nlinarith only [hs1, hs_le_s2])
    have hsq : (Real.log r3) ^ 2 ≤ (4 + 2 * s) ^ 2 := by nlinarith only [hlr_nn, hlogr3]
    have hlin : (10 / 9 : ℝ) * (9789 / 10000 : ℝ) * r3 + 2 * (4 + 2 * s) ^ 2 +
        8 * (4 + 2 * s) + 10 ≤ 302 * s ^ 2 := by
      rw [hr3_def]; nlinarith only [hs1, hs_le_s2]
    linarith only [h0, hlogr3, hsq, hlin]
  have hlow_y := psi_lower_step1 (x := y) (by linarith only [hy39])
  have hup_x := psi_upper_step1 (x := x) (by linarith only [hx])
  have hth_x := theta_le_psi x
  have hdiff_y := psi_sub_theta_le hy1 hr2_sq (by rw [hr2_def]; positivity) hr3_cu (by rw [hr3_def]; positivity) hK_pow
  have hsqx : (Real.log x) ^ 2 ≤ (12 + 4 * s) ^ 2 := by nlinarith only [hlogx_nn, hlogx]
  have hsqy : (Real.log y) ^ 2 ≤ (12 + 4 * s) ^ 2 := by nlinarith only [hlogy_nn, hlogy]
  have hKmul : (K : ℝ) * psi r3 ≤ 7248 * s ^ 3 := by
    have h1 : (K : ℝ) * psi r3 ≤ (18 + 6 * s) * (302 * s ^ 2) :=
      mul_le_mul hK_le hpsir3 (psi_nonneg r3) (by linarith only [hs1])
    nlinarith only [h1, hs1, hs_le_s2, hs2_le_s3]
  have hstep_err : 12 * (12 + 4 * s) ^ 2 + 84 * (12 + 4 * s) + 96 ≤ 4512 * s ^ 2 := by
    nlinarith only [hs1, hs_le_s2]
  have hmain : (9347 / 10000 : ℝ) * y - (10741 / 10000 : ℝ) * x = 14872 * s ^ 4 := by
    rw [hy_eq, hx_eq]; ring
  have hth_gt : theta x < theta y := by
    have hcomb : 14872 * s ^ 4 - 4512 * s ^ 2 - 2351 * s ^ 2 - 7248 * s ^ 3 ≤ theta y - theta x := by
      linarith only [hlow_y, hup_x, hth_x, hdiff_y, hpsir2, hKmul, hsqx, hsqy, hlogx, hlogy, hstep_err, hmain]
    have hpos : 0 < 14872 * s ^ 4 - 4512 * s ^ 2 - 2351 * s ^ 2 - 7248 * s ^ 3 := by
      linarith only [hs1, hs_le_s2, hs2_le_s3, hs3_le_s4]
    linarith only [hcomb, hpos]
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono (by dsimp [y]; linarith)))
  have hstrict : ((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have heq : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime = (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime :=
      Finset.Subset.antisymm hsub hemp
    have : theta x = theta y := by unfold theta; rw [heq]
    linarith
  rcases hstrict with ⟨p, hp⟩
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc] at hp
  rcases hp with ⟨⟨⟨_, hpy⟩, hpp⟩, hnot⟩
  have hpx : x < (p : ℝ) := by
    by_contra hle; push Not at hle
    exact hnot ⟨⟨hpp.one_le, (Nat.le_floor_iff (by linarith)).2 hle⟩, hpp⟩
  have hpy' : (p : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 hpy
  exact ⟨p, hpp, hpx, hpy'⟩

private lemma exists_prime_15_13 {x : ℝ} (hx : 1063 ≤ x) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (15 / 13 : ℝ) * x := by
  by_cases h : x < 3456001
  · exact exists_prime_15_13_small hx h
  · push Not at h
    exact exists_prime_15_13_large (by linarith)

/-! ### Part 4: Combine everything for all `n > 3` -/

theorem main_proof :
    ∀ n : ℕ, 3 < n → ∃ m : ℕ, 0 < m ∧ Nat.Coprime m n ∧ m + n ∣ catalan m + catalan n := by
  intro n hn
  by_cases h23 : n ≤ 23
  · exact small_cases_4_to_23 (by omega) h23
  by_cases h1860 : n ≤ 1860
  · exact medium_cases_24_to_1860 (by omega) h1860
  have hn1861 : 1861 ≤ n := by omega
  have hx1 : (1063 : ℝ) ≤ (26 / 45 : ℝ) * (n : ℝ) := by
    have : (1861 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1861
    linarith
  rcases exists_prime_15_13 hx1 with ⟨p, hp, hplo, hphi⟩
  have hx2 : (1063 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1861 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1861
    linarith
  rcases exists_prime_15_13 hx2 with ⟨q, hq, hqlo, hqhi⟩
  have hp1 : n + 1 < 2 * p := by
    have h : (n : ℝ) + 1 < 2 * (p : ℝ) := by
      have : (1861 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1861
      linarith
    exact_mod_cast h
  have hp2 : 3 * p ≤ 2 * n := by
    have h : 3 * (p : ℝ) ≤ 2 * (n : ℝ) := by linarith
    exact_mod_cast h
  have hq1 : n + 2 ≤ q := by
    have h : (n : ℝ) + 1 < (q : ℝ) := hqlo
    have h' : n + 1 < q := by exact_mod_cast h
    omega
  have hq2 : q ≤ 2 * p - 2 := by
    have h : (q : ℝ) + 2 ≤ 2 * (p : ℝ) := by
      have : (1861 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1861
      linarith
    have h' : q + 2 ≤ 2 * p := by exact_mod_cast h
    omega
  exact two_prime_witness_B (by omega) hp hq hp1 hp2 hq1 hq2

end OMA.A248124Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a248124.main :=
  OMA.A248124Proof.main_proof
