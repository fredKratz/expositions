import OMAStatements.S_oeis_a356078

namespace OMA.A356078
open Nat Finset
open OMA.S_oeis_a356078

theorem divisors_on {n : ℕ} (hn : n ≠ 0) {s : Finset ℕ}
    (hs : n.primeFactors ⊆ s) :
    n.divisors.card = ∏ p ∈ s, (n.factorization p + 1) := by
  rw [Nat.card_divisors hn]
  apply Finset.prod_subset hs
  intro p _ hp
  have : n.factorization p = 0 := by
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
  simp [this]

/-- Only the primes whose exponents change matter in a divisor count comparison. -/
theorem exchange {n a b : ℕ} (hn : IsHighlyComposite n)
    (ha : a ∣ n) (hb : 0 < b) (hba : b < a) {s : Finset ℕ}
    (hs : ∀ p, a.factorization p ≠ b.factorization p → p ∈ s) :
    (∏ p ∈ s, ((n / a * b).factorization p + 1)) <
      ∏ p ∈ s, (n.factorization p + 1) := by
  have ha' : a ≠ 0 := by omega
  have hd : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn.1 ha) (by omega)
  let m := n / a * b
  have hm : 0 < m := Nat.mul_pos hd hb
  have hmn : m < n := calc
    _ < n / a * a := Nat.mul_lt_mul_of_pos_left hba hd
    _ = n := Nat.div_mul_cancel ha
  let t := m.primeFactors ∪ n.primeFactors ∪ s
  have hnsub : n.primeFactors ⊆ t := fun p hp => mem_union_left _ (mem_union_right _ hp)
  have hmsub : m.primeFactors ⊆ t := fun p hp => mem_union_left _ (mem_union_left _ hp)
  have hst : s ⊆ t := subset_union_right
  have h := hn.2 m hm hmn
  rw [divisors_on hm.ne' hmsub, divisors_on hn.1.ne' hnsub,
    ← prod_sdiff hst, ← prod_sdiff hst] at h
  have heq : (∏ p ∈ t \ s, (m.factorization p + 1)) =
      ∏ p ∈ t \ s, (n.factorization p + 1) := by
    apply prod_congr rfl
    intro p hp
    have hab : a.factorization p = b.factorization p :=
      not_ne_iff.mp (fun h => (mem_sdiff.mp hp).2 (hs p h))
    have hle := (Nat.factorization_le_iff_dvd ha' hn.1.ne').2 ha p
    simp [m, Nat.factorization_mul hd.ne' hb.ne', Finsupp.add_apply,
      Nat.factorization_div ha, Finsupp.tsub_apply, ← hab, Nat.sub_add_cancel hle]
  rw [heq] at h
  exact lt_of_mul_lt_mul_left' h

theorem exponent_bound {n p q k : ℕ} (hn : IsHighlyComposite n)
    (hp : p.Prime) (hq : q.Prime) (hq0 : n.factorization q = 0)
    (hk : q < p ^ k) : n.factorization p < 2 * k := by
  by_contra! he
  have hk0 : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this, not_lt_of_ge hq.one_lt.le] at hk
  have hpq : p ≠ q := by grind
  have hd := (hp.pow_dvd_iff_le_factorization hn.1.ne').2 (show k ≤ n.factorization p by omega)
  have ha := Nat.div_pos (Nat.le_of_dvd hn.1 hd) (pow_pos hp.pos _)
  have h := exchange hn hd hq.pos hk (s := {p, q}) (by
    intro r hr
    by_contra hnmem
    simp only [mem_insert, mem_singleton, not_or] at hnmem
    exact hr (by simp [hp.factorization_pow, hq.factorization,
      Ne.symm hnmem.1, Ne.symm hnmem.2]))
  simp [hpq, hpq.symm, Nat.factorization_mul ha.ne' hq.ne_zero,
    Nat.factorization_div hd, hp.factorization_pow, hq.factorization,
    Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, hq0] at h
  omega

theorem prime_below {n p r : ℕ} (hn : IsHighlyComposite n)
    (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (hrn : 0 < n.factorization r) : 0 < n.factorization p := by
  by_contra! h
  have hp0 : n.factorization p = 0 := by omega
  have hd := (hr.dvd_iff_one_le_factorization hn.1.ne').2 hrn
  have ha := Nat.div_pos (Nat.le_of_dvd hn.1 hd) hr.pos
  have hne := hpr.ne
  have he := exchange hn hd hp.pos hpr (s := {r, p}) (by
    intro t ht
    by_contra hm
    simp only [mem_insert, mem_singleton, not_or] at hm
    exact ht (by simp [hp.factorization, hr.factorization,
      Ne.symm hm.1, Ne.symm hm.2]))
  simp [hne, hne.symm, Nat.factorization_mul ha.ne' hp.ne_zero,
    Nat.factorization_div hd, hp.factorization, hr.factorization,
    Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, hp0] at he
  omega

/-- Dropping three exponents of at least two costs at most a factor of `(3 / 2)^3`
    in the divisor count. Two fresh primes contribute a factor of four. -/
theorem three_exponents {n p r t q u : ℕ} (hn : IsHighlyComposite n)
    (hp : p.Prime) (hr : r.Prime) (ht : t.Prime) (hq : q.Prime) (hu : u.Prime)
    (hpr : p ≠ r) (hpt : p ≠ t) (hrt : r ≠ t)
    (hpq : p < q) (hrq : r < q) (htq : t < q) (hqu : q < u)
    (hqn : n.factorization q = 0) (hun : n.factorization u = 0)
    (hp2 : 2 ≤ n.factorization p) (hr2 : 2 ≤ n.factorization r)
    (ht2 : 2 ≤ n.factorization t) (hlt : q * u < p * r * t) : False := by
  have hA : p * r * t ≠ 0 := mul_ne_zero (mul_ne_zero hp.ne_zero hr.ne_zero) ht.ne_zero
  have hB : q * u ≠ 0 := mul_ne_zero hq.ne_zero hu.ne_zero
  have hfac : (p * r * t).factorization =
      Finsupp.single p 1 + Finsupp.single r 1 + Finsupp.single t 1 := by
    rw [Nat.factorization_mul (mul_ne_zero hp.ne_zero hr.ne_zero) ht.ne_zero,
      Nat.factorization_mul hp.ne_zero hr.ne_zero, hp.factorization, hr.factorization,
      ht.factorization]
  have hfac' : (q * u).factorization = Finsupp.single q 1 + Finsupp.single u 1 := by aesop
  have hd : p * r * t ∣ n := by
    rw [← Nat.factorization_le_iff_dvd hA hn.1.ne', hfac]
    intro i
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    grind
  have hpos : 0 < n / (p * r * t) :=
    Nat.div_pos (Nat.le_of_dvd hn.1 hd) (Nat.pos_of_ne_zero hA)
  have he := exchange hn hd (Nat.pos_of_ne_zero hB) hlt (s := {p, r, t, q, u}) (by
    intro i hi
    by_contra! hm
    simp only [mem_insert, mem_singleton, not_or] at hm
    simp [hfac, hfac', Finsupp.add_apply,
      Ne.symm hm.1, Ne.symm hm.2.1, Ne.symm hm.2.2.1,
      Ne.symm hm.2.2.2.1, Ne.symm hm.2.2.2.2] at hi)
  have hpEq : n.factorization p - 1 + 1 = n.factorization p := by omega
  have hrEq : n.factorization r - 1 + 1 = n.factorization r := by omega
  have htEq : n.factorization t - 1 + 1 = n.factorization t := by omega
  have hpu := (hpq.trans hqu).ne
  have hru := (hrq.trans hqu).ne
  have htu := (htq.trans hqu).ne
  simp [hpr, hpr.symm, hpt, hpt.symm, hrt, hrt.symm, hpq.ne, hpq.ne',
    hrq.ne, hrq.ne', htq.ne, htq.ne', hqu.ne, hqu.ne', hpu, hpu.symm,
    hru, hru.symm, htu, htu.symm, Nat.factorization_mul hpos.ne' hB,
    Nat.factorization_div hd, hfac, hfac', Finsupp.add_apply, Finsupp.tsub_apply,
    Finsupp.single_apply, hqn, hun, hpEq, hrEq, htEq] at he
  set a := n.factorization p
  set b := n.factorization r
  set c := n.factorization t
  have hle := Nat.mul_le_mul (Nat.mul_le_mul
    (show 2 * (a + 1) ≤ 3 * a by omega) (show 2 * (b + 1) ≤ 3 * b by omega))
    (show 2 * (c + 1) ≤ 3 * c by omega)
  have hpos' : 0 ≤ (a : ℤ) * (b : ℤ) * (c : ℤ) := by positivity
  zify at he hle
  nlinarith only [he, hle, hpos']

def largePrimes (q : ℕ) := q.primesBelow \ (q / 16).primesLE

/-- Chebyshev bounds on the prime log sums show that the primes between
    `q / 16` and `q` eventually outnumber any fixed multiple of `log q`. -/
theorem many_large_primes :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → q.Prime →
      2 * (Nat.log 2 q + 1) + 2 < (largePrimes q).card := by
  have hsmall := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show (0 : ℝ) < 1 / 100 by norm_num)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨Q, hQ⟩ := exists_nat_ge (max R 100)
  refine ⟨Q, fun q hQq hq => ?_⟩
  have hQq' : (Q : ℝ) ≤ q := by exact_mod_cast hQq
  have hq100 : (100 : ℝ) ≤ q := (le_max_right _ _).trans (hQ.trans hQq')
  have hqR : R ≤ q := (le_max_left _ _).trans (hQ.trans hQq')
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hl0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hs0 : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hs2 := Real.sq_sqrt hq0
  have hsle : Real.sqrt (q : ℝ) ≤ q := by simp_all
  have hl := hR (q : ℝ) hqR
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg hl0, Real.norm_of_nonneg hs0] at hl
  have hlog2l : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    grind
  have hlog2u : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hqp : Real.log ((q : ℝ) + 1) ≤ 1 + Real.log q := calc
    _ ≤ Real.log (2 * (q : ℝ)) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + Real.log q := Real.log_mul (by norm_num) (by positivity)
    _ ≤ _ := by linarith
  have htheta := Chebyshev.theta_ge q
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    grind
  have hhigh : Chebyshev.theta (q / 16 : ℕ) ≤ (q : ℝ) / 8 := by
    have h := Chebyshev.theta_le_log4_mul_x (x := ((q / 16 : ℕ) : ℝ)) (by positivity)
    have hd : ((q / 16 : ℕ) : ℝ) ≤ (q : ℝ) / 16 := by exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := q) (n := 16))
    nlinarith
  have hpart : (q / 16).primesLE ⊆ q.primesBelow := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    rw [Nat.mem_primesBelow]
    exact ⟨by have := hq.pos; omega, hp.2⟩
  have heq : q.primesLE = insert q q.primesBelow := by
    ext p
    simp only [mem_insert, Nat.mem_primesLE, Nat.mem_primesBelow]
    grind
  have hdecomp : Chebyshev.theta q =
      Real.log q + ((∑ p ∈ largePrimes q, Real.log p) + Chebyshev.theta (q / 16 : ℕ)) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, heq, sum_insert (by simp [Nat.mem_primesBelow]),
      Chebyshev.theta_eq_sum_primesLE_log, largePrimes, sum_sdiff hpart]
  have hsum : (∑ p ∈ largePrimes q, Real.log p) ≤ ((largePrimes q).card : ℝ) * Real.log q := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hlt, hprime⟩ := Nat.mem_primesBelow.mp (mem_sdiff.mp hp).1
    exact Real.log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hlt.le)
  have hlognat : (Nat.log 2 q : ℝ) * Real.log 2 ≤ Real.log q := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hq.ne_zero)
  have hlognat' : (Nat.log 2 q : ℝ) ≤ 2 * Real.log q := by nlinarith
  by_contra! hc
  have hc' : ((largePrimes q).card : ℝ) ≤ 4 * Real.log q + 4 := by
    have hh : ((largePrimes q).card : ℝ) ≤ 2 * ((Nat.log 2 q : ℝ) + 1) + 2 := by exact_mod_cast hc
    grind
  nlinarith [hdecomp]

theorem large_missing_prime_impossible {n q : ℕ} (hn : IsHighlyComposite n)
    (hd : n.divisors.card ∣ n) (hq : q.Prime)
    (hfirst : ∀ p, p.Prime → p < q → 0 < n.factorization p)
    (hmissing : ∀ p, p.Prime → q ≤ p → n.factorization p = 0)
    (hqbig : 8192 < q)
    (hmany : 2 * (Nat.log 2 q + 1) + 2 < (largePrimes q).card) : False := by
  obtain ⟨u, hu, hqu, hu2⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  let s := (largePrimes q).filter fun p => 2 ≤ n.factorization p
  have hprime {p : ℕ} (hp : p ∈ largePrimes q) :
      p.Prime ∧ p < q ∧ q < 16 * p := by
    have ⟨h₁, h₂⟩ := Nat.mem_primesBelow.mp (mem_sdiff.mp hp).1
    have h₃ := (mem_sdiff.mp hp).2
    simp [Nat.mem_primesLE, h₂] at h₃
    exact ⟨h₂, h₁, by omega⟩
  have hsmall : s.card ≤ 2 := by
    by_contra! h
    obtain ⟨p, hp, r, hr, t, ht, hpr, hpt, hrt⟩ := Finset.two_lt_card.mp h
    obtain ⟨hp', hp2⟩ := mem_filter.mp hp
    obtain ⟨hr', hr2⟩ := mem_filter.mp hr
    obtain ⟨ht', ht2⟩ := mem_filter.mp ht
    obtain ⟨hpp, hpq, hp16⟩ := hprime hp'
    obtain ⟨hrp, hrq, hr16⟩ := hprime hr'
    obtain ⟨htp, htq, ht16⟩ := hprime ht'
    have hmul : q * q * q < (16 * p) * (16 * r) * (16 * t) := by
      gcongr
    have hmul' := Nat.mul_lt_mul_of_pos_left hqbig (show 0 < q * q from Nat.mul_pos hq.pos hq.pos)
    have hmul'' := Nat.mul_le_mul_left q hu2
    have hlt : q * u < p * r * t := by grind
    exact three_exponents hn hpp hrp htp hq hu hpr hpt hrt hpq hrq htq hqu
      (hmissing q hq le_rfl) (hmissing u hu hqu.le) hp2 hr2 ht2 hlt
  let t := (largePrimes q).filter fun p => ¬ 2 ≤ n.factorization p
  have htcard : s.card + t.card = (largePrimes q).card := card_filter_add_card_filter_not _
  have ht1 : ∀ p ∈ t, n.factorization p + 1 = 2 := by grind
  have htsub : t ⊆ n.primeFactors := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    grind
  have hpow : 2 ^ t.card ∣ n.divisors.card := by
    rw [Nat.card_divisors hn.1.ne', ← prod_sdiff htsub,
      prod_congr rfl ht1, prod_const]
    simp
  have hval := (Nat.prime_two.pow_dvd_iff_le_factorization hn.1.ne').1 (hpow.trans hd)
  have hbound := exponent_bound hn Nat.prime_two hq (hmissing q hq le_rfl)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q)
  omega

end OMA.A356078

open OMA.A356078 OMA.S_oeis_a356078 in
theorem OMA.solution : type_of% @OMA.S_oeis_a356078.main := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := many_large_primes
  let Q := max Q₀ 8193
  let K := 2 * (Nat.log 2 Q + 1)
  refine (Set.finite_Iic (Nat.factorial Q ^ K)).subset ?_
  intro n hnS
  obtain ⟨hn, hd⟩ := hnS
  have hex : ∃ q, q.Prime ∧ n.factorization q = 0 := by
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (n + 1)
    refine ⟨q, hqp, ?_⟩
    by_contra! h
    have hdiv := (hqp.dvd_iff_one_le_factorization hn.1.ne').2 (by omega)
    have := Nat.le_of_dvd hn.1 hdiv
    omega
  let q := Nat.find hex
  have ⟨hq, hqn⟩ : q.Prime ∧ n.factorization q = 0 := Nat.find_spec hex
  have hfirst (p : ℕ) (hp : p.Prime) (hpq : p < q) : 0 < n.factorization p := by
    by_contra! h
    exact Nat.find_min hex hpq ⟨hp, by omega⟩
  have hmissing (p : ℕ) (hp : p.Prime) (hqp : q ≤ p) : n.factorization p = 0 := by
    rcases hqp.eq_or_lt with rfl | hqp
    · exact hqn
    · by_contra! h
      have := prime_below hn hq hp hqp (by omega)
      omega
  have hqQ : q < Q := by
    by_contra! h
    have hbig : 8192 < q := lt_of_lt_of_le (by decide : 8192 < 8193) ((le_max_right _ _).trans h)
    exact large_missing_prime_impossible hn hd hq hfirst hmissing hbig
      (hQ₀ q ((le_max_left _ _).trans h) hq)
  have hdiv : n ∣ Nat.factorial Q ^ K := by
    rw [← Nat.factorization_le_iff_dvd hn.1.ne' (pow_ne_zero _ (Nat.factorial_pos _).ne'),
      Nat.factorization_pow]
    intro p
    change n.factorization p ≤ K * (Nat.factorial Q).factorization p
    rcases eq_or_ne (n.factorization p) 0 with hp0 | hp0
    · simp [hp0]
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
    have hpq : p < q := by grind
    have hpK : n.factorization p ≤ K := by
      have hbase : 2 ^ (Nat.log 2 Q + 1) ≤ p ^ (Nat.log 2 Q + 1) :=
        Nat.pow_le_pow_left hp.two_le _
      exact (exponent_bound hn hp hq hqn
        ((hqQ.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Q)).trans_le hbase)).le
    have hpF : 1 ≤ (Nat.factorial Q).factorization p := hp.factorization_pos_of_dvd
      (Nat.factorial_pos _).ne' (Nat.dvd_factorial hp.pos (hpq.trans hqQ).le)
    nlinarith
  exact Nat.le_of_dvd (pow_pos (Nat.factorial_pos _) _) hdiv
