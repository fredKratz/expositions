import OMAStatements.S_oeis_a345128

/-! The sieve counts prime-square obstructions amongst reduced residues and
uses the symmetry between a summand and its complement. The small cases
are verified using a fixed list of nine possible first summands. -/



namespace A345128Sieve

open Finset ArithmeticFunction UniqueFactorizationMonoid
open scoped Moebius

private def coprimeCount (n B : ℕ) : ℕ := #((Icc 1 B).filter (Nat.Coprime n))

private theorem card_multiple_Icc (B d : ℕ) : #((Icc 1 B).filter (d ∣ ·)) = B / d := by
  rw [← Nat.card_multiples' B d]
  congr 1
  ext k
  simp only [mem_filter, mem_Icc, mem_range, ne_eq]
  omega

private theorem moebius_indicator {n a : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, if d ∣ a then μ d else 0) = if n.Coprime a then 1 else 0 := by
  have hd := Nat.gcd_dvd_left n a
  have filt : n.divisors.filter (· ∣ a) = n.divisors.filter (· ∣ n.gcd a) := by
    ext d
    simp only [mem_filter]
    constructor
    · rintro ⟨h, ha⟩
      exact ⟨h, Nat.dvd_gcd (Nat.dvd_of_mem_divisors h) ha⟩
    · rintro ⟨h, ha⟩
      exact ⟨h, ha.trans (Nat.gcd_dvd_right n a)⟩
  rw [← sum_filter, filt, Nat.divisors_filter_dvd_of_dvd hn hd]
  have eq := congrArg (fun f : ArithmeticFunction ℤ => f (n.gcd a)) moebius_mul_coe_zeta
  rw [coe_mul_zeta_apply] at eq
  simpa [Nat.Coprime, ArithmeticFunction.one_apply] using eq

private theorem count_formula {n : ℕ} (hn : n ≠ 0) (B : ℕ) :
    (coprimeCount n B : ℤ) = ∑ d ∈ n.divisors, μ d * ((B / d : ℕ) : ℤ) := by
  have hc : (coprimeCount n B : ℤ) = ∑ k ∈ Icc 1 B, (if n.Coprime k then 1 else 0) := by
    rw [← sum_filter]
    simp [coprimeCount]
  rw [hc]
  simp_rw [← moebius_indicator hn]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, card_multiple_Icc, nsmul_eq_mul, mul_comm]

private theorem count_radical {n : ℕ} (hn : n ≠ 0) (B : ℕ) :
    coprimeCount (radical n) B = coprimeCount n B := by
  unfold coprimeCount
  congr 1
  ext k
  simp only [mem_filter]
  constructor
  · rintro ⟨hk, hc⟩
    exact ⟨hk, (hc.pow_left n).coprime_dvd_left (Nat.dvd_radical_pow_self hn)⟩
  · rintro ⟨hk, hc⟩
    exact ⟨hk, hc.coprime_dvd_left radical_dvd_self⟩

private theorem count_at_modulus {n : ℕ} (hn : 1 < n) : coprimeCount n n = n.totient := by
  rw [Nat.totient_eq_card_coprime]
  unfold coprimeCount
  congr 1
  ext k
  simp only [mem_filter, mem_Icc, mem_range]
  have hn1 : n ≠ 1 := by omega
  constructor
  · rintro ⟨⟨_, hk⟩, hc⟩
    exact ⟨lt_of_le_of_ne hk (fun h => hn1 (by simpa [h] using hc)), hc⟩
  · rintro ⟨hk, hc⟩
    refine ⟨⟨?_, hk.le⟩, hc⟩
    by_contra! h
    have hk0 : k = 0 := by omega
    exact hn1 (by simpa [hk0] using hc)

private theorem rational_formula {n : ℕ} (hn : n ≠ 0) (B : ℕ) :
    (coprimeCount n B : ℚ) = ∑ d ∈ (radical n).divisors, (μ d : ℚ) * ((B / d : ℕ) : ℚ) := by
  rw [← count_radical hn]
  have h := congrArg (fun x : ℤ => (x : ℚ)) (count_formula (n := radical n) radical_ne_zero B)
  push_cast at h
  exact h

private theorem moebius_sum_zero {n : ℕ} (hn : 1 < n) : ∑ d ∈ n.divisors, (μ d : ℚ) = 0 := by
  have eq := moebius_indicator (a := n) (by omega : n ≠ 0)
  have hn1 : n ≠ 1 := by omega
  have hi : (∑ d ∈ n.divisors, if d ∣ n then μ d else 0) = ∑ d ∈ n.divisors, μ d := by
    apply sum_congr rfl
    intro d hd
    simp [Nat.dvd_of_mem_divisors hd]
  rw [hi] at eq
  exact_mod_cast (show (∑ d ∈ n.divisors, μ d) = 0 from by simpa [hn1] using eq)

private theorem scaled_density {n : ℕ} (hn : 1 < n) (B : ℕ) :
    ∑ d ∈ (radical n).divisors, (μ d : ℚ) * ((B : ℚ) / (d : ℚ)) =
      (B : ℚ) * n.totient / (n : ℚ) := by
  have hc := rational_formula (by omega : n ≠ 0) n
  rw [count_at_modulus hn] at hc
  calc
    _ = (n.totient : ℚ) * ((B : ℚ) / (n : ℚ)) := by
      rw [hc, sum_mul]
      apply sum_congr rfl
      intro d hd
      have hdn : d ∣ n := (Nat.dvd_of_mem_divisors hd).trans radical_dvd_self
      have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [Nat.cast_div hdn hd0]
      field_simp
    _ = _ := by ring

private theorem division_window (B : ℕ) {d : ℕ} (hd : 0 < d) :
    (B : ℚ) / (d : ℚ) - 1 ≤ ((B / d : ℕ) : ℚ) ∧
    ((B / d : ℕ) : ℚ) ≤ (B : ℚ) / (d : ℚ) := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  have he : (d : ℚ) * ((B / d : ℕ) : ℚ) + ((B % d : ℕ) : ℚ) = B := by
    exact_mod_cast Nat.div_add_mod B d
  have hmod0 : 0 ≤ ((B % d : ℕ) : ℚ) := by positivity
  have hmod : ((B % d : ℕ) : ℚ) < d := by exact_mod_cast Nat.mod_lt B hd
  constructor
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hdq).mpr
    nlinarith only [he, hmod]
  · apply (le_div_iff₀ hdq).mpr
    nlinarith only [he, hmod0]

private theorem radical_divisor_count (n : ℕ) : #(radical n).divisors = 2 ^ n.primeFactors.card := by
  rw [Nat.card_divisors radical_ne_zero, ← Nat.primeFactors_radical n, ← prod_const]
  apply prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree squarefree_radical
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]

/-- One-sided rounding error in the finite Möbius sieve. Only the negative
Möbius coefficients can increase the count, giving half the divisor count. -/
theorem count_upper {n : ℕ} (hn : 1 < n) (B : ℕ) :
    (coprimeCount n B : ℚ) ≤ (B : ℚ) * n.totient / (n : ℚ) + (2 : ℚ) ^ n.primeFactors.card / 2 := by
  let D := (radical n).divisors
  have hzero : ∑ d ∈ D, (μ d : ℚ) = 0 := moebius_sum_zero (Nat.one_lt_radical_iff.mpr hn)
  rw [rational_formula (by omega : n ≠ 0), ← scaled_density hn B]
  change (∑ d ∈ D, (μ d : ℚ) * ((B / d : ℕ) : ℚ)) ≤
    (∑ d ∈ D, (μ d : ℚ) * ((B : ℚ) / (d : ℚ))) + (2 : ℚ) ^ n.primeFactors.card / 2
  have hcard : (D.card : ℚ) = (2 : ℚ) ^ n.primeFactors.card := by
    exact_mod_cast radical_divisor_count n
  have hbudget : (∑ d ∈ D, (1 - (μ d : ℚ)) / 2) = (2 : ℚ) ^ n.primeFactors.card / 2 := by
    rw [← sum_div, sum_sub_distrib, hzero, sub_zero, sum_const, nsmul_eq_mul, mul_one, hcard]
  rw [← hbudget, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hdn : d ∈ (radical n).divisors := hd
  obtain ⟨hlo, hhi⟩ := division_window B (Nat.pos_of_mem_divisors hdn)
  rcases moebius_eq_or d with h | h | h <;> push_cast [h] <;> linarith

/-- Dividing by a prime square coprime to n preserves the reduced residue
condition and makes the available interval shorter by that square. -/
theorem card_square_multiples {n p : ℕ} (hp : p.Prime) (hpndvd : ¬ p ∣ n) :
    #((Icc 1 n).filter (fun a => n.Coprime a ∧ p ^ 2 ∣ a)) = coprimeCount n (n / p ^ 2) := by
  unfold coprimeCount
  have hp2 : 0 < p ^ 2 := pow_pos hp.pos _
  have hcop : n.Coprime (p ^ 2) := ((hp.coprime_iff_not_dvd.mpr hpndvd).symm).pow_right _
  refine card_bij (fun a _ => a / p ^ 2) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hA, hC, hD⟩ := mem_filter.mp ha
    obtain ⟨ha1, han⟩ := mem_Icc.mp hA
    have eq : a / p ^ 2 * p ^ 2 = a := Nat.div_mul_cancel hD
    have hl : 1 ≤ a / p ^ 2 := by
      by_contra! hzero
      have hz : a / p ^ 2 = 0 := Nat.le_zero.mp (Nat.lt_succ_iff.mp hzero)
      simp [hz] at eq
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, Nat.div_le_div_right han⟩,
      hC.coprime_dvd_right (Nat.div_dvd_of_dvd hD)⟩
  · intro a ha b hb eq
    have haD : p ^ 2 ∣ a := (mem_filter.mp ha).2.2
    have hbD : p ^ 2 ∣ b := (mem_filter.mp hb).2.2
    calc
      a = a / p ^ 2 * p ^ 2 := (Nat.div_mul_cancel haD).symm
      _ = b / p ^ 2 * p ^ 2 := congrArg (· * p ^ 2) eq
      _ = b := Nat.div_mul_cancel hbD
  · intro b hb
    obtain ⟨hB, hC⟩ := mem_filter.mp hb
    obtain ⟨hb1, hbn⟩ := mem_Icc.mp hB
    refine ⟨b * p ^ 2, ?_, Nat.mul_div_cancel b hp2⟩
    have up := (Nat.le_div_iff_mul_le hp2).mp hbn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (by omega) hp2, up⟩,
      hC.mul_right hcop, dvd_mul_left _ _⟩


end A345128Sieve

namespace A345128Sieve

open Finset

/-- If fewer than half of the reduced residues have a repeated prime
factor, a residue and its complement are both squarefree. -/
theorem existence_of_half_bound {n : ℕ} (hn : 1 < n)
    (h : 2 * #((Icc 1 n).filter (fun a => n.Coprime a ∧ ¬Squarefree a)) < n.totient) :
    ∃ s t : ℕ, 0 < s ∧ s ≤ t ∧ s + t = n ∧ Squarefree (s * t) := by
  let R := (Icc 1 n).filter (Nat.Coprime n)
  let B := R.filter (fun a => ¬Squarefree a)
  let D := R.filter (fun a => ¬Squarefree (n - a))
  have Rlt {a : ℕ} (ha : a ∈ R) : a < n := by
    obtain ⟨hI, hc⟩ := mem_filter.mp ha
    refine lt_of_le_of_ne (mem_Icc.mp hI).2 ?_
    intro he
    subst a
    have hn1 := Nat.ne_of_gt hn
    simp [hn1] at hc
  have comp {a : ℕ} (ha : a ∈ R) : n - a ∈ R := by
    obtain ⟨hI,hcop⟩ := mem_filter.mp ha
    have hN := Rlt ha
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hca := (Nat.coprime_sub_self_right hN.le).mpr hcop.symm
    have hswap : (n - a).Coprime (n - (n - a)) := by
      simpa only [show n - (n - a) = a by omega] using hca.symm
    exact ((Nat.coprime_sub_self_right (Nat.sub_le n a)).mp hswap).symm
  have double {a : ℕ} (ha : a ∈ R) : n - (n - a) = a := by
    have := Rlt ha
    omega
  have hequal : #D = #B := by
    refine card_bij (fun a _ => n - a) (fun a ha => ?_) ?_ ?_
    · obtain ⟨haR,haD⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨comp haR,haD⟩
    · intro a ha b hb eq
      have ea := double (mem_filter.mp ha).1
      have eb := double (mem_filter.mp hb).1
      rw [← ea, ← eb, eq]
    · intro b hb
      obtain ⟨hbR,hbB⟩ := mem_filter.mp hb
      refine ⟨n - b, mem_filter.mpr ⟨comp hbR, ?_⟩, double hbR⟩
      rw [double hbR]
      exact hbB
  have hB : #B = #((Icc 1 n).filter (fun a => n.Coprime a ∧ ¬Squarefree a)) := by
    simp [B, R, filter_filter, and_comm]
  have hR : #R = n.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [R, mem_filter, mem_Icc, mem_range]
    have hn1 := Nat.ne_of_gt hn
    constructor
    · intro ha
      exact ⟨Rlt (mem_filter.mpr ⟨mem_Icc.mpr ha.1,ha.2⟩), ha.2⟩
    · rintro ⟨ha,hC⟩
      refine ⟨⟨?_,ha.le⟩,hC⟩
      by_contra! hr
      have h0 : a = 0 := by omega
      exact hn1 (by simpa [h0] using hC)
  have hcover : #(B ∪ D) < #R := by
    have hU := card_union_le B D
    rw [hequal, hB] at hU
    rw [hR]
    omega
  obtain ⟨a,ha,hnot⟩ := exists_mem_notMem_of_card_lt_card hcover
  have hsf1 : Squarefree a := by
    by_contra hbad
    exact hnot (mem_union_left _ (mem_filter.mpr ⟨ha,hbad⟩))
  have hsf2 : Squarefree (n - a) := by
    by_contra hbad
    exact hnot (mem_union_right _ (mem_filter.mpr ⟨ha,hbad⟩))
  have ha0 : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
  have haN := Rlt ha
  have hacop : a.Coprime (n - a) :=
    (Nat.coprime_sub_self_right haN.le).mpr (mem_filter.mp ha).2.symm
  have hprod := (Nat.squarefree_mul hacop).mpr ⟨hsf1,hsf2⟩
  rcases le_total a (n - a) with hle | hle
  · exact ⟨a,n-a,ha0,hle,by omega,hprod⟩
  · exact ⟨n-a,a,by omega,hle,by omega,by simpa [Nat.mul_comm] using hprod⟩

end A345128Sieve


namespace A345128Sieve

open Finset

/-- Cover the bad reduced residues by the multiples of prime squares. -/
theorem union_bound (n : ℕ) :
    #((Icc 1 n).filter (fun a => n.Coprime a ∧ ¬Squarefree a)) ≤
      ∑ p ∈ (Icc 2 n.sqrt).filter (fun p => p.Prime ∧ ¬p ∣ n),
        #((Icc 1 n).filter (fun a => n.Coprime a ∧ p ^ 2 ∣ a)) := by
  classical
  let P := (Icc 2 n.sqrt).filter (fun p => p.Prime ∧ ¬p ∣ n)
  let A (p : ℕ) := (Icc 1 n).filter (fun a => n.Coprime a ∧ p ^ 2 ∣ a)
  refine (card_le_card (t := P.biUnion A) ?_).trans (card_biUnion_le ..)
  intro a ha
  obtain ⟨haI, hac, hbad⟩ := mem_filter.mp ha
  obtain ⟨ha1, han⟩ := mem_Icc.mp haI
  rw [Nat.squarefree_iff_prime_squarefree] at hbad
  push Not at hbad
  obtain ⟨p, hp, hpa⟩ := hbad
  have hp2 : p * p ≤ n := (Nat.le_of_dvd ha1 hpa).trans han
  have hPle : p ≤ n.sqrt := Nat.le_sqrt.mpr hp2
  have hnd : ¬ p ∣ n := by
    intro hn
    have hp1 : p ∣ 1 := by
      simpa only [hac.gcd_eq_one] using Nat.dvd_gcd hn (dvd_of_mul_right_dvd hpa)
    exact hp.not_dvd_one hp1
  exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,hPle⟩,hp,hnd⟩,
    mem_filter.mpr ⟨haI,hac,by simpa [pow_two] using hpa⟩⟩

end A345128Sieve


namespace A345128Sieve

open Finset

private theorem reciprocal_step {a : ℚ} (ha : 0 < a) :
    1 / (a + 2) ^ 2 ≤ (1 / a - 1 / (a + 2)) / 2 := by
  have ha2 : 0 < a + 2 := by linarith
  field_simp
  nlinarith only [ha]

/-- The positive odd-integer tail of reciprocal squares has a rational
upper bound, by telescoping consecutive reciprocal terms. -/
theorem reciprocal_tail {Y : ℚ} (hY : 0 < Y) (K : ℕ) :
    (∑ j ∈ range K, 1 / (Y + 2 * ((j : ℚ) + 1)) ^ 2) ≤ 1 / Y / 2 := by
  have partialSum (k : ℕ) :
      (∑ j ∈ range k, 1 / (Y + 2 * ((j : ℚ) + 1)) ^ 2) ≤
        (1 / Y - 1 / (Y + 2 * (k : ℚ))) / 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have h := reciprocal_step (a := Y + 2 * (k : ℚ)) (by positivity)
      have he : Y + 2 * ((k : ℚ) + 1) = Y + 2 * (k : ℚ) + 2 := by ring
      push_cast
      rw [he]
      linarith
  exact (partialSum K).trans (by
    have h : 0 ≤ 1 / (Y + 2 * (K : ℚ)) := by positivity
    linarith)

end A345128Sieve


namespace A345128Sieve

open Finset

private def residuePrimes (n : ℕ) : Finset ℕ :=
  (Icc 2 n.sqrt).filter fun p => p.Prime ∧ ¬p ∣ n

private def cost (n Y p : ℕ) : ℚ :=
  if p ≤ Y then (n.totient : ℚ) / (p : ℚ) ^ 2 + (2 : ℚ) ^ n.primeFactors.card / 2
  else (n : ℚ) / (p : ℚ) ^ 2

/-- A finite sum of upper bounds for the forbidden residues suffices.
Small primes use the Möbius rounding bound and large primes use the total
number of multiples. When Y ≥ sqrt(n) all primes use the former bound. -/
theorem existence_of_sieve_sum {n : ℕ} (hn : 1 < n) (Y : ℕ)
    (hs : ∑ p ∈ residuePrimes n, cost n Y p < (n.totient : ℚ) / 2) :
    ∃ s t : ℕ, 0 < s ∧ s ≤ t ∧ s + t = n ∧ Squarefree (s * t) := by
  apply existence_of_half_bound hn
  let bad := #((Icc 1 n).filter (fun a => n.Coprime a ∧ ¬Squarefree a))
  let C (p : ℕ) := #((Icc 1 n).filter (fun a => n.Coprime a ∧ p ^ 2 ∣ a))
  change 2 * bad < n.totient
  have h₁ : (bad : ℚ) ≤ ∑ p ∈ residuePrimes n, (C p : ℚ) := by
    exact_mod_cast union_bound n
  have h₂ : (∑ p ∈ residuePrimes n, (C p : ℚ)) ≤ ∑ p ∈ residuePrimes n, cost n Y p := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hI,hprime,hd⟩ := mem_filter.mp hp
    have hpow : 0 < (p ^ 2 : ℕ) := pow_pos hprime.pos _
    have hdiv : ((n / p ^ 2 : ℕ) : ℚ) ≤ (n : ℚ) / (p : ℚ) ^ 2 := by
      simpa only [Nat.cast_pow] using (division_window n hpow).2
    unfold cost
    split_ifs with hy
    · change (#((Icc 1 n).filter (fun a => n.Coprime a ∧ p ^ 2 ∣ a)) : ℚ) ≤ _
      rw [card_square_multiples hprime hd]
      calc
        _ ≤ ((n / p ^ 2 : ℕ) : ℚ) * n.totient / n + (2 : ℚ) ^ n.primeFactors.card / 2 :=
          count_upper hn _
        _ ≤ ((n : ℚ) / (p : ℚ) ^ 2) * n.totient / n + (2 : ℚ) ^ n.primeFactors.card / 2 := by
          gcongr
        _ = _ := by
          have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
          field_simp
    · have hcount : C p ≤ #((Icc 1 n).filter (p ^ 2 ∣ ·)) :=
        card_le_card (fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.2⟩)
      rw [card_multiple_Icc] at hcount
      have hc : (C p : ℚ) ≤ ((n / p ^ 2 : ℕ) : ℚ) := by exact_mod_cast hcount
      exact hc.trans hdiv
  have ht := (h₁.trans h₂).trans_lt hs
  exact_mod_cast (show (2 : ℚ) * (bad : ℚ) < n.totient by linarith)

end A345128Sieve


namespace A345128Sieve

open Finset

private def primesThrough (odd : Bool) (m : ℕ) : Finset ℕ :=
  (Icc 2 m).filter fun p => p.Prime ∧ (odd → p ≠ 2)

private theorem card_difference_le {S T : Finset ℕ} (h : S.card ≤ T.card) :
    (S \ T).card ≤ (T \ S).card := by
  have hs := card_sdiff_add_card_inter S T
  have ht := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at ht
  omega

/-- Cancel the common factors of two products and compare the unmatched factors
to powers of a single cutoff value. -/
private theorem prod_le_ref {S T : Finset ℕ} {g : ℕ → ℚ} {c : ℚ} (hc : 0 ≤ c)
    (hg : ∀ p ∈ S, 0 ≤ g p)
    (hS : ∀ p ∈ S \ T, g p ≤ c) (hT : ∀ p ∈ T \ S, c ≤ g p)
    (hpow : c ^ (S \ T).card ≤ c ^ (T \ S).card) :
    (∏ p ∈ S, g p) ≤ ∏ p ∈ T, g p := by
  have heS : (∏ p ∈ S \ T, g p) ≤ c ^ (S \ T).card := by
    rw [← prod_const]
    exact prod_le_prod (fun p hp => hg p (mem_sdiff.mp hp).1) hS
  have heT : c ^ (T \ S).card ≤ ∏ p ∈ T \ S, g p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => hc) hT
  rw [← prod_inter_mul_prod_sdiff S T, ← prod_inter_mul_prod_sdiff T S, inter_comm T S]
  exact mul_le_mul_of_nonneg_left (heS.trans (hpow.trans heT))
    (prod_nonneg fun p hp => hg p (mem_inter.mp hp).1)

private theorem initial_prime_product_lower {S : Finset ℕ} {odd : Bool} {m : ℕ}
    (hm : 1 ≤ m) (hS : ∀ p ∈ S, p.Prime ∧ (odd → p ≠ 2))
    (hc : (primesThrough odd m).card ≤ S.card) :
    (∏ p ∈ primesThrough odd m, (p : ℚ)) ≤ ∏ p ∈ S, (p : ℚ) := by
  apply prod_le_ref (c := (m : ℚ)) (by positivity) (fun _ _ => by positivity)
  · intro p hp
    exact_mod_cast (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).2
  · intro p hp
    obtain ⟨hpS,hpT⟩ := mem_sdiff.mp hp
    have hlt : m < p := by
      by_contra! le
      exact hpT (mem_filter.mpr ⟨mem_Icc.mpr ⟨(hS p hpS).1.two_le,le⟩,hS p hpS⟩)
    exact_mod_cast hlt.le
  · apply pow_le_pow_right₀ (by exact_mod_cast hm)
    exact card_difference_le hc

private def totientWeight (p : ℕ) : ℚ := 1 - 1 / (p : ℚ)

private theorem totientWeight_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ totientWeight p := by
  have hpq : 1 ≤ (p : ℚ) := by exact_mod_cast hp
  unfold totientWeight
  have hpos : 0 < (p : ℚ) := by linarith
  have hh := (div_le_iff₀ hpos).mpr (show (1 : ℚ) ≤ 1 * (p : ℚ) by simpa using hpq)
  linarith

private theorem totientWeight_le_one (p : ℕ) : totientWeight p ≤ 1 := by
  unfold totientWeight
  have : 0 ≤ 1 / (p : ℚ) := by positivity
  linarith

private theorem totientWeight_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    totientWeight a ≤ totientWeight b := by
  have haQ : 0 < (a : ℚ) := by positivity
  have hQ : (a : ℚ) ≤ b := by exact_mod_cast hab
  have := div_le_div_of_nonneg_left (by norm_num : (0 : ℚ) ≤ 1) haQ hQ
  unfold totientWeight
  linarith

private theorem initial_totient_product_lower {S : Finset ℕ} {odd : Bool} {m : ℕ}
    (hm : 1 ≤ m) (hS : ∀ p ∈ S, p.Prime ∧ (odd → p ≠ 2))
    (hc : S.card ≤ (primesThrough odd m).card) :
    (∏ p ∈ primesThrough odd m, totientWeight p) ≤ ∏ p ∈ S, totientWeight p := by
  apply prod_le_ref (c := totientWeight m) (totientWeight_nonneg hm)
  · intro p hp
    exact totientWeight_nonneg ((mem_Icc.mp (mem_filter.mp hp).1).1.trans' (by decide))
  · intro p hp
    obtain ⟨hp2,hpm⟩ := mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
    exact totientWeight_mono (by omega) hpm
  · intro p hp
    obtain ⟨hpS,hpT⟩ := mem_sdiff.mp hp
    have hlt : m < p := by
      by_contra! le
      exact hpT (mem_filter.mpr ⟨mem_Icc.mpr ⟨(hS p hpS).1.two_le,le⟩,hS p hpS⟩)
    exact totientWeight_mono (by omega) hlt.le
  · exact pow_le_pow_of_le_one (totientWeight_nonneg hm) (totientWeight_le_one m)
      (card_difference_le hc)

private def ratioWeight (p : ℕ) : ℚ := 4 * (p : ℚ) / ((p : ℚ) - 1) ^ 2

private theorem ratioWeight_nonneg (p : ℕ) : 0 ≤ ratioWeight p := by
  unfold ratioWeight
  positivity

private theorem ratioWeight_antitone {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    ratioWeight b ≤ ratioWeight a := by
  have hA : 0 < (a : ℚ) - 1 := by exact sub_pos.mpr (by exact_mod_cast ha)
  have habQ : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hB : 0 < (b : ℚ) - 1 := by linarith
  have rewrite (x : ℚ) (hx : 0 < x - 1) :
      4 * x / (x - 1)^2 = 4 / (x - 1) + 4 / (x - 1)^2 := by
    field_simp
    ring
  unfold ratioWeight
  rw [rewrite _ hA, rewrite _ hB]
  gcongr

private theorem initial_ratio_product_upper {S : Finset ℕ} {odd : Bool} {m : ℕ}
    (hm : 1 < m) (hm1 : ratioWeight m ≤ 1)
    (hS : ∀ p ∈ S, p.Prime ∧ (odd → p ≠ 2)) (hc : (primesThrough odd m).card ≤ S.card) :
    (∏ p ∈ S, ratioWeight p) ≤ ∏ p ∈ primesThrough odd m, ratioWeight p := by
  apply prod_le_ref (c := ratioWeight m) (ratioWeight_nonneg m) (fun p _ => ratioWeight_nonneg p)
  · intro p hp
    obtain ⟨hpS,hpT⟩ := mem_sdiff.mp hp
    have hlt : m < p := by
      by_contra! le
      exact hpT (mem_filter.mpr ⟨mem_Icc.mpr ⟨(hS p hpS).1.two_le,le⟩,hS p hpS⟩)
    exact ratioWeight_antitone hm hlt.le
  · intro p hp
    obtain ⟨hp2,hpm⟩ := mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1
    exact ratioWeight_antitone (by omega) hpm
  · exact pow_le_pow_of_le_one (ratioWeight_nonneg m) hm1 (card_difference_le hc)

private theorem factor_eligibility (n : ℕ) (excludeTwo : Bool) (h2 : excludeTwo → ¬ 2 ∣ n) :
    ∀ p ∈ n.primeFactors, p.Prime ∧ (excludeTwo → p ≠ 2) := by
  intro p hp
  refine ⟨Nat.prime_of_mem_primeFactors hp, fun he h => ?_⟩
  subst p
  exact h2 he (Nat.dvd_of_mem_primeFactors hp)

private theorem totient_product (n : ℕ) :
    (n.totient : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, totientWeight p := by
  simpa only [totientWeight, one_div] using Nat.totient_eq_mul_prod_factors n

private theorem rounding_square_upper {n : ℕ} (hn : 0 < n) :
    ((2 : ℚ) ^ n.primeFactors.card * (n.sqrt : ℚ)) ^ 2 ≤
      (∏ p ∈ n.primeFactors, ratioWeight p) * (n.totient : ℚ) ^ 2 := by
  let S := n.primeFactors
  let A : ℚ := ∏ p ∈ S, (p : ℚ)
  let F : ℚ := ∏ p ∈ S, ratioWeight p
  let G : ℚ := ∏ p ∈ S, totientWeight p
  have hA : A ≤ (n : ℚ) := by
    dsimp only [A, S]
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hF : 0 ≤ F := prod_nonneg fun p _ => ratioWeight_nonneg p
  have hGn : (n.totient : ℚ) = (n : ℚ) * G := totient_product n
  have hprod : F * A * G ^ 2 = (4 : ℚ)^S.card := by
    dsimp only [F, A, G]
    rw [← prod_const (s := S) (4 : ℚ), ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hpQ : (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
    unfold ratioWeight totientWeight
    field_simp
  have hfour : (4 : ℚ)^S.card ≤ F * (n : ℚ) * G^2 := by
    rw [← hprod]
    gcongr
  have hsqrt : (n.sqrt : ℚ)^2 ≤ (n : ℚ) := by
    rw [pow_two]
    exact_mod_cast Nat.sqrt_le n
  have hbase : ((2 : ℚ)^S.card)^2 = (4 : ℚ)^S.card := by
    rw [← pow_mul, mul_comm S.card 2, pow_mul]
    norm_num
  calc
    _ = (4 : ℚ)^S.card * (n.sqrt : ℚ)^2 := by rw [mul_pow, hbase]
    _ ≤ (4 : ℚ)^S.card * (n : ℚ) := by gcongr
    _ ≤ (F * (n : ℚ) * G^2) * (n : ℚ) := by gcongr
    _ = _ := by rw [hGn]; ring

private theorem rounding_lt_of_ratio {n : ℕ} (hn : 0 < n) {gap : ℚ} (hg : 0 ≤ gap)
    (hF : (∏ p ∈ n.primeFactors, ratioWeight p) < gap ^ 2) :
    (2 : ℚ) ^ n.primeFactors.card * (n.sqrt : ℚ) < gap * (n.totient : ℚ) := by
  have hphi : (0 : ℚ) < (n.totient : ℚ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hsq := (rounding_square_upper hn).trans_lt
    (mul_lt_mul_of_pos_right hF (sq_pos_of_pos hphi))
  by_contra! h
  have hreverse := pow_le_pow_left₀ (show 0 ≤ gap * (n.totient : ℚ) by positivity) h 2
  rw [mul_pow] at hreverse
  exact (not_lt_of_ge hreverse) hsq

end A345128Sieve


namespace A345128Sieve

open Finset

private def squareRecip (p : ℕ) : ℚ := 1 / (p : ℚ) ^ 2

private theorem squareRecip_nonneg (p : ℕ) : 0 ≤ squareRecip p := by
  unfold squareRecip
  positivity

private theorem odd_reciprocal_tail {Y : ℕ} (hY : 0 < Y) (ho : Odd Y)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Y < p ∧ Odd p) :
    ∑ p ∈ s, squareRecip p ≤ 1 / (Y : ℚ) / 2 := by
  let K := s.sup id + 1
  let f (j : ℕ) := Y + 2 * (j + 1)
  have hsub : s ⊆ (range K).image f := by
    intro p hp
    obtain ⟨hlt, ⟨x,hx⟩⟩ := hs p hp
    obtain ⟨y,hy⟩ := ho
    have hmax : p ≤ s.sup id := le_sup (f := id) hp
    refine mem_image.mpr ⟨x - y - 1, mem_range.mpr ?_, ?_⟩
    · dsimp only [K]
      omega
    · dsimp only [f]
      omega
  calc
    _ ≤ ∑ p ∈ (range K).image f, squareRecip p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => squareRecip_nonneg p)
    _ = ∑ j ∈ range K, 1 / ((Y : ℚ) + 2 * ((j : ℚ) + 1)) ^ 2 := by
      rw [sum_image]
      · simp only [f, squareRecip, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      · intro a _ b _ eq
        dsimp only [f] at eq
        omega
    _ ≤ _ := reciprocal_tail (by exact_mod_cast hY) K

private theorem residue_small_subset {n Y : ℕ} {excludeTwo : Bool} (he : excludeTwo → 2 ∣ n) :
    (residuePrimes n).filter (· ≤ Y) ⊆ primesThrough excludeTwo Y := by
  intro p hp
  obtain ⟨hp, hY⟩ := mem_filter.mp hp
  obtain ⟨hI, hprime, hnd⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hI).1,hY⟩, hprime, fun hB h2 => ?_⟩
  exact hnd (h2.symm ▸ he hB)

private theorem residue_tail_sum (n : ℕ) {Y : ℕ} (hY : 2 ≤ Y) (ho : Odd Y) :
    (∑ p ∈ (residuePrimes n).filter (fun p => ¬p ≤ Y), squareRecip p) ≤ 1 / (Y : ℚ) / 2 := by
  apply odd_reciprocal_tail (by omega) ho
  intro p hp
  obtain ⟨hp, hgt⟩ := mem_filter.mp hp
  have hprime := (mem_filter.mp hp).2.1
  exact ⟨by omega, hprime.odd_of_ne_two (by omega)⟩

private theorem residue_recip_bound {n Y : ℕ} {excludeTwo : Bool} (hY : 2 ≤ Y) (ho : Odd Y)
    (he : excludeTwo → 2 ∣ n) :
    (∑ p ∈ residuePrimes n, squareRecip p) ≤
      (∑ p ∈ primesThrough excludeTwo Y, squareRecip p) + 1 / (Y : ℚ) / 2 := by
  rw [← sum_filter_add_sum_filter_not (residuePrimes n) (· ≤ Y)]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (residue_small_subset he)
    (fun p _ _ => squareRecip_nonneg p)) (residue_tail_sum n hY ho)

private theorem split_cost (n Y : ℕ) :
    (∑ p ∈ residuePrimes n, cost n Y p) =
      (n.totient : ℚ) * (∑ p ∈ (residuePrimes n).filter (· ≤ Y), squareRecip p) +
      (((residuePrimes n).filter (· ≤ Y)).card : ℚ) * ((2 : ℚ)^n.primeFactors.card / 2) +
      (n : ℚ) * (∑ p ∈ (residuePrimes n).filter (fun p => ¬p ≤ Y), squareRecip p) := by
  rw [← sum_filter_add_sum_filter_not (residuePrimes n) (· ≤ Y)]
  congr 1
  · rw [mul_sum, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [cost, if_pos (mem_filter.mp hp).2, squareRecip]
    ring
  · rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [cost, if_neg (mem_filter.mp hp).2, squareRecip]
    ring

private theorem split_cost_upper {n Y : ℕ} {excludeTwo : Bool}
    (hY : 2 ≤ Y) (ho : Odd Y) (he : excludeTwo → 2 ∣ n) :
    (∑ p ∈ residuePrimes n, cost n Y p) ≤
      (n.totient : ℚ) * (∑ p ∈ primesThrough excludeTwo Y, squareRecip p) +
      ((primesThrough excludeTwo Y).card : ℚ) * ((2 : ℚ)^n.primeFactors.card / 2) +
      (n : ℚ) * (1 / (Y : ℚ) / 2) := by
  have hsub := residue_small_subset (n := n) (Y := Y) he
  have hs := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => squareRecip_nonneg p)
  have hc : (((residuePrimes n).filter (· ≤ Y)).card : ℚ) ≤ (primesThrough excludeTwo Y).card := by
    exact_mod_cast card_le_card hsub
  have ht := residue_tail_sum n hY ho
  rw [split_cost]
  gcongr

private theorem full_cost_upper (n : ℕ) :
    (∑ p ∈ residuePrimes n, cost n n.sqrt p) ≤
      (n.totient : ℚ) * (∑ p ∈ residuePrimes n, squareRecip p) +
      (n.sqrt : ℚ) * ((2 : ℚ)^n.primeFactors.card / 2) := by
  have hA : (residuePrimes n).filter (· ≤ n.sqrt) = residuePrimes n := by
    apply filter_true_of_mem
    intro x hx
    exact (mem_Icc.mp (mem_filter.mp hx).1).2
  have hB : (residuePrimes n).filter (fun p => ¬p ≤ n.sqrt) = ∅ := by
    apply filter_false_of_mem
    intro x hx hnot
    exact hnot ((mem_Icc.mp (mem_filter.mp hx).1).2)
  have hcNat : (residuePrimes n).card ≤ n.sqrt := by
    have hc := card_filter_le (s := Icc 2 n.sqrt) (fun p => p.Prime ∧ ¬p ∣ n)
    rw [Nat.card_Icc] at hc
    change (residuePrimes n).card ≤ n.sqrt + 1 - 2 at hc
    omega
  have hc : ((residuePrimes n).card : ℚ) ≤ (n.sqrt : ℚ) := by exact_mod_cast hcNat
  rw [split_cost, hA, hB, sum_empty, mul_zero, add_zero]
  gcongr

end A345128Sieve

namespace A345128Sieve

open Finset

private theorem existence_small_omega {n N Y r : ℕ} {excludeTwo : Bool} {lower : ℚ}
    (hn : 1 < n) (hN : N ≤ n) (hr : n.primeFactors.card ≤ r)
    (hY : 2 ≤ Y) (ho : Odd Y) (he : excludeTwo → 2 ∣ n)
    (hG : lower ≤ ∏ p ∈ n.primeFactors, totientWeight p)
    (hgap : 0 ≤ 1 - 2 * ∑ p ∈ primesThrough excludeTwo Y, squareRecip p)
    (hcert : (primesThrough excludeTwo Y).card * (2 : ℚ)^r <
      (N : ℚ) * (lower * (1 - 2 * ∑ p ∈ primesThrough excludeTwo Y, squareRecip p) - 1 / (Y : ℚ))) :
    ∃ s t : ℕ, 0 < s ∧ s ≤ t ∧ s + t = n ∧ Squarefree (s * t) := by
  let S := ∑ p ∈ primesThrough excludeTwo Y, squareRecip p
  let C : ℚ := (primesThrough excludeTwo Y).card
  let d : ℚ := lower * (1 - 2 * S) - 1 / (Y : ℚ)
  change 0 ≤ 1 - 2 * S at hgap
  change C * (2 : ℚ)^r < (N : ℚ) * d at hcert
  have hnonneg : 0 ≤ C := by dsimp only [C]; positivity
  have hd : 0 ≤ d := by
    by_contra! h
    have hle : (N : ℚ) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
    exact (not_lt_of_ge (mul_nonneg hnonneg (by positivity))) (hcert.trans_le hle)
  have hc : (N : ℚ) ≤ n := by exact_mod_cast hN
  have hnr : C * (2 : ℚ)^n.primeFactors.card ≤ C * (2 : ℚ)^r :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hr) hnonneg
  have hstrict := ((hnr.trans_lt hcert).trans_le (mul_le_mul_of_nonneg_right hc hd))
  have hphi : (n : ℚ) * lower ≤ (n.totient : ℚ) := by
    rw [totient_product]
    exact mul_le_mul_of_nonneg_left hG (by positivity)
  have hlast := mul_le_mul_of_nonneg_right hphi hgap
  have hsum := split_cost_upper (n := n) hY ho he
  change (∑ p ∈ residuePrimes n, cost n Y p) ≤ (n.totient : ℚ) * S +
    C * ((2 : ℚ)^n.primeFactors.card / 2) + (n : ℚ) * (1 / (Y : ℚ) / 2) at hsum
  apply existence_of_sieve_sum hn Y
  dsimp only [d] at hstrict
  linarith only [hsum, hstrict, hlast]

private theorem existence_large_omega {n : ℕ} {excludeTwo : Bool} {gap : ℚ}
    (hn : 1 < n) (he : excludeTwo → 2 ∣ n)
    (hrec : 2 * ((∑ p ∈ primesThrough excludeTwo 101, squareRecip p) + 1 / (101 : ℚ) / 2) ≤ 1 - gap)
    (hround : (2 : ℚ)^n.primeFactors.card * (n.sqrt : ℚ) < gap * (n.totient : ℚ)) :
    ∃ s t : ℕ, 0 < s ∧ s ≤ t ∧ s + t = n ∧ Squarefree (s * t) := by
  have hs := residue_recip_bound (Y := 101) (by decide) (by decide) he
  have hq : 2 * (∑ p ∈ residuePrimes n, squareRecip p) ≤ 1 - gap := by linarith
  have hm := mul_le_mul_of_nonneg_left hq (show 0 ≤ (n.totient : ℚ) by positivity)
  apply existence_of_sieve_sum hn n.sqrt
  have h := full_cost_upper n
  linarith only [h, hm, hround]

set_option maxRecDepth 10000 in
theorem exists_large {n : ℕ} (hn : 30000 ≤ n) :
    ∃ s t : ℕ, 0 < s ∧ s ≤ t ∧ s + t = n ∧ Squarefree (s * t) := by
  have hn1 : 1 < n := by omega
  by_cases h2 : 2 ∣ n
  · have primes := factor_eligibility n false (fun h => by cases h)
    by_cases h7 : n.primeFactors.card ≤ 7
    · have hc : n.primeFactors.card ≤ (primesThrough false 17).card :=
        h7.trans (by decide +kernel)
      exact existence_small_omega (excludeTwo := true) (Y := 15) hn1 hn h7
        (by decide) (by decide) (fun _ => h2)
        (initial_totient_product_lower (m := 17) (by decide) primes hc)
        (by decide +kernel) (by decide +kernel)
    · have hc : (primesThrough false 19).card ≤ n.primeFactors.card := by
        have h8 : (primesThrough false 19).card = 8 := by decide +kernel
        omega
      apply existence_large_omega (excludeTwo := true) (gap := 7 / 12) hn1 (fun _ => h2)
        (by decide +kernel)
      apply rounding_lt_of_ratio (by omega) (by norm_num)
      exact (initial_ratio_product_upper (by decide) (by norm_num [ratioWeight]) primes hc).trans_lt
        (by decide +kernel)
  · have primes := factor_eligibility n true (fun _ => h2)
    by_cases h5 : n.primeFactors.card ≤ 5
    · have hc : n.primeFactors.card ≤ (primesThrough true 13).card :=
        h5.trans (by decide +kernel)
      exact existence_small_omega (excludeTwo := false) (Y := 57) hn1 hn h5
        (by decide) (by decide) (fun h => by cases h)
        (initial_totient_product_lower (m := 13) (by decide) primes hc)
        (by decide +kernel) (by decide +kernel)
    · by_cases h7 : n.primeFactors.card ≤ 7
      · have hc : n.primeFactors.card ≤ (primesThrough true 19).card :=
          h7.trans (by decide +kernel)
        have h6 : (primesThrough true 17).card ≤ n.primeFactors.card := by
          have hc6 : (primesThrough true 17).card = 6 := by decide +kernel
          omega
        have hprod := initial_prime_product_lower (by decide) primes h6
        have hprimorial : (255255 : ℚ) = ∏ p ∈ primesThrough true 17, (p : ℚ) := by decide +kernel
        have hprodLe : (∏ p ∈ n.primeFactors, (p : ℚ)) ≤ (n : ℚ) := by
          rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd (by omega : 0 < n) (Nat.prod_primeFactors_dvd n)
        have hN : 255255 ≤ n := by exact_mod_cast (hprimorial.le.trans (hprod.trans hprodLe))
        exact existence_small_omega (excludeTwo := false) (Y := 57) hn1 hN h7
          (by decide) (by decide) (fun h => by cases h)
          (initial_totient_product_lower (m := 19) (by decide) primes hc)
          (by decide +kernel) (by decide +kernel)
      · have hc : (primesThrough true 23).card ≤ n.primeFactors.card := by
          have h8 : (primesThrough true 23).card = 8 := by decide +kernel
          omega
        apply existence_large_omega (excludeTwo := false) (gap := 1 / 12) hn1 (fun h => by cases h)
          (by decide +kernel)
        apply rounding_lt_of_ratio (by omega) (by norm_num)
        exact (initial_ratio_product_upper (by decide) (by norm_num [ratioWeight]) primes hc).trans_lt
          (by decide +kernel)

end A345128Sieve


namespace A345128Small

-- Product of the primes through 173. Only prime squares with primes in
-- that range can divide a positive integer at most 30000.
private def smallPrimorial : ℕ := 166589903787325219380851695350896256250980509594874862046961683989710

private theorem support_certificate :
    ∀ p : Fin 174, (p : ℕ).Prime → (p : ℕ) ∣ smallPrimorial ∧
      ¬ (p : ℕ) * (p : ℕ) ∣ smallPrimorial := by
  decide +kernel

private abbrev quickSquarefree (m : ℕ) : Prop :=
  m.gcd (smallPrimorial * smallPrimorial) = m.gcd smallPrimorial

private theorem quickSquarefree_sound {m : ℕ} (hpos : 0 < m) (hm : m ≤ 30000)
    (h : quickSquarefree m) : Squarefree m := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hp2 => ?_
  have hpBound : p * p ≤ 30000 := (Nat.le_of_dvd hpos hp2).trans hm
  have hpFin : p < 174 := by
    by_contra! hlarge
    have hbad : 174 * 174 ≤ p*p := Nat.mul_le_mul hlarge hlarge
    omega
  obtain ⟨hpP, hpP2⟩ := support_certificate ⟨p,hpFin⟩ hp
  have hd := Nat.dvd_gcd hp2 (mul_dvd_mul hpP hpP)
  rw [h] at hd
  exact hpP2 (hd.trans (Nat.gcd_dvd_right _ _))

private def valid (n s : ℕ) : Bool :=
  decide (0 < s ∧ s + s ≤ n ∧ s.Coprime (n - s) ∧ quickSquarefree s ∧ quickSquarefree (n - s))

private def choices : List ℕ := [1, 2, 3, 5, 6, 7, 10, 11, 13]

private def block (start : ℕ) : Prop :=
  (List.range' start 3000).all (fun n => choices.any (valid n)) = true

private theorem in_block {start : ℕ} (h : block start) (i : Fin 3000) :
    choices.any (valid (i + start)) = true := by
  apply List.all_eq_true.mp h
  rw [List.mem_range'_1]
  have hi := i.isLt
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
private theorem check_blocks :
    block 2 ∧ block 3002 ∧ block 6002 ∧ block 9002 ∧ block 12002 ∧
    block 15002 ∧ block 18002 ∧ block 21002 ∧ block 24002 ∧ block 27002 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals unfold block
  all_goals decide +kernel

theorem exists_small {n : ℕ} (hn : 1 < n) (hb : n ≤ 30000) :
    ∃ s t : ℕ, 0 < s ∧ s ≤ t ∧ s + t = n ∧ Squarefree (s * t) := by
  have fact : choices.any (valid n) = true := by
    have ri : (n - 2) % 3000 < 3000 := Nat.mod_lt _ (by decide)
    let i : Fin 3000 := ⟨(n - 2) % 3000, ri⟩
    have hdec : (i : ℕ) + (3000 * ((n - 2) / 3000) + 2) = n := by
      change (n - 2) % 3000 + (3000 * ((n - 2) / 3000) + 2) = n
      omega
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := check_blocks
    rw [← hdec]
    have hi : (n - 2) / 3000 < 10 := by omega
    generalize hr : (n - 2) / 3000 = j at hi ⊢
    interval_cases j
    · exact in_block h0 i
    · exact in_block h1 i
    · exact in_block h2 i
    · exact in_block h3 i
    · exact in_block h4 i
    · exact in_block h5 i
    · exact in_block h6 i
    · exact in_block h7 i
    · exact in_block h8 i
    · exact in_block h9 i
  obtain ⟨s, _, hs⟩ := List.any_eq_true.mp fact
  have htest : 0 < s ∧ s + s ≤ n ∧ s.Coprime (n - s) ∧ quickSquarefree s ∧ quickSquarefree (n - s) :=
    of_decide_eq_true hs
  obtain ⟨hpos, hdbl, hcop, hs, ht⟩ := htest
  have hs' := quickSquarefree_sound hpos (by omega) hs
  have ht' := quickSquarefree_sound (by omega) (by omega) ht
  exact ⟨s, n - s, hpos, by omega, by omega, (Nat.squarefree_mul hcop).2 ⟨hs', ht'⟩⟩

end A345128Small

theorem OMA.solution : type_of% @OMA.S_oeis_a345128.main := by
  intro n hn
  by_cases hb : n ≤ 30000
  · exact A345128Small.exists_small hn hb
  · exact A345128Sieve.exists_large (by omega)
