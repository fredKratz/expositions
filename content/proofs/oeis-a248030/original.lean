import OMAStatements.S_oeis_a248030
import Mathlib

/-!
The counterexample is 488603. For a candidate m with a prime factor p > 100
of multiplicity one, write m = d * p. Unless m + 488603 shares the prime
244301 with the totient, the proposed divisibility would imply
(d * p + 488603) * z = 2 * σ(d) * (p + 1) for a positive z.
Each d and z determines p by a linear equation. The remaining checks
enumerate products of primes at most 100, squares of larger primes times
a cofactor, and the four candidates sharing the factor 244301.
-/

namespace OMA.P_oeis_a248030

private def trialPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
    137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
    313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
    509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
    617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
    727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
    829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
    947, 953, 967, 971, 977, 983, 991, 997]

private def peel (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (n, 1)
  | fuel + 1, n =>
      if n % p = 0 then
        let a := peel p fuel (n / p)
        (a.1, 1 + p * a.2)
      else (n, 1)

private def fastSigma : List ℕ → ℕ → ℕ
  | [], n => if n = 1 then 1 else n + 1
  | p :: ps, n =>
      if n = 1 then 1
      else if n < p * p then n + 1
      else if n % p = 0 then
        let a := peel p 20 n
        a.2 * fastSigma ps a.1
      else fastSigma ps n

open ArithmeticFunction

private def smallPrimeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 32).all (fun d => decide (2 ≤ d ∧ d * d ≤ n → ¬d ∣ n))

private theorem smallPrimeTest_correct {n : ℕ} (hn : n ≤ 1000) :
    smallPrimeTest n = true ↔ n.Prime := by
  rw [smallPrimeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Nat.prime_def_le_sqrt]
  apply and_congr_right
  intro _
  constructor
  · intro h d hd hbound
    have hs : d * d ≤ n := Nat.le_sqrt.mp hbound
    have hd32 : d < 32 := by
      by_contra! hlarge
      have := Nat.mul_le_mul hlarge hlarge
      omega
    exact of_decide_eq_true (h d (List.mem_range.mpr hd32)) ⟨hd, hs⟩
  · intro h d _
    apply decide_eq_true
    intro hd
    exact h d hd.1 (Nat.le_sqrt.mpr hd.2)

private def scan (test : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => test (lo + n) && scan test lo n

private theorem scan_sound {test : ℕ → Bool} {lo len : ℕ}
    (h : scan test lo len = true) (m : ℕ) (hl : lo ≤ m) (hr : m < lo + len) :
    test m = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases hm : m = lo + len
    · simpa [hm] using h.1
    · exact ih h.2 (by omega)

private theorem prime_of_scan {p : ℕ} (hp : 2 ≤ p) (hsize : p < 702 * 702)
    (h : scan (fun d => p % d != 0) 2 700 = true) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro d hd hbound hdiv
  have hlt : d < 702 := by
    by_contra! hlarge
    have hs := Nat.le_sqrt.mp hbound
    have hh := Nat.mul_le_mul hlarge hlarge
    omega
  have hc := scan_sound h d hd (by omega)
  simpa [Nat.mod_eq_zero_of_dvd hdiv] using hc

set_option maxRecDepth 3000 in
private theorem mainPrime : Nat.Prime 488603 :=
  prime_of_scan (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 3000 in
private theorem divisorPrime : Nat.Prime 244301 :=
  prime_of_scan (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem tableBlock (i : ℕ) (hi : i < 11) :
    scan (fun n => if n ≤ 1000 then smallPrimeTest n == trialPrimes.contains n else true) (100 * i) 100 = true := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem tableBounds : trialPrimes.all (fun p => decide (p ≤ 1000)) = true := by
  decide +kernel

private theorem primeTable_iff {p : ℕ} (hp : p ≤ 1000) : p ∈ trialPrimes ↔ p.Prime := by
  have h := scan_sound (tableBlock (p / 100) (by omega)) p (by omega) (by omega)
  simp only [if_pos hp] at h
  have he : smallPrimeTest p = trialPrimes.contains p := by simpa using h
  rw [← smallPrimeTest_correct hp, he]
  simp

private theorem listedPrime {p : ℕ} (hp : p ∈ trialPrimes) : p.Prime :=
  (primeTable_iff (of_decide_eq_true (List.all_eq_true.mp tableBounds p hp))).mp hp

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem tableSorted : trialPrimes.Pairwise (· < ·) := by
  decide +kernel

private theorem geom_peel {p : ℕ} (hp : 2 ≤ p) (fuel n : ℕ)
    (hn : 0 < n) (hbound : n < 2 ^ fuel) :
    ∃ e : ℕ, n = p ^ e * (peel p fuel n).1 ∧ ¬p ∣ (peel p fuel n).1 ∧
      (peel p fuel n).2 = ∑ j ∈ Finset.range (e + 1), p ^ j := by
  induction fuel generalizing n with
  | zero => simp at hbound; omega
  | succ fuel ih =>
    by_cases h : n % p = 0
    · have hd := Nat.dvd_of_mod_eq_zero h
      have hr : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)
      have hrbound : n / p < 2 ^ fuel := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
        rw [pow_succ] at hbound
        exact hbound.trans_le (Nat.mul_le_mul_left _ hp)
      obtain ⟨e, he, hcop, hsum⟩ := ih _ hr hrbound
      simp only [peel, if_pos h]
      refine ⟨e + 1, ?_, hcop, ?_⟩
      · rw [pow_succ', mul_assoc, ← he, Nat.mul_div_cancel' hd]
      · rw [hsum]
        conv_rhs => rw [Finset.sum_range_succ']
        rw [Finset.mul_sum]
        simp only [pow_succ', pow_zero]
        ac_rfl
    · exact ⟨0, by simp [peel, h], by simp [peel, h, Nat.dvd_iff_mod_eq_zero],
        by simp [peel, h]⟩

private theorem smallFactor {n : ℕ} (hn : 1 < n) (hbound : n < 977206) (hnp : ¬n.Prime) :
    n.minFac.Prime ∧ n.minFac ∣ n ∧ n.minFac ≤ 1000 := by
  refine ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, ?_⟩
  by_contra! h
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hh := Nat.pow_le_pow_left (show 1000 ≤ n.minFac by omega) 2
  omega

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [add_comm] using (sigma_one_apply_prime_pow (i := 1) hp)

private theorem fastSigma_correct (ps : List ℕ) (n : ℕ) (hn : 0 < n) (hbound : n < 977206)
    (hp : ∀ p ∈ ps, p.Prime) (hsorted : ps.Pairwise (· < ·))
    (hcomplete : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 1000 → q ∈ ps) :
    fastSigma ps n = sigma 1 n := by
  induction ps generalizing n with
  | nil =>
    by_cases h : n = 1
    · subst n
      simp [fastSigma]
    · have hprime : n.Prime := by
        by_contra hnp
        obtain ⟨hmin, hd, hle⟩ := smallFactor (by omega) hbound hnp
        exact List.not_mem_nil (hcomplete _ hmin hd hle)
      simp [fastSigma, h, sigmaPrime hprime]
  | cons p ps ih =>
    have hprime := hp p (by simp)
    have hs := List.pairwise_cons.mp hsorted
    have hp' : ∀ q ∈ ps, q.Prime := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    by_cases h1 : n = 1
    · subst n
      simp [fastSigma]
    by_cases hsize : n < p * p
    · have hnprime : n.Prime := by
        by_contra hnp
        obtain ⟨hmin, hd, hle⟩ := smallFactor (by omega) hbound hnp
        have hmem := hcomplete _ hmin hd hle
        have hpmin : p ≤ n.minFac := by
          rcases List.mem_cons.mp hmem with he | hmem
          · omega
          · exact (hs.1 _ hmem).le
        have hsq := Nat.mul_le_mul hpmin hpmin
        have hf := Nat.minFac_sq_le_self hn hnp
        rw [pow_two] at hf
        omega
      simp [fastSigma, h1, hsize, sigmaPrime hnprime]
    by_cases hmod : n % p = 0
    · obtain ⟨e, he, hnot, hsum⟩ := geom_peel hprime.two_le 20 n hn (by omega)
      let r := (peel p 20 n).1
      have hrDvd : r ∣ n := ⟨p ^ e, by simpa [r, mul_comm] using he⟩
      have hrPos : 0 < r := Nat.pos_of_dvd_of_pos hrDvd hn
      have hrLe := Nat.le_of_dvd hn hrDvd
      have hc : ∀ q : ℕ, q.Prime → q ∣ r → q ≤ 1000 → q ∈ ps := by
        intro q hq hqd hle
        rcases List.mem_cons.mp (hcomplete q hq (hqd.trans hrDvd) hle) with heq | hm
        · subst q
          exact (hnot hqd).elim
        · exact hm
      have hcop : (p ^ e).Coprime r := (hprime.coprime_iff_not_dvd.mpr hnot).pow_left _
      have hrec := ih r hrPos (by omega) hp' hs.2 hc
      simp only [fastSigma, if_neg h1, if_neg hsize, if_pos hmod]
      change (peel p 20 n).2 * fastSigma ps r = _
      rw [hsum, hrec, ← sigma_one_apply_prime_pow hprime,
        ← isMultiplicative_sigma.map_mul_of_coprime hcop, ← he]
    · have hc : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 1000 → q ∈ ps := by
        intro q hq hqd hle
        rcases List.mem_cons.mp (hcomplete q hq hqd hle) with heq | hm
        · subst q
          exact (hmod (Nat.mod_eq_zero_of_dvd hqd)).elim
        · exact hm
      simpa [fastSigma, h1, hsize, hmod] using ih n hn hbound hp' hs.2 hc

private theorem checkedSigma {n : ℕ} (hn : 0 < n) (hbound : n < 977206) :
    fastSigma trialPrimes n = sigma 1 n :=
  fastSigma_correct _ _ hn hbound (fun _ => listedPrime) tableSorted
    (fun _ hp _ hle => (primeTable_iff hle).mpr hp)

private def noWitness (m s : ℕ) : Bool :=
  (s * 488602) % (m + 488603) != 0

private def rejectedPrimes : List ℕ := [488601, 488600, 97719, 37583, 5487]

private theorem rejected_not_prime {p : ℕ} (h : p ∈ rejectedPrimes) : ¬p.Prime := by
  have composite (n d : ℕ) (h₂ : 2 ≤ d) (hlt : d < n) (hd : d ∣ n) : ¬n.Prime :=
    fun hp => (Nat.prime_def_lt'.mp hp).2 d h₂ hlt hd
  simp [rejectedPrimes] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact composite _ 3 (by decide) (by decide) (by decide)
  · exact composite _ 2 (by decide) (by decide) (by decide)
  · exact composite _ 3 (by decide) (by decide) (by decide)
  · exact composite _ 7 (by decide) (by decide) (by decide)
  · exact composite _ 3 (by decide) (by decide) (by decide)

-- For a large prime factor of multiplicity one, the prospective quotient z
-- determines the prime by a linear equation.
private def checkQuotient (d s z : ℕ) : Bool :=
  let coeff := 2 * s - z * d
  let p := (z * 488603 - 2 * s) / coeff
  if 100 < p ∧ d * p < 977206 ∧ p * coeff + 2 * s = z * 488603 then
    noWitness (d * p) (s * (p + 1)) || rejectedPrimes.contains p
  else true

private def checkLinear (d : ℕ) : Bool :=
  let s := fastSigma trialPrimes d
  scan (checkQuotient d s) 1 (2 * s / d)

private def checkSquare (p : ℕ) : Bool :=
  if 100 < p then
    scan (fun d => noWitness (p ^ 2 * d)
      ((1 + p + p ^ 2) * fastSigma trialPrimes d)) 1 (977205 / (p ^ 2))
  else true

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem verifiedLinear (i : ℕ) (hi : i < 20) :
    scan checkLinear (500 * i + 1) 500 = true := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem verifiedSquare : trialPrimes.all checkSquare = true := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem gcdExceptions (m : ℕ)
    (hm : m = 244300 ∨ m = 488601 ∨ m = 732902 ∨ m = 977203) :
    noWitness m (fastSigma trialPrimes m) = true := by
  rcases hm with rfl | rfl | rfl | rfl <;> decide +kernel

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => 1 + p * geom p e

private theorem geom_eq (p e : ℕ) : geom p e = ∑ j ∈ Finset.range (e + 1), p ^ j := by
  induction e with
  | zero => simp [geom]
  | succ e ih =>
    rw [geom, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Finset.mul_sum, pow_succ', pow_zero]
    ac_rfl

private def sweep (test : ℕ → Bool) (b p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, e =>
      if b * p ^ e < 977206 then test e && sweep test b p fuel (e + 1)
      else true

private theorem sweep_of {test : ℕ → Bool} {b p fuel start : ℕ}
    (h : ∀ e, start ≤ e → e < start + fuel → b * p ^ e < 977206 → test e = true) :
    sweep test b p fuel start = true := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    by_cases hc : b * p ^ start < 977206
    · simp only [sweep, if_pos hc, Bool.and_eq_true]
      exact ⟨h start le_rfl (by omega) hc, ih (fun e hlo hhi hbound =>
        h e (by omega) (by omega) hbound)⟩
    · simp [sweep, hc]

private theorem sweep_sound {test : ℕ → Bool} {b p fuel start : ℕ}
    (hp : 1 ≤ p) (h : sweep test b p fuel start = true)
    {e : ℕ} (hlo : start ≤ e) (hhi : e < start + fuel) (hbound : b * p ^ e < 977206) :
    test e = true := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    have hc : b * p ^ start < 977206 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hlo)).trans_lt hbound
    simp only [sweep, if_pos hc, Bool.and_eq_true] at h
    by_cases he : e = start
    · simpa [he] using h.1
    · exact ih h.2 (by omega) (by omega)

private def checkSmooth : List ℕ → ℕ → ℕ → Bool
  | [], b, s => if b < 977206 then noWitness b s else true
  | p :: ps, b, s =>
      sweep (fun e => checkSmooth ps (b * p ^ e) (s * geom p e)) b p 20 0

private def otherPrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    89, 97]

private def smallPrimes : List ℕ := 2 :: 3 :: otherPrimes

private theorem smallPrimes_eq : smallPrimes = trialPrimes.filter (fun p => p ≤ 100) := by decide

private theorem smallPrimes_listed {p : ℕ} (h : p ∈ smallPrimes) : p.Prime := by
  rw [smallPrimes_eq] at h
  exact listedPrime (List.mem_filter.mp h).1

private theorem smallPrimes_complete {p : ℕ} (hp : p.Prime) (hle : p ≤ 100) :
    p ∈ smallPrimes := by
  rw [smallPrimes_eq]
  exact List.mem_filter.mpr ⟨(primeTable_iff (by omega)).mpr hp, by simpa using hle⟩
set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
private theorem smoothPairs (i j : ℕ) (hi : i < 20) (hj : j < 20) :
    checkSmooth otherPrimes (2 ^ i * 3 ^ j) (geom 2 i * geom 3 j) = true := by
  interval_cases i <;> interval_cases j <;> decide +kernel

private theorem verifiedSmooth : checkSmooth smallPrimes 1 1 = true := by
  change sweep _ 1 2 20 0 = true
  apply sweep_of
  intro i _ hi _
  simp only [one_mul]
  change sweep _ (2 ^ i) 3 20 0 = true
  apply sweep_of
  intro j _ hj _
  exact smoothPairs i j (by omega) (by omega)
private theorem noWitness_sound {m s : ℕ} (h : noWitness m s = true) :
    ¬m + 488603 ∣ s * 488602 := by
  simpa [noWitness, Nat.dvd_iff_mod_eq_zero] using h

private theorem splitSigma {p d : ℕ} (hp : p.Prime) (hpd : ¬p ∣ d) (e : ℕ) :
    sigma 1 (p ^ e * d) = geom p e * sigma 1 d := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    ((hp.coprime_iff_not_dvd.mpr hpd).pow_left e)]
  rw [sigma_one_apply_prime_pow hp, geom_eq]

private theorem smoothSound (ps : List ℕ) (b s n : ℕ) (hb : 0 < b) (hn : 0 < n)
    (hbound : b * n < 977206) (hp : ∀ p ∈ ps, p.Prime)
    (hcomplete : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ ps)
    (hcheck : checkSmooth ps b s = true) :
    noWitness (b * n) (s * sigma 1 n) = true := by
  induction ps generalizing b s n with
  | nil =>
    have hone : n = 1 := by
      by_contra hne
      exact List.not_mem_nil (hcomplete _ (Nat.minFac_prime hne) (Nat.minFac_dvd n))
    subst n
    simpa [checkSmooth, show b < 977206 by simpa using hbound] using hcheck
  | cons p ps ih =>
    have hPr := hp p (by simp)
    have hnBound : n < 977206 := (Nat.le_mul_of_pos_left _ hb).trans_lt hbound
    obtain ⟨e, he, hnot, _⟩ := geom_peel hPr.two_le 20 n hn (by omega)
    let r := (peel p 20 n).1
    have he' : n = p ^ e * r := he
    have hrDvd : r ∣ n := ⟨p ^ e, by simpa [mul_comm] using he'⟩
    have hrPos := Nat.pos_of_dvd_of_pos hrDvd hn
    have heBound : e < 20 := by
      by_contra! h
      have hbig := (Nat.pow_le_pow_left hPr.two_le 20).trans
        (Nat.pow_le_pow_right hPr.one_le h)
      have hle := Nat.le_of_dvd hn (show p ^ e ∣ n from ⟨r, he'⟩)
      omega
    have hmBound : b * p ^ e * r < 977206 := by rwa [Nat.mul_assoc, ← he']
    have hSmall : b * p ^ e < 977206 :=
      (Nat.le_mul_of_pos_right _ hrPos).trans_lt hmBound
    have hc : ∀ q : ℕ, q.Prime → q ∣ r → q ∈ ps := by
      intro q hq hd
      rcases List.mem_cons.mp (hcomplete q hq (hd.trans hrDvd)) with heq | hm
      · subst q
        exact (hnot hd).elim
      · exact hm
    have hnext : checkSmooth ps (b * p ^ e) (s * geom p e) = true :=
      sweep_sound hPr.one_le hcheck (Nat.zero_le _) (by omega) hSmall
    have hresult := ih (b * p ^ e) (s * geom p e) r (Nat.mul_pos hb (pow_pos hPr.pos _)) hrPos hmBound
      (fun q hq => hp q (List.mem_cons_of_mem p hq)) hc hnext
    rwa [Nat.mul_assoc, Nat.mul_assoc, ← he', ← splitSigma hPr hnot, ← he'] at hresult

private theorem linearImpossible {p d : ℕ} (hp : p.Prime) (hlarge : 100 < p)
    (hd : 0 < d) (hbound : d * p < 977206) (hcop : ¬p ∣ d)
    (hdiv : d * p + 488603 ∣ sigma 1 (d * p) * 488602)
    (hdiv₂ : d * p + 488603 ∣ sigma 1 (d * p) * 2) : False := by
  let s := fastSigma trialPrimes d
  have hdLarge := Nat.mul_le_mul_left d (show 101 ≤ p by omega)
  have hdBound : d ≤ 10000 := by omega
  have hs : s = sigma 1 d := checkedSigma hd (by omega)
  have hsig : sigma 1 (d * p) = s * (p + 1) := by
    rw [Nat.mul_comm d p, ← pow_one p, splitSigma hp hcop, hs]
    simp [geom, Nat.mul_comm, Nat.add_comm]
  obtain ⟨z, hz⟩ := hdiv₂
  rw [hsig] at hz
  have hspos : 0 < s := by rw [hs, sigma_pos_iff]; exact hd
  have hzpos : 0 < z := by
    by_contra! hz0
    have hzero : z = 0 := by omega
    have hpos : 0 < s * (p + 1) * 2 := by positivity
    simp [hzero] at hz
    omega
  have hcoeff : z * d < 2 * s := by
    have ht : (z * d) * (p + 1) < (2 * s) * (p + 1) := calc
      _ = (d * p + d) * z := by ring
      _ < (d * p + 488603) * z := Nat.mul_lt_mul_of_pos_right (by omega) hzpos
      _ = _ := by rw [← hz]; ring
    exact Nat.lt_of_mul_lt_mul_right ht
  have hbalance : p * (2 * s - z * d) + 2 * s = z * 488603 := by
    have ha := Nat.sub_add_cancel hcoeff.le
    have hb : p * (2 * s - z * d) + p * (z * d) = p * (2 * s) := by
      rw [← Nat.mul_add, ha]
    nlinarith only [hz, hb]
  have hcalc : (z * 488603 - 2 * s) / (2 * s - z * d) = p := by
    rw [← hbalance, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
  let i := (d - 1) / 500
  have hi : i < 20 := by dsimp [i]; omega
  have hTest := scan_sound (verifiedLinear i hi) d (by dsimp [i]; omega) (by dsimp [i]; omega)
  change scan (checkQuotient d s) 1 (2 * s / d) = true at hTest
  have hZBound : z ≤ 2 * s / d := (Nat.le_div_iff_mul_le hd).mpr hcoeff.le
  have hZ := scan_sound hTest z (by omega) (by omega)
  change checkQuotient d s z = true at hZ
  have hcond : 100 < p ∧ d * p < 977206 ∧ p * (2 * s - z * d) + 2 * s = z * 488603 :=
    ⟨hlarge, hbound, hbalance⟩
  simp only [checkQuotient, hcalc, if_pos hcond, Bool.or_eq_true] at hZ
  rcases hZ with hno | hrejected
  · apply noWitness_sound hno
    rwa [← hsig]
  · exact rejected_not_prime (by simpa using hrejected) hp

private theorem squareImpossible {p d : ℕ} (hp : p.Prime) (hlarge : 100 < p)
    (hd : 0 < d) (hbound : p ^ 2 * d < 977206)
    (hdiv : p ^ 2 * d + 488603 ∣ sigma 1 (p ^ 2 * d) * 488602) : False := by
  have hp2 : p ^ 2 ≤ p ^ 2 * d := Nat.le_mul_of_pos_right _ hd
  have hpBound : p ≤ 1000 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show 1000 ≤ p by omega) 2
    omega
  have hc : ¬p ∣ d := by
    intro h
    obtain ⟨e, rfl⟩ := h
    have hbig := Nat.pow_le_pow_left (show 101 ≤ p by omega) 3
    have he : 0 < e := by
      by_contra! he
      have : e = 0 := by omega
      simp [this] at hd
    have hh : p ^ 3 ≤ p ^ 2 * (p * e) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ he)
    omega
  have hpCheck := List.all_eq_true.mp verifiedSquare p ((primeTable_iff hpBound).mpr hp)
  simp only [checkSquare, if_pos hlarge] at hpCheck
  have hle : d ≤ 977205 / p ^ 2 := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < p ^ 2)).mpr
    rw [Nat.mul_comm]
    omega
  have hv := scan_sound hpCheck d (by omega) (by omega)
  have hdBound : d < 977206 := (Nat.le_mul_of_pos_left _ (by positivity)).trans_lt hbound
  rw [checkedSigma hd hdBound] at hv
  have hsig : sigma 1 (p ^ 2 * d) = (1 + p + p ^ 2) * sigma 1 d := by
    rw [splitSigma hp hc 2]
    simp only [geom]
    ring
  exact noWitness_sound hv (by rwa [← hsig])

set_option maxRecDepth 3000 in
set_option maxHeartbeats 0 in
theorem counterexample : ∀ m : ℕ, 0 < m → m < 977206 →
    ¬m + 488603 ∣ sigma 1 m * Nat.totient 488603 := by
  intro m hm hbound hdiv
  rw [Nat.totient_prime mainPrime] at hdiv
  change m + 488603 ∣ sigma 1 m * 488602 at hdiv
  by_cases hsmall : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 100
  · have ht := smoothSound smallPrimes 1 1 m (by decide) hm (by simpa)
      (fun _ => smallPrimes_listed) (fun p hp hd => smallPrimes_complete hp (hsmall p hp hd))
      verifiedSmooth
    exact noWitness_sound (by simpa using ht) hdiv
  push Not at hsmall
  obtain ⟨p, hp, hpDvd, hlarge⟩ := hsmall
  by_cases hsq : p ^ 2 ∣ m
  · obtain ⟨d, rfl⟩ := hsq
    have hd : 0 < d := by
      by_contra! hd
      have : d = 0 := by omega
      simp [this] at hm
    exact squareImpossible hp hlarge hd hbound hdiv
  by_cases H : 244301 ∣ m + 488603
  · obtain ⟨j, hj⟩ := H
    have hchecks : m = 244300 ∨ m = 488601 ∨ m = 732902 ∨ m = 977203 := by omega
    have ht := gcdExceptions m hchecks
    rw [checkedSigma hm hbound] at ht
    exact noWitness_sound ht hdiv
  · have hrel := (divisorPrime.coprime_iff_not_dvd.mpr H).symm
    have hdiv₂ : m + 488603 ∣ sigma 1 m * 2 := by
      apply hrel.dvd_of_dvd_mul_right
      convert hdiv using 1
      ring
    obtain ⟨d, rfl⟩ := hpDvd
    rw [Nat.mul_comm p d] at hbound hdiv hdiv₂
    have hd : 0 < d := by
      by_contra! hd
      have : d = 0 := by omega
      simp [this] at hm
    have hcop : ¬p ∣ d := by
      rintro ⟨e, rfl⟩
      apply hsq
      exact ⟨e, by ring⟩
    exact linearImpossible hp hlarge hd hbound hcop hdiv hdiv₂

end OMA.P_oeis_a248030

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a248030.main) := by
  intro h
  obtain ⟨m, hm, hbound, hdiv⟩ := h 488603 (by decide)
  exact OMA.P_oeis_a248030.counterexample m hm hbound hdiv
