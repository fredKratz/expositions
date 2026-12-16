import OMAStatements.S_oeis_a395103
import Mathlib


namespace A395103Proof

def appendList (a : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) a

def HasBlocks (b digits len : ℕ) : Prop :=
  ∃ ps : List ℕ, ps.length = len ∧ (∀ p ∈ ps, p.Prime) ∧
    ∀ a, appendList a ps = a * 10^digits + b

theorem hasBlocks_append {b d k c e l : ℕ} (hb : HasBlocks b d k) (hc : HasBlocks c e l) :
    HasBlocks (b * 10^e+c) (d+e) (k+l) := by
  obtain ⟨ps, hp, hprim, hps⟩ := hb
  obtain ⟨qs, hq, hqrim, hqs⟩ := hc
  refine ⟨ps++qs, by simp [hp,hq], ?_, ?_⟩
  · intro p h
    exact (List.mem_append.mp h).elim (hprim p) (hqrim p)
  · intro a
    change (ps++qs).foldl _ a = _
    rw [List.foldl_append]
    change appendList (appendList a ps) qs = _
    rw [hqs, hps, pow_add]
    ring

theorem hasBlocks_empty : HasBlocks 0 0 0 := by
  exact ⟨[], rfl, by simp, by simp [appendList]⟩

end A395103Proof

namespace A395103Proof

def middleValue : ℕ → ℕ
  | 0 => 0
  | n + 1 => middleValue n * 10 ^ 16 + 5357337322372573

theorem append_lt {a b u v : ℕ} (ha : a < u) (hb : b < v) : a * v + b < u * v := by
  calc a * v + b < a * v + v := Nat.add_lt_add_left hb _
       _ = (a + 1) * v := by ring
       _ ≤ u * v := Nat.mul_le_mul_right _ ha

theorem middle_lt (h : ℕ) : middleValue h < 10 ^ (16 * h) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [middleValue, Nat.mul_succ, pow_add]
    exact append_lt ih (by norm_num)

theorem heading_odd (p h : ℕ) (hh : 0 < h) :
    Odd (p * 10 ^ (16 * h) + middleValue h) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [middleValue, Nat.mul_succ, pow_add]
  refine ⟨(p * 10 ^ (16 * i) + middleValue i) * 5000000000000000 + 2678668661186286, ?_⟩
  ring

theorem middle_blocks
    (hw : ∀ i : ℕ, 1 ≤ i → i ≤ 16 → HasBlocks 5357337322372573 16 i)
    (h i : ℕ) (hl : h ≤ i) (hu : i ≤ 16 * h) : HasBlocks (middleValue h) (16 * h) i := by
  induction h generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact hasBlocks_empty
  | succ h ih =>
    obtain ⟨j, l, hj, hj', hl', hl'', heq⟩ :
        ∃ j l : ℕ, h ≤ j ∧ j ≤ 16 * h ∧ 1 ≤ l ∧ l ≤ 16 ∧ i = j + l := by
      by_cases hb : i ≤ h + 16
      · exact ⟨h, i-h, le_rfl, by omega, by omega, by omega, by omega⟩
      · exact ⟨i-16, 16, by omega, by omega, by decide, le_rfl, by omega⟩
    rw [heq, Nat.mul_succ, middleValue]
    exact hasBlocks_append (ih j hj hj') (hw l hl' hl'')

end A395103Proof

namespace A395103Proof

/-- Certify the residue of a power without constructing its unreduced value. -/
private theorem wordPowBits (m a n : ℕ) :
    ((n.bits.foldr (fun b r => (if b then r*r*a else r*r) % m) 1 : ℕ) : ZMod m)
      = (a : ZMod m)^n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private theorem wordLucas (p a : ℕ) (qs : List ℕ)
    (hf : qs.prod = p-1) (hq : ∀ q ∈ qs, q.Prime)
    (hw : let v (n : ℕ) := n.bits.foldr (fun b r => (if b then r*r*a else r*r) % p) 1
          v (p-1) = 1 ∧ qs.all (fun q => decide ((v ((p-1)/q) : ZMod p) ≠ 1)) = true) :
    p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b r => (if b then r*r*a else r*r) % p) 1
  change v (p-1) = 1 ∧ qs.all (fun q => decide ((v ((p-1)/q) : ZMod p) ≠ 1)) = true at hw
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p)^n := wordPowBits p a n
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hw.1, Nat.cast_one]
  · intro q hp hd
    have hm : q ∈ qs := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
      (fun r hr => Nat.prime_iff.mp (hq r hr)) (hf.symm ▸ hd)
    have h := of_decide_eq_true (List.all_eq_true.mp hw.2 q hm)
    rwa [hpow] at h

private theorem wordPrime237257 : Nat.Prime 237257 := by
  apply wordLucas 237257 3 [2, 2, 2, 47, 631]
  · decide
  · decide +kernel
  · decide +kernel

private theorem wordPrime3573373 : Nat.Prime 3573373 := by
  apply wordLucas 3573373 5 [2, 2, 3, 11, 11, 23, 107]
  · decide
  · decide +kernel
  · decide +kernel

private theorem wordPrime40854029 : Nat.Prime 40854029 := by
  apply wordLucas 40854029 2 [2, 2, 19, 281, 1913]
  · decide
  · decide +kernel
  · decide +kernel

private theorem wordPrime241321501 : Nat.Prime 241321501 := by
  apply wordLucas 241321501 10 [2, 2, 3, 3, 5, 5, 5, 7, 47, 163]
  · decide
  · decide +kernel
  · decide +kernel

private theorem wordPrime581172091 : Nat.Prime 581172091 := by
  apply wordLucas 581172091 11 [2, 3, 5, 43, 257, 1753]
  · decide
  · decide +kernel
  · decide +kernel

private theorem wordPrime53573373223 : Nat.Prime 53573373223 := by
  apply wordLucas 53573373223 3 [2, 3, 37, 241321501]
  · decide
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact wordPrime241321501 | norm_num
  · decide +kernel

private theorem wordPrime57337322372573 : Nat.Prime 57337322372573 := by
  apply wordLucas 57337322372573 2 [2, 2, 11, 167, 191, 40854029]
  · decide
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact wordPrime40854029 | norm_num
  · decide +kernel

private theorem wordPrime446444776864381 : Nat.Prime 446444776864381 := by
  apply wordLucas 446444776864381 6 [2, 2, 3, 5, 7, 31, 59, 581172091]
  · decide
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact wordPrime581172091 | norm_num
  · decide +kernel

private theorem wordPrime5357337322372573 : Nat.Prime 5357337322372573 := by
  apply wordLucas 5357337322372573 2 [2, 2, 3, 446444776864381]
  · decide
  · intro q h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact wordPrime446444776864381 | norm_num
  · decide +kernel

private def wordPrimes : List ℕ := [2, 3, 5, 7, 23, 37, 53, 73, 223, 257, 373, 2237, 237257, 3573373, 53573373223, 57337322372573, 5357337322372573]

private theorem wordPrimes_prime : ∀ p ∈ wordPrimes, Nat.Prime p := by
  intro p h
  simp only [wordPrimes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | exact wordPrime237257
    | exact wordPrime3573373
    | exact wordPrime53573373223
    | exact wordPrime57337322372573
    | exact wordPrime5357337322372573
    | norm_num

private theorem wordAffine (a : ℕ) (ps : List ℕ) :
    appendList a ps = a * (ps.map (fun p => 10^(Nat.digits 10 p).length)).prod + appendList 0 ps := by
  induction ps generalizing a with
  | nil => simp [appendList]
  | cons p ps ih =>
    change appendList (a * 10 ^ (Nat.digits 10 p).length + p) ps =
      a * (10 ^ (Nat.digits 10 p).length *
        (ps.map (fun q => 10^(Nat.digits 10 q).length)).prod) +
        appendList (0 * 10 ^ (Nat.digits 10 p).length + p) ps
    rw [ih (a * _ + p), ih (0 * _ + p)]
    ring

private theorem wordWitness (ps : List ℕ) (b d k : ℕ)
    (h : ps.length = k ∧ ps.all (fun p => decide (p ∈ wordPrimes)) = true ∧
      (ps.map (fun p => 10^(Nat.digits 10 p).length)).prod = (10:ℕ)^d ∧
      appendList 0 ps = b) : HasBlocks b d k := by
  refine ⟨ps, h.1, ?_, ?_⟩
  · intro p hp
    exact wordPrimes_prime p (of_decide_eq_true (List.all_eq_true.mp h.2.1 p hp))
  · intro a
    rw [wordAffine a ps, h.2.2.1, h.2.2.2]

-- Strip an allowed prime suffix and recursively split the remaining digits.
private def splitWord : ℕ → ℕ → Option (List ℕ)
  | 0, n => if n = 0 then some [] else none
  | k + 1, n =>
    wordPrimes.findSome? fun p =>
      let radix := 10 ^ (Nat.digits 10 p).length
      if n % radix = p then (splitWord k (n / radix)).map (· ++ [p]) else none

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem word_flexible {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 16) :
    HasBlocks 5357337322372573 16 k := by
  have checked : ∀ j : Fin 16,
      let ps := (splitWord (j.val + 1) 5357337322372573).getD []
      ps.length = j.val + 1 ∧ ps.all (fun p => decide (p ∈ wordPrimes)) = true ∧
        (ps.map (fun p => 10^(Nat.digits 10 p).length)).prod = (10:ℕ)^16 ∧
        appendList 0 ps = 5357337322372573 := by decide +kernel
  have h := checked ⟨k - 1, by omega⟩
  simpa only [Nat.sub_add_cancel hk] using
    wordWitness _ 5357337322372573 16 (k - 1 + 1) h

end A395103Proof

namespace A395103Proof

private def choices : List ℕ := [222, 223, 225, 227, 527, 532]
private def avoid : List ℕ := [3, 7, 11, 13]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem covers : ∀ i : Fin 3003,
    choices.any (fun p => avoid.all (fun q => decide (¬ q ∣ p + i.val))) = true := by
  have ok : (List.range 3003).all (fun i =>
      choices.any (fun p => avoid.all (fun q => decide (¬ q ∣ p+i)))) = true := by
    decide +kernel
  intro i
  exact List.all_eq_true.mp ok _ (List.mem_range.mpr i.isLt)

theorem prefix_avoids (s t : ℕ) :
    ∃ p ∈ ([222,223,225,227,527,532] : List ℕ),
      ∀ q ∈ ([3,7,11,13] : List ℕ), ¬ q ∣ (p * 10^s + t) := by
  let i : Fin 3003 := ⟨(t * 901^s) % 3003, Nat.mod_lt _ (by decide)⟩
  obtain ⟨p, hp, hgood⟩ := List.any_eq_true.mp (covers i)
  refine ⟨p, hp, ?_⟩
  intro q hq hbad
  have hqa : q ∈ avoid := hq
  have hnd : ¬ q ∣ p+i.val := of_decide_eq_true (List.all_eq_true.mp hgood q hqa)
  apply hnd
  have hqM : q ∣ 3003 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  have hI : (10*901 : ℕ) ≡ 1 [MOD 3003] := by decide
  have hpow : 10^s * 901^s ≡ 1 [MOD 3003] := by
    rw [← mul_pow]
    simpa only [one_pow] using hI.pow s
  have hcong : (p*10^s + t)*901^s ≡ p+i.val [MOD 3003] := by
    calc
      (p*10^s + t)*901^s = p*(10^s*901^s) + t*901^s := by ring
      _ ≡ p*1 + i.val [MOD 3003] :=
        ((Nat.ModEq.refl p).mul hpow).add (Nat.mod_modEq (t*901^s) 3003).symm
      _ = p+i.val := by simp
  exact (hcong.dvd_iff hqM).mp (dvd_mul_of_dvd_left hbad _)

theorem prefix_hasBlocks {p : ℕ} (hp : p ∈ ([222,223,225,227,527,532] : List ℕ)) :
    HasBlocks p 3 3 := by
  have checked : ∀ q ∈ choices,
      let ps := (Nat.digits 10 q).reverse
      ps.length = 3 ∧ ps.all (fun p => decide (p ∈ wordPrimes)) = true ∧
        (ps.map (fun p => 10^(Nat.digits 10 p).length)).prod = (10:ℕ)^3 ∧
        appendList 0 ps = q := by decide +kernel
  exact wordWitness _ p 3 3 (checked p hp)

end A395103Proof

namespace A395103Proof

private def suffixPrime (t : ℕ) : ℕ :=
  (#[179, 281, 127, 101, 107, 113, 151, 157, 131, 137, 239, 149, 251, 193, 103, 109] : Array ℕ).getD (t % 16) 0

set_option maxRecDepth 3000 in
private theorem suffixPrime_table : ∀ i : Fin 16,
    let p := suffixPrime i.val
    p.Prime ∧ (Nat.digits 10 p).length = 3 ∧ (10*p+2 < 10000) ∧
      4 ∣ 10*p+2 ∧ 64 ∣ 10*p+2 + 4*i.val := by decide +kernel

private theorem suffixShift (m : ℕ) : ∃ z : ℕ, 5^(4*m) = 16*z+1 := by
  induction m with
  | zero => exact ⟨0, by decide⟩
  | succ m ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨625*z+39, ?_⟩
    rw [Nat.mul_succ, pow_add, hz]
    ring

theorem suffix_exists (m : ℕ) :
    ∃ b : ℕ, b < 10^(4*m) ∧ 2^(4*m+2) ∣ b ∧
      (0 < m → b % 5 = 2) ∧ HasBlocks b (4*m) (2*m) := by
  induction m with
  | zero =>
    exact ⟨0, by decide, dvd_zero _, by simp, hasBlocks_empty⟩
  | succ m ih =>
    obtain ⟨b, hb, ⟨t, ht⟩, hend, ps, hl, hp, ha⟩ := ih
    let i : Fin 16 := ⟨t%16, Nat.mod_lt _ (by decide)⟩
    let p := suffixPrime i.val
    obtain ⟨hpp, hd, hsize, ⟨q,hq⟩, ⟨v,hv⟩⟩ := suffixPrime_table i
    change Nat.Prime p at hpp
    change (Nat.digits 10 p).length = 3 at hd
    change 10*p+2 < 10000 at hsize
    change 10*p+2 = 4*q at hq
    change 10*p+2+4*(t%16) = 64*v at hv
    let B := (10*p+2)*10^(4*m) + b
    refine ⟨B, ?_, ?_, ?_, p::2::ps, ?_, ?_, ?_⟩
    · change (10*p+2)*10^(4*m) + b < 10^(4*(m+1))
      rw [Nat.mul_succ, pow_add]
      calc
        _ < (10*p+2)*10^(4*m) + 10^(4*m) := Nat.add_lt_add_left hb _
        _ = (10*p+2+1)*10^(4*m) := by ring
        _ ≤ 10000*10^(4*m) := Nat.mul_le_mul_right _ hsize
        _ = _ := by ring
    · obtain ⟨z,hz⟩ := suffixShift m
      refine ⟨q*z + v + t/16, ?_⟩
      change (10*p+2)*10^(4*m) + b = 2^(4*(m+1)+2) * _
      have ht' : t = t%16 + 16*(t/16) := (Nat.mod_add_div _ _).symm
      have hten : (10:ℕ)^(4*m) = 2^(4*m) * 5^(4*m) := by rw [← mul_pow]; norm_num
      rw [hten,hz,ht,pow_add (2:ℕ) (4*m) 2, Nat.mul_succ 4 m,
        pow_add (2:ℕ) (4*m+4) 2, pow_add (2:ℕ) (4*m) 4]
      have hv' : (10*p+2) + 4*t = 64*(v+t/16) := by omega
      calc
        _ = 2^(4*m)*((10*p+2)*16*z + ((10*p+2)+4*t)) := by ring
        _ = _ := by rw [hv',hq]; ring
    · intro _
      cases m with
      | zero =>
        have hzero : b = 0 := by simpa using hb
        change ((10*p+2) * 10^(4*0) + b)%5 = 2
        simp only [Nat.mul_zero, pow_zero, Nat.mul_one, hzero, Nat.add_zero]
        omega
      | succ m =>
        have hlast := hend (by omega)
        have hz : (10:ℕ)^(4*(m+1)) % 5 = 0 := by
          rw [Nat.mul_succ, pow_add, Nat.mul_mod]
          norm_num
        change ((10*p+2) * 10^(4*(m+1)) + b)%5 = 2
        rw [Nat.add_mod, Nat.mul_mod, hz, hlast]
        simp
    · simp [hl, Nat.mul_succ]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact hpp
      · decide
      · exact hp x hx
    · intro a
      have htwo : (Nat.digits 10 2).length = 1 := by decide
      change appendList ((a * 10^(Nat.digits 10 p).length + p) *
        10^(Nat.digits 10 2).length + 2) ps = a * 10^(4*(m+1)) + B
      rw [ha, hd, htwo, Nat.mul_succ, pow_add]
      dsimp [B]
      ring

end A395103Proof

namespace A395103Proof

private lemma power_comparison (m : ℕ) (hm : 5 ≤ m) :
    10 ^ (36 * m - 45) < 2 ^ (4 * m) * 17 ^ (30 * m - 44) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h₁ : 36 * (m+1) - 45 = (36*m - 45) + 36 := by omega
    have h₂ : 4 * (m+1) = 4*m + 4 := by omega
    have h₃ : 30 * (m+1) - 44 = (30*m - 44) + 30 := by omega
    rw [h₁, h₂, h₃, pow_add, pow_add, pow_add]
    calc
      10 ^ (36*m - 45) * 10^36
          < (2^(4*m) * 17^(30*m-44)) * 10^36 :=
            Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ (2^(4*m) * 17^(30*m-44)) * (2^4 * 17^30) :=
            Nat.mul_le_mul_left _ (by decide)
      _ = _ := by ac_rfl

private lemma length_power_le_prod (l : List ℕ) (h : ∀ p ∈ l, 17 ≤ p) :
    17 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, pow_succ, List.prod_cons, Nat.mul_comm a]
    exact Nat.mul_le_mul (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))
      (h a (List.mem_cons_self ..))

lemma omega_bounds (m N q : ℕ) (hm : 5 ≤ m) (hN : N = 2^(4*m)*q)
    (hq : 0 < q) (hsmall : ∀ p : ℕ, p.Prime → p ∣ q → 17 ≤ p)
    (hbound : N < 10^(36*m-45)) :
    4*m ≤ N.primeFactorsList.length ∧ N.primeFactorsList.length ≤ 34*m-45 := by
  have hlen : N.primeFactorsList.length = 4*m + q.primeFactorsList.length := by
    rw [hN, (Nat.perm_primeFactorsList_mul (by positivity : (2:ℕ)^(4*m) ≠ 0)
      hq.ne').length_eq, List.length_append, Nat.prime_two.primeFactorsList_pow,
      List.length_replicate]
  have hqprod : 17 ^ q.primeFactorsList.length ≤ q := by
    simpa only [Nat.prod_primeFactorsList hq.ne'] using
      (length_power_le_prod q.primeFactorsList fun p hp =>
        hsmall p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
  have hqsize : q < 17^(30*m-44) := by
    have h := hbound.trans (power_comparison m hm)
    rw [hN] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hqcount : q.primeFactorsList.length < 30*m-44 := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 17) hn
    exact (not_le_of_gt hqsize) (hpow.trans hqprod)
  omega

end A395103Proof

namespace A395103Proof

theorem first_primes {p : ℕ} (hp : p.Prime) (hlt : p < 17) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  interval_cases p <;> norm_num at *

theorem division_witness (H b m : ℕ) (ho : Odd H) (hb : 2 ^ (4 * m + 2) ∣ b) :
    ∃ q : ℕ, H * 10 ^ (4 * m) + b = 2 ^ (4 * m) * q ∧ Odd q := by
  obtain ⟨c, hc⟩ := hb
  refine ⟨H * 5 ^ (4 * m) + 4 * c, ?_, ?_⟩
  · rw [hc, pow_add, show (10:ℕ) = 2 * 5 by decide, mul_pow]
    ring
  · obtain ⟨v,hv⟩ := ho.mul (show Odd ((5:ℕ) ^ (4 * m)) from (by decide : Odd (5:ℕ)).pow)
    refine ⟨v + 2 * c, ?_⟩
    omega

theorem construct
    (hsuf : ∀ m : ℕ, ∃ b, b < 10 ^ (4 * m) ∧ 2 ^ (4 * m + 2) ∣ b ∧ (0 < m → b%5 = 2) ∧
      HasBlocks b (4 * m) (2 * m))
    (hword : ∀ i : ℕ, 1 ≤ i → i ≤ 16 → HasBlocks 5357337322372573 16 i)
    (hpre : ∀ s t : ℕ, ∃ p ∈ ([222,223,225,227,527,532] : List ℕ),
      ∀ q ∈ ([3,7,11,13] : List ℕ), ¬ q ∣ (p * 10 ^ s + t))
    (hpb : ∀ p ∈ ([222,223,225,227,527,532] : List ℕ), HasBlocks p 3 3)
    (hcount : ∀ m N q : ℕ, 5 ≤ m → N = 2 ^ (4 * m) * q → 0 < q →
      (∀ p : ℕ, p.Prime → p ∣ q → 17 ≤ p) → N < 10 ^ (36 * m-45) →
      4 * m ≤ N.primeFactorsList.length ∧ N.primeFactorsList.length ≤ 34 * m-45)
    (m : ℕ) (hm : 5 ≤ m) :
    ∃ N : ℕ, m < N ∧ 1 < N.primeFactorsList.length ∧
      HasBlocks N (36 * m-45) N.primeFactorsList.length := by
  let h := 2 * m-3
  have hh : 0 < h := by dsimp [h]; omega
  obtain ⟨b, hbl, hpow, hlast, hbs⟩ := hsuf m
  let s := 16 * h + 4 * m
  let t := middleValue h * 10 ^ (4 * m) + b
  obtain ⟨p, hp, havoids⟩ := hpre s t
  have hprefix : 0 < p ∧ p < 1000 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  let H := p * 10 ^ (16 * h) + middleValue h
  let N := H * 10 ^ (4 * m) + b
  have hrepr : N = p * 10 ^ s + t := by dsimp [N,H,s,t]; rw [pow_add]; ring
  have hs : 3 + s = 36 * m-45 := by dsimp [s,h]; omega
  have htl : t < 10 ^ s := by
    dsimp [s,t]; rw [pow_add]; exact append_lt (middle_lt h) hbl
  have hub : N < 10 ^ (36 * m-45) := by
    rw [hrepr, ←hs, pow_add (10:ℕ) 3 s]
    exact append_lt hprefix.2 htl
  have hgt : m < N := by
    have hm' : m ≤ s := by dsimp [s,h]; omega
    have hu : s < 10 ^ s := Nat.lt_pow_self (by decide)
    have hpN : 10 ^ s ≤ p * 10 ^ s := by
      simpa using Nat.mul_le_mul_right (10 ^ s) hprefix.1
    omega
  obtain ⟨q,hnq,ho⟩ := division_witness H b m (heading_odd p h hh) hpow
  change N = 2 ^ (4 * m) * q at hnq
  have hq : 0 < q := by obtain ⟨v,hv⟩ := ho; omega
  have h5 : ¬ 5 ∣ N := by
    have hm' : 4 * m ≠ 0 := by omega
    have hd : 5 ∣ (10:ℕ) ^ (4 * m) := dvd_pow (by decide) hm'
    have hz : (H * 10 ^ (4 * m))%5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd H)
    have hNmod : N%5 = 2 := by
      dsimp [N]; rw [Nat.add_mod,hz,hlast (by omega)]
    intro h5
    have := Nat.mod_eq_zero_of_dvd h5
    omega
  have hsmall : ∀ r : ℕ, r.Prime → r ∣ q → 17 ≤ r := by
    intro r hr hd
    by_contra! hlt
    have hN : r ∣ N := by rw [hnq]; exact dvd_mul_of_dvd_right hd _
    rcases first_primes hr hlt with hr|hr|hr|hr|hr|hr
    · subst r
      obtain ⟨a,ha⟩ := ho
      omega
    · subst r; exact havoids 3 (by decide) (hrepr ▸ hN)
    · subst r; exact h5 hN
    · subst r; exact havoids 7 (by decide) (hrepr ▸ hN)
    · subst r; exact havoids 11 (by decide) (hrepr ▸ hN)
    · subst r; exact havoids 13 (by decide) (hrepr ▸ hN)
  obtain ⟨hl,hu⟩ := hcount m N q hm hnq hq hsmall hub
  let i := N.primeFactorsList.length-3-2 * m
  have hil : h ≤ i := by dsimp [i,h]; omega
  have hiu : i ≤ 16 * h := by dsimp [i,h]; omega
  have hi : 3 + i + 2 * m = N.primeFactorsList.length := by dsimp [i]; omega
  refine ⟨N,hgt,by omega,?_⟩
  have hb := hasBlocks_append (hasBlocks_append (hpb p hp) (middle_blocks hword h i hil hiu)) hbs
  have hdigits : 3 + 16 * h + 4 * m = 36 * m-45 := by dsimp [h]; omega
  rw [hdigits,hi] at hb
  exact hb

end A395103Proof

namespace A395103Proof

private theorem unbounded_blocks_infinite
    (hw : ∀ m : ℕ, 5 ≤ m → ∃ N : ℕ, m < N ∧ 1 < N.primeFactorsList.length ∧
      HasBlocks N (36*m-45) N.primeFactorsList.length) :
    {n : ℕ | ∃ ps : List ℕ, 1 < ps.length ∧ ps.length = n.primeFactorsList.length ∧
      (∀ p ∈ ps, p.Prime) ∧ n = OMA.S_oeis_a395103.concatPrimes ps}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨N, hN, hlen, ps, hps, hp, happ⟩ := hw (B+5) (by omega)
  refine ⟨N, ⟨ps, by omega, hps, hp, ?_⟩, by omega⟩
  change N = appendList 0 ps
  simpa only [Nat.zero_mul, Nat.zero_add] using (happ 0).symm

end A395103Proof

open A395103Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a395103.main :=
  unbounded_blocks_infinite
    (construct suffix_exists (fun _ => word_flexible) prefix_avoids
      (fun _ => prefix_hasBlocks) omega_bounds)
