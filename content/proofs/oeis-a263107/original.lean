import OMAStatements.S_oeis_a263107
import Mathlib


/-!
The witness is 4451211. The table certifies the prime counts at both sets of
sample points by sieving consecutive intervals. A bit marks a composite
number, with 0 and 1 marked separately. Population counts are computed
by adding adjacent bit fields and then summing the packed 32-bit fields.

The certified lists are monotone. The scan starts at the least count in
the first list and the greatest count in the second. Each strict comparison
discards one entire row or column of possible sums. Both last counts
exceed the witness, so monotonicity also covers the unbounded index tails.
-/
namespace OMA.P_oeis_a263107

private def rep (p count : ℕ) : ℕ :=
  ((1 <<< (p * count)) - 1) / ((1 <<< p) - 1)

private theorem rep_sum {p : ℕ} (hp : 0 < p) (n : ℕ) :
    rep p n = ∑ i ∈ Finset.range n, (2 ^ p : ℕ) ^ i := by
  have hp' : 2 ≤ (2 : ℕ) ^ p := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ p by omega)
  rw [Nat.geomSum_eq hp', rep, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_mul]

private theorem rep_succ {p : ℕ} (hp : 0 < p) (n : ℕ) :
    rep p (n + 1) = 2 ^ p * rep p n + 1 := by
  rw [rep_sum hp, rep_sum hp, Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ', add_comm]

private theorem rep_bit {p : ℕ} (hp : 0 < p) (n i : ℕ) :
    (rep p n).testBit i = true ↔ ∃ j < n, i = p * j := by
  induction n generalizing i with
  | zero => simp [rep]
  | succ n ih =>
    have htwo : 1 < (2 : ℕ) ^ p := by
      simpa using Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hp
    rw [rep_succ hp, Nat.testBit_two_pow_mul_add _ htwo]
    by_cases hi : i < p
    · rw [if_pos hi, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · intro h
        exact ⟨0, by omega, by simp [h]⟩
      · rintro ⟨j, _, hj⟩
        by_contra h
        have hj1 : 1 ≤ j := by
          by_contra! hz
          have : j = 0 := by omega
          simp [this, h] at hj
        have := Nat.mul_le_mul_left p hj1
        omega
    · rw [if_neg hi, ih]
      constructor
      · rintro ⟨j, hj, he⟩
        exact ⟨j + 1, by omega, by rw [Nat.mul_succ]; omega⟩
      · rintro ⟨j, hj, he⟩
        cases j with
        | zero => simp at he; omega
        | succ j =>
          rw [Nat.mul_succ] at he
          exact ⟨j, by omega, by omega⟩

private def mask (lo len p : ℕ) : ℕ :=
  let first := max lo (p ^ 2)
  let start := p * ((first + p - 1) / p)
  let off := start - lo
  if off < len then rep p ((len - 1 - off) / p + 1) <<< off else 0

private theorem mask_bit {lo len p i : ℕ} (hp : 0 < p) (hi : i < len) :
    (mask lo len p).testBit i = true ↔ p ^ 2 ≤ lo + i ∧ p ∣ lo + i := by
  let first := max lo (p ^ 2)
  let q := (first + p - 1) / p
  let off := p * q - lo
  have first_le : first ≤ p * q := by
    have h := Nat.mod_add_div (first + p - 1) p
    have hm := Nat.mod_lt (first + p - 1) hp
    change (first + p - 1) % p + p * q = first + p - 1 at h
    omega
  have lo_le : lo ≤ p * q := (le_max_left _ _).trans first_le
  have psq_le : p ^ 2 ≤ p * q := (le_max_right _ _).trans first_le
  have off_eq : p * q = lo + off := by dsimp [off]; omega
  have off_le {r : ℕ} (h : first ≤ p * r) : off ≤ p * r - lo := by
    have hq : q ≤ r := by
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [Nat.mul_comm (r + 1), Nat.mul_succ]
      omega
    have := Nat.mul_le_mul_left p hq
    dsimp [off]
    omega
  have fromRight (h : p ^ 2 ≤ lo + i ∧ p ∣ lo + i) : off ≤ i := by
    obtain ⟨r, hr⟩ := h.2
    have hf : first ≤ p * r := max_le (by omega) (by omega)
    have := off_le hf
    omega
  change (if off < len then rep p ((len - 1 - off) / p + 1) <<< off else 0).testBit i = true ↔ _
  by_cases hlen : off < len
  · rw [if_pos hlen, Nat.testBit_shiftLeft]
    by_cases hio : i < off
    · simp [hio, show ¬ (p ^ 2 ≤ lo + i ∧ p ∣ lo + i) from fun h => (not_le_of_gt hio) (fromRight h)]
    · simp only [show i ≥ off by omega, decide_true, Bool.true_and, rep_bit hp]
      constructor
      · rintro ⟨j, _, hj⟩
        refine ⟨by omega, ⟨q + j, ?_⟩⟩
        rw [Nat.mul_add]
        omega
      · rintro h
        have hoi := fromRight h
        obtain ⟨r, hr⟩ := h.2
        have hqr : q ≤ r := by
          by_contra! hc
          have hm := Nat.mul_lt_mul_of_pos_left hc hp
          omega
        let j := r - q
        have hj₁ : p * r = p * q + p * j := by
          rw [← Nat.mul_add]
          congr 1
          dsimp [j]
          omega
        refine ⟨j, ?_, by omega⟩
        apply Nat.lt_succ_iff.mpr
        apply (Nat.le_div_iff_mul_le hp).mpr
        rw [Nat.mul_comm]
        omega
  · simp [hlen, show ¬ (p ^ 2 ≤ lo + i ∧ p ∣ lo + i) from fun h => hlen ((fromRight h).trans_lt hi)]

private def sieve (lo len : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun bits p => bits ||| mask lo len p)
    (if lo = 0 then 3 else if lo = 1 then 1 else 0)

private theorem fold_mask_bit {lo len i : ℕ} (ps : List ℕ) (bits : ℕ) :
    (ps.foldl (fun bits p => bits ||| mask lo len p) bits).testBit i = true ↔
      bits.testBit i = true ∨ ∃ p ∈ ps, (mask lo len p).testBit i = true := by
  induction ps generalizing bits with
  | nil => simp
  | cons p ps ih => simp [ih, or_assoc]

private theorem init_bit (lo i : ℕ) :
    (if lo = 0 then 3 else if lo = 1 then 1 else 0 : ℕ).testBit i = true ↔ lo + i < 2 := by
  have h3 : (3 : ℕ) = 2 ^ 2 - 1 := by decide
  rcases eq_or_ne lo 0 with rfl | h0
  · rw [if_pos (show (0 : ℕ) = 0 from rfl), Nat.zero_add]
    rw [h3, Nat.testBit_two_pow_sub_one]
    simp
  · rcases eq_or_ne lo 1 with rfl | h1
    · simp [Nat.testBit_one_eq_true_iff_self_eq_zero]
    · simp [h0, h1, show ¬ lo + i < 2 by omega]

private theorem sieve_bit {lo len i : ℕ} (ps : List ℕ) (hi : i < len)
    {limit : ℕ} (prime_mem : ∀ p, p ∈ ps ↔ p < limit ∧ p.Prime) (hbound : lo + len ≤ limit ^ 2) :
    (sieve lo len ps).testBit i = true ↔ ¬ (lo + i).Prime := by
  rw [sieve, fold_mask_bit, init_bit]
  constructor
  · rintro (hsmall | ⟨p, hm, hbit⟩)
    · exact fun h => (not_le_of_gt hsmall) h.two_le
    · have hp := ((prime_mem p).mp hm).2
      obtain ⟨hlt, hd⟩ := (mask_bit hp.pos hi).mp hbit
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq hp h).mp hd
      have hp2 := hp.two_le
      have hh := Nat.mul_le_mul_left p hp2
      rw [← he, pow_two] at hlt
      omega
  · intro hn
    by_cases hs : lo + i < 2
    · exact Or.inl hs
    · let p := (lo + i).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hsq : p ^ 2 ≤ lo + i := Nat.minFac_sq_le_self (by omega) hn
      have hlim : p < limit := by
        by_contra! h
        have := Nat.pow_le_pow_left h 2
        omega
      exact Or.inr ⟨p, (prime_mem p).mpr ⟨hlim, hp⟩,
        (mask_bit hp.pos hi).mpr ⟨hsq, Nat.minFac_dvd _⟩⟩

private def packed (words m : ℕ) : ℕ := rep 32 words * m

private theorem packed_succ (words m : ℕ) :
    packed (words + 1) m = 2 ^ 32 * packed words m + m := by
  simp only [packed, rep_succ (by decide : 0 < 32), add_mul, one_mul, mul_assoc]

private theorem packed_one (m : ℕ) : packed 1 m = m := by
  rw [show 1 = 0 + 1 by rfl, packed_succ]
  simp [packed, rep]

private def masked (w mask x : ℕ) : ℕ :=
  (x &&& mask) + ((x >>> w) &&& mask)

private theorem masked_le (w m x : ℕ) : masked w m x ≤ 2 * m := by
  have h : masked w m x ≤ m + m := Nat.add_le_add Nat.and_le_right Nat.and_le_right
  omega

private def combine (words w m x : ℕ) : ℕ := masked w (packed words m) x

private theorem combine_one (w m x : ℕ) :
    combine 1 w m x = (x &&& m) + ((x >>> w) &&& m) := by
  simp [combine, packed_one, masked]

private theorem combine_one_lt {w m x : ℕ} (hm : 2 * m < 2 ^ 32) :
    combine 1 w m x < 2 ^ 32 := by
  rw [combine_one]
  exact (Nat.add_le_add Nat.and_le_right Nat.and_le_right).trans_lt (by omega)

private theorem and_cat {a b c d k : ℕ} (ha : a < 2 ^ k) (hc : c < 2 ^ k) :
    (2 ^ k * b + a) &&& (2 ^ k * d + c) = 2 ^ k * (b &&& d) + (a &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.and_le_left.trans_lt ha)]
  split <;> simp

private theorem shift_and_cat {a b c d k w : ℕ} (ha : a < 2 ^ k)
    (hc : c < 2 ^ (k - w)) :
    ((2 ^ k * b + a) >>> w) &&& (2 ^ k * d + c) =
       2 ^ k * ((b >>> w) &&& d) + ((a >>> w) &&& c) := by
  have hc' : c < 2 ^ k := hc.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_mul_add _ ha,
    Nat.testBit_two_pow_mul_add _ hc',
    Nat.testBit_two_pow_mul_add _ (Nat.and_le_right.trans_lt hc')]
  by_cases hi : i < k
  · rw [if_pos hi, if_pos hi, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hw : w + i < k
    · rw [if_pos hw]
    · have hzero : c.testBit i = false := Nat.testBit_lt_two_pow
        (hc.trans_le (Nat.pow_le_pow_right (by decide) (show k - w ≤ i by omega)))
      simp [hzero]
  · rw [if_neg hi, if_neg hi, if_neg (show ¬ w + i < k by omega),
      Nat.testBit_and, Nat.testBit_shiftRight, show w + i - k = w + (i-k) by omega]

private theorem masked_cat {k w x y m n : ℕ} (hx : x < 2 ^ k)
    (hm : m < 2 ^ (k - w)) :
    masked w (2 ^ k * n + m) (2 ^ k * y + x) =
      2 ^ k * masked w n y + masked w m x := by
  have hm' : m < 2 ^ k := hm.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  unfold masked
  rw [and_cat hx hm', shift_and_cat hx hm]
  ring

private theorem combine_cat (words w m x y : ℕ) (hx : x < 2 ^ 32)
    (hm : m < 2 ^ (32 - w)) :
    combine (words + 1) w m (2 ^ 32 * y + x) =
      2 ^ 32 * combine words w m y + combine 1 w m x := by
  rw [combine, packed_succ, masked_cat hx hm]
  simp only [combine, packed_one]

private def squash (words x : ℕ) : ℕ :=
  let x := combine words 1 1431655765 x
  let x := combine words 2 858993459 x
  let x := combine words 4 252645135 x
  let x := combine words 8 16711935 x
  combine words 16 65535 x

private theorem squash_cat (words x y : ℕ) (hx : x < 2 ^ 32) :
    squash (words + 1) (2 ^ 32 * y + x) = 2 ^ 32 * squash words y + squash 1 x := by
  unfold squash
  dsimp only
  rw [combine_cat _ _ _ _ _ hx (by decide),
    combine_cat _ _ _ _ _ (combine_one_lt (by decide)) (by decide),
    combine_cat _ _ _ _ _ (combine_one_lt (by decide)) (by decide),
    combine_cat _ _ _ _ _ (combine_one_lt (by decide)) (by decide),
    combine_cat _ _ _ _ _ (combine_one_lt (by decide)) (by decide)]

private def bitCount (n x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (x.testBit i).toNat

private theorem cpop_is_bitCount (n x : ℕ) :
    (BitVec.ofNat n x).cpop.toNat = bitCount n x := by
  rw [BitVec.toNat_cpop]
  have h (j : ℕ) (hj : j ≤ n) :
      (BitVec.ofNat n x).cpopNatRec j 0 = bitCount j x := by
    induction j with
    | zero => simp [bitCount, BitVec.cpopNatRec]
    | succ j ih =>
      rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_add, ih (by omega),
        bitCount, bitCount, Finset.sum_range_succ]
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow,
        decide_eq_true (show j < n by omega), Bool.true_and]
  exact h n le_rfl

private theorem bitCount_split (n m x : ℕ) :
    bitCount (n + m) x = bitCount n (x % 2 ^ n) + bitCount m (x / 2 ^ n) := by
  unfold bitCount
  rw [Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Nat.testBit_div_two_pow, Nat.add_comm]

private theorem bitCount_le (n x : ℕ) : bitCount n x ≤ n := by
  rw [← cpop_is_bitCount]
  exact BitVec.toNat_cpop_le _


private def byteMask (words m : ℕ) : ℕ := rep 8 words * m

private theorem byteMask_succ (words m : ℕ) :
    byteMask (words + 1) m = 2 ^ 8 * byteMask words m + m := by
  simp only [byteMask, rep_succ (by decide : 0 < 8), add_mul, one_mul, mul_assoc]

private theorem byteMask_one (m : ℕ) : byteMask 1 m = m := by
  rw [show 1 = 0 + 1 by rfl, byteMask_succ]
  simp [byteMask, rep]

private def byteStep (words w m x : ℕ) : ℕ := masked w (byteMask words m) x

private theorem byteStep_one_lt {w m x : ℕ} (hm : 2 * m < 256) :
    byteStep 1 w m x < 256 := by
  rw [byteStep, byteMask_one]
  exact (masked_le w m x).trans_lt hm

private theorem byteStep_cat (words w m x y : ℕ) (hx : x < 256)
    (hm : m < 2 ^ (8 - w)) :
    byteStep (words + 1) w m (256 * y + x) =
      256 * byteStep words w m y + byteStep 1 w m x := by
  rw [byteStep, byteMask_succ, show (256 : ℕ) = 2 ^ 8 by decide,
    masked_cat (k := 8) hx hm]
  simp only [byteStep, byteMask_one]

private def squashBytes (words x : ℕ) : ℕ :=
  byteStep words 4 15 (byteStep words 2 51 (byteStep words 1 85 x))

private theorem squashBytes_cat (words x y : ℕ) (hx : x < 256) :
    squashBytes (words + 1) (256 * y + x) =
      256 * squashBytes words y + squashBytes 1 x := by
  unfold squashBytes
  rw [byteStep_cat _ _ _ _ _ hx (by decide),
    byteStep_cat _ _ _ _ _ (byteStep_one_lt (by decide)) (by decide),
    byteStep_cat _ _ _ _ _ (byteStep_one_lt (by decide)) (by decide)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem squashByte (x : ℕ) (hx : x < 256) :
    squashBytes 1 x = bitCount 8 x := by
  have certificate : ∀ v : Fin 256,
      squashBytes 1 v.val = (BitVec.ofNat 8 v.val).cpop.toNat := by decide +kernel
  rw [← cpop_is_bitCount]
  exact certificate ⟨x, hx⟩

private theorem masked_add_fields {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    masked w (2 ^ w - 1) (2 ^ w * y + x) = x + y := by
  rw [masked, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.mul_add_mod, Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt hx, Nat.add_zero, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem add_bytes (a b c d : ℕ) (ha : a < 256) (hb : b < 256)
    (hc : c < 256) (hd : d < 256) :
    masked 8 16711935 (256 * (256 * (256 * d + c) + b) + a) =
      65536 * (c + d) + (a + b) := by
  rw [show 256 * (256 * (256 * d + c) + b) + a =
      2 ^ 16 * (256 * d + c) + (256 * b + a) by omega]
  rw [show (16711935 : ℕ) = 2 ^ 16 * (2 ^ 8 - 1) + (2 ^ 8 - 1) by decide]
  have hlo : 256 * b + a < 2 ^ 16 := by omega
  rw [masked_cat (k := 16) hlo (by decide), show (256 : ℕ) = 2 ^ 8 by decide,
    masked_add_fields (w := 8) hc hd,
    masked_add_fields (w := 8) ha hb]
  norm_num

private theorem squash_one (x : ℕ) (hx : x < 2 ^ 32) :
    squash 1 x = bitCount 32 x := by
  let a := x % 256
  let q := x / 256
  let b := q % 256
  let r := q / 256
  let c := r % 256
  let d := r / 256
  have aBound : a < 256 := Nat.mod_lt _ (by decide)
  have bBound : b < 256 := Nat.mod_lt _ (by decide)
  have cBound : c < 256 := Nat.mod_lt _ (by decide)
  have dBound : d < 256 := by
    dsimp only [d, r, q]
    omega
  have eq0 : 256 * q + a = x := by
    simpa only [q, a, add_comm] using Nat.mod_add_div x 256
  have eq1 : 256 * r + b = q := by
    simpa only [r, b, add_comm] using Nat.mod_add_div q 256
  have eq2 : 256 * d + c = r := by
    simpa only [d, c, add_comm] using Nat.mod_add_div r 256
  have hpacked : squashBytes 4 x =
      256 * (256 * (256 * bitCount 8 d + bitCount 8 c) + bitCount 8 b) + bitCount 8 a := by
    rw [← eq0, squashBytes_cat _ _ _ aBound, ← eq1, squashBytes_cat _ _ _ bBound,
      ← eq2, squashBytes_cat _ _ _ cBound]
    rw [squashByte _ aBound, squashByte _ bBound, squashByte _ cBound, squashByte _ dBound]
  have four : bitCount 32 x = bitCount 8 a + (bitCount 8 b + (bitCount 8 c + bitCount 8 d)) := by
    rw [show 32 = 8 + 24 by rfl, bitCount_split, show 24 = 8 + 16 by rfl, bitCount_split,
      show 16 = 8 + 8 by rfl, bitCount_split]
    rfl
  change masked 16 65535 (masked 8 16711935 (squashBytes 4 x)) = _
  rw [hpacked, add_bytes _ _ _ _ (by have := bitCount_le 8 a; omega)
      (by have := bitCount_le 8 b; omega) (by have := bitCount_le 8 c; omega)
      (by have := bitCount_le 8 d; omega)]
  rw [show (65535 : ℕ) = 2 ^ 16 - 1 by decide, show (65536 : ℕ) = 2 ^ 16 by decide]
  rw [masked_add_fields (w := 16)
    (by have := bitCount_le 8 a; have := bitCount_le 8 b; omega)
    (by have := bitCount_le 8 c; have := bitCount_le 8 d; omega), four]
  omega

private theorem squash_mod (words x : ℕ) :
    squash words x % 4294967295 = bitCount (32 * words) x % 4294967295 := by
  induction words generalizing x with
  | zero => simp [squash, combine, packed, rep, masked, bitCount]
  | succ w ih =>
    let lo := x % 2 ^ 32
    let hi := x / 2 ^ 32
    have hh : 2 ^ 32 * hi + lo = x := by
      simpa only [lo, hi, add_comm] using Nat.mod_add_div x (2 ^ 32)
    have hlo : lo < 2 ^ 32 := Nat.mod_lt _ (by decide)
    rw [show 32 * (w + 1) = 32 + 32*w by omega, bitCount_split]
    conv_lhs => arg 1; arg 2; rw [← hh]
    rw [squash_cat _ _ _ hlo, squash_one _ hlo]
    have hfold : (2 ^ 32 * squash w hi + bitCount 32 lo) % 4294967295 =
        (squash w hi % 4294967295 + bitCount 32 lo) % 4294967295 := by
      rw [Nat.add_mod, Nat.mul_mod, show (2 : ℕ) ^ 32 % 4294967295 = 1 by decide, one_mul,
        Nat.mod_mod, ← Nat.add_mod]
      simp
    rw [hfold, ih, Nat.mod_add_mod, Nat.add_comm]

private theorem bitCount_clip {n k x : ℕ} (hk : n ≤ k) :
    bitCount k (x % 2 ^ n) = bitCount n x := by
  rw [show k = n + (k - n) by omega, bitCount_split, Nat.mod_mod,
    Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity))]
  have hclip : bitCount n (x % 2 ^ n) = bitCount n x := by
    unfold bitCount
    apply Finset.sum_congr rfl
    intro i hi
    simp [Nat.testBit_mod_two_pow, Finset.mem_range.mp hi]
  rw [hclip]
  simp only [bitCount, Nat.zero_testBit, Bool.toNat_false, Finset.sum_const_zero, add_zero]

private def fastCount (len bits : ℕ) : ℕ :=
  squash ((len + 31) / 32) (bits &&& ((1 <<< len) - 1)) % 4294967295

private theorem fastCount_spec {len : ℕ} (h : len < 4294967295) (bits : ℕ) :
    fastCount len bits = bitCount len bits := by
  rw [fastCount, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    squash_mod, bitCount_clip (by omega), Nat.mod_eq_of_lt ((bitCount_le _ _).trans_lt h)]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def primes : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
  109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
  439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521,
  523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701,
  709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
  811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
  907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997,
  1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091,
  1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193,
  1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
  1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
  1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493,
  1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601,
  1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699,
  1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
  1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931,
  1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029,
  2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137,
  2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267,
  2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357,
  2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459,
  2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593,
  2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693,
  2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791,
  2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
  2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023,
  3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
  3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271,
  3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373,
  3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511,
  3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
  3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709,
  3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833,
  3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931,
  3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057,
  4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177,
  4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283,
  4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423,
  4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547,
  4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657,
  4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789,
  4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931,
  4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011,
  5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147,
  5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279,
  5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413,
  5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507,
  5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647,
  5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743,
  5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857,
  5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007,
  6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121,
  6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247,
  6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343,
  6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473,
  6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607,
  6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733,
  6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857,
  6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971,
  6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103,
  7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229,
  7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369,
  7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517,
  7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603,
  7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723,
  7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873,
  7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009,
  8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123,
  8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263,
  8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387,
  8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537,
  8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663,
  8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753,
  8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867,
  8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999
]

private theorem encode_bit (ps : List ℕ) (n bits : ℕ) :
    (ps.foldl (fun acc p => acc ||| (1 <<< p)) bits).testBit n = true ↔
      bits.testBit n = true ∨ n ∈ ps := by
  induction ps generalizing bits with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    rw [eq_comm (a := p) (b := n), or_assoc]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
    79, 83, 89, 97]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem small_mem (p : ℕ) : p ∈ smallPrimes ↔ p < 100 ∧ p.Prime := by
  have bounds : smallPrimes.all (· < 100) = true := by decide
  by_cases hp : p < 100
  · have h : ∀ q : Fin 100, q.val ∈ smallPrimes ↔ q.val.Prime := by decide +kernel
    simpa [hp] using h ⟨p, hp⟩
  · simp [hp, show p ∉ smallPrimes from fun hm => hp (of_decide_eq_true (List.all_eq_true.mp bounds _ hm))]

private theorem ones_bit (n i : ℕ) :
    (((1 : ℕ) <<< n) - 1).testBit i = decide (i < n) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem prime_mem (p : ℕ) : p ∈ primes ↔ p < 9000 ∧ p.Prime := by
  have bounds : primes.all (· < 9000) = true := by decide +kernel
  have enc : primes.foldl (fun bits p => bits ||| (1 <<< p)) 0 =
      ((1 <<< 9000) - 1) ^^^ sieve 0 9000 smallPrimes := by decide +kernel
  by_cases hp : p < 9000
  · have hc := sieve_bit smallPrimes hp small_mem (by decide : 0 + 9000 ≤ 100 ^ 2)
    have h := encode_bit primes p 0
    rw [enc, Nat.testBit_xor, ones_bit,
      show decide (p < 9000) = true from decide_eq_true hp] at h
    cases hb : (sieve 0 9000 smallPrimes).testBit p <;> simp_all
  · simp [hp, show p ∉ primes from fun hm => hp (of_decide_eq_true (List.all_eq_true.mp bounds _ hm))]

private theorem countBits {lo width bits : ℕ}
    (hbits : ∀ i < width, bits.testBit i = true ↔ ¬ (lo + i).Prime) :
    ∀ i ≤ width, Nat.primeCounting' (lo + i) =
      Nat.primeCounting' lo + (i - bitCount i bits) := by
  intro i
  induction i with
  | zero => simp [bitCount]
  | succ i ih =>
    intro hi
    have hik : i < width := by omega
    have hrec := ih (Nat.le_of_lt hik)
    unfold Nat.primeCounting' at *
    rw [← Nat.add_assoc, Nat.count_succ, hrec]
    have hbound := bitCount_le i bits
    unfold bitCount at hbound ⊢
    rw [Finset.sum_range_succ]
    specialize hbits i hik
    cases hb : bits.testBit i with
    | false =>
      have hp : (lo+i).Prime := by simpa [hb] using hbits
      simp [hp]
      omega
    | true =>
      have hp : ¬ (lo+i).Prime := by simpa [hb] using hbits
      simp [hp]

private def endpoint (scale i : ℕ) : ℕ := scale * i ^ 2 / 2 + 1

private theorem endpoint_mono (scale : ℕ) : Monotone (endpoint scale) := by
  intro a b hab
  apply Nat.add_le_add_right
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)

private def checkSamples (lo len bits scale : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | i, left, base, v :: vs =>
    let x := endpoint scale i
    let count := x - left - fastCount (x - left) (bits >>> (left - lo))
    decide (left ≤ x ∧ x ≤ lo + len ∧ v = base + count) &&
      checkSamples lo len bits scale (i + 1) x v vs

private theorem checkSamples_spec {lo len bits scale : ℕ}
    (correct : ∀ left x, lo ≤ left → left ≤ x → x ≤ lo + len →
      Nat.primeCounting' x = Nat.primeCounting' left +
        (x - left - fastCount (x - left) (bits >>> (left - lo)))) :
    ∀ (i left base : ℕ) (vs : List ℕ), lo ≤ left → Nat.primeCounting' left = base →
      checkSamples lo len bits scale i left base vs = true →
      vs = (List.range' i vs.length).map (Nat.primeCounting' ∘ endpoint scale) := by
  intro i left base vs
  induction vs generalizing i left base with
  | nil => simp [checkSamples]
  | cons v vs ih =>
    intro hleft hbase h
    simp only [checkSamples, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hle, hhi, hv⟩, hrest⟩ := h
    have hv' := correct left (endpoint scale i) hleft hle hhi
    rw [hbase, ← hv] at hv'
    rw [List.length_cons, List.range'_succ, List.map_cons]
    exact congrArg₂ List.cons hv'.symm (ih _ _ _ (hleft.trans hle) hv' hrest)

private structure Row where
  nextBase : ℕ
  a : List ℕ
  b : List ℕ

private def width : ℕ := 262144

private def checkRow (lo i j base : ℕ) (r : Row) : Bool :=
  let bits := sieve lo width primes
  (decide (lo + width ≤ 9000 ^ 2 ∧ r.nextBase = base + (width - fastCount width bits)) &&
    checkSamples lo width bits 1 i lo base r.a) &&
    checkSamples lo width bits 3 j lo base r.b

private def Certificate : ℕ → ℕ → ℕ → ℕ → List Row → Prop
  | _, _, _, _, [] => True
  | lo, i, j, base, r :: rs =>
    checkRow lo i j base r = true ∧
      Certificate (lo + width) (i + r.a.length) (j + r.b.length) r.nextBase rs

private def aValues (rows : List Row) : List ℕ := rows.flatMap Row.a
private def bValues (rows : List Row) : List ℕ := rows.flatMap Row.b

private theorem certificate_spec (rows : List Row) (lo i j base : ℕ)
    (hbase : Nat.primeCounting' lo = base) (h : Certificate lo i j base rows) :
    aValues rows = (List.range' i (aValues rows).length).map
        (Nat.primeCounting' ∘ endpoint 1) ∧
      bValues rows = (List.range' j (bValues rows).length).map
        (Nat.primeCounting' ∘ endpoint 3) := by
  induction rows generalizing lo i j base with
  | nil => simp [aValues, bValues]
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := h
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with ⟨⟨⟨hbound, hnext⟩, hA⟩, hB⟩
    let bits := sieve lo width primes
    have hpi (t : ℕ) (ht : t ≤ width) :
        Nat.primeCounting' (lo + t) = base + (t - fastCount t bits) := by
      have ht' : t < 4294967295 := ht.trans_lt (by decide)
      rw [fastCount_spec ht', ← hbase]
      exact countBits (fun k hk => sieve_bit primes hk prime_mem hbound) t ht
    have interval (left x : ℕ) (hl : lo ≤ left) (hle : left ≤ x) (hhi : x ≤ lo + width) :
        Nat.primeCounting' x = Nat.primeCounting' left +
          (x - left - fastCount (x - left) (bits >>> (left - lo))) := by
      have hd : x - left < 4294967295 := by
        have : width < 4294967295 := by decide
        omega
      rw [fastCount_spec hd]
      have hs (k : ℕ) (hk : k < x - left) :
          (bits >>> (left - lo)).testBit k = true ↔ ¬ (left + k).Prime := by
        rw [Nat.testBit_shiftRight]
        have hidx : left - lo + k < width := by omega
        have hp := sieve_bit primes hidx prime_mem hbound
        change bits.testBit (left - lo + k) = true ↔ _ at hp
        rw [show lo + (left - lo + k) = left + k by omega] at hp
        exact hp
      have h := countBits (lo := left) (width := x - left) hs _ le_rfl
      simpa only [show left + (x - left) = x by omega] using h
    have hA' := checkSamples_spec interval i lo base r.a le_rfl hbase hA
    have hB' := checkSamples_spec interval j lo base r.b le_rfl hbase hB
    have hnext' : Nat.primeCounting' (lo + width) = r.nextBase :=
      (hpi width le_rfl).trans hnext.symm
    obtain ⟨hAs, hBs⟩ := ih _ _ _ _ hnext' hrs
    constructor
    · change r.a ++ aValues rs = _
      rw [show aValues (r :: rs) = r.a ++ aValues rs by rfl, List.length_append,
        ← List.range'_append_1, List.map_append]
      exact congrArg₂ (· ++ ·) hA' hAs
    · change r.b ++ bValues rs = _
      rw [show bValues (r :: rs) = r.b ++ bValues rs by rfl, List.length_append,
        ← List.range'_append_1, List.map_append]
      exact congrArg₂ (· ++ ·) hB' hBs

private def noSum (n : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | _, _, [] => true
  | 0, _ :: _, _ :: _ => false
  | fuel + 1, a :: as, b :: bs =>
    if a + b < n then noSum n fuel as (b :: bs)
    else if n < a + b then noSum n fuel (a :: as) bs
    else false

private theorem noSum_sound {n fuel : ℕ} {as bs : List ℕ}
    (ha : as.Pairwise (· ≤ ·)) (hb : bs.Pairwise (· ≥ ·)) (ht : noSum n fuel as bs = true) :
    ∀ x ∈ as, ∀ y ∈ bs, x + y ≠ n := by
  induction fuel generalizing as bs with
  | zero =>
    cases as <;> cases bs <;> simp_all [noSum]
  | succ fuel ih =>
    cases as with
    | nil => simp
    | cons a as =>
      cases bs with
      | nil => simp
      | cons b bs =>
        obtain ⟨hAa, hAs⟩ := List.pairwise_cons.mp ha
        obtain ⟨hBb, hBs⟩ := List.pairwise_cons.mp hb
        simp only [noSum] at ht
        by_cases h₁ : a + b < n
        · rw [if_pos h₁] at ht
          have rest := ih hAs hb ht
          intro x hx y hy
          rcases List.mem_cons.mp hx with rfl | hx
          · have hyb : y ≤ b := by
              rcases List.mem_cons.mp hy with rfl | hy
              · exact le_rfl
              · exact hBb y hy
            omega
          · exact rest x hx y hy
        · rw [if_neg h₁] at ht
          by_cases h₂ : n < a + b
          · rw [if_pos h₂] at ht
            have rest := ih ha hBs ht
            intro x hx y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · have hxa : a ≤ x := by
                rcases List.mem_cons.mp hx with rfl | hx
                · exact le_rfl
                · exact hAa x hx
              omega
            · exact rest x hx y hy
          · simp [h₂] at ht

private theorem values_sorted (s scale n : ℕ) :
    ((List.range' s n).map (Nat.primeCounting' ∘ endpoint scale)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact (List.pairwise_le_range' 1).imp
    (fun h => Nat.monotone_primeCounting' (endpoint_mono scale h))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def row0 : Row :=
  ⟨23000, [
  0, 1, 2, 4, 5, 7, 9, 11, 12, 15, 17, 20, 23, 25,
  29, 31, 34, 37, 41, 46, 47, 53, 56, 61, 64, 68, 72, 77,
  81, 87, 92, 97, 100, 106, 111, 118, 124, 128, 134, 139, 146, 152,
  157, 163, 169, 177, 185, 190, 196, 204, 211, 217, 222, 231, 240, 247,
  257, 263, 270, 278, 283, 293, 299, 309, 318, 326, 334, 344, 352, 363,
  368, 377, 386, 399, 409, 418, 427, 436, 444, 452, 462, 474, 481, 492,
  504, 516, 526, 536, 548, 558, 570, 580, 590, 600, 611, 623, 635, 647,
  654, 669, 681, 692, 703, 713, 728, 738, 753, 765, 780, 789, 802, 816,
  832, 842, 854, 867, 881, 894, 909, 919, 932, 942, 960, 975, 987, 1003,
  1013, 1028, 1044, 1057, 1068, 1085, 1102, 1116, 1130, 1146, 1160, 1179, 1192, 1208,
  1225, 1237, 1254, 1271, 1285, 1300, 1315, 1330, 1345, 1359, 1376, 1392, 1405, 1421,
  1440, 1457, 1472, 1489, 1509, 1526, 1543, 1561, 1577, 1593, 1608, 1629, 1648, 1663,
  1675, 1695, 1710, 1733, 1752, 1768, 1788, 1808, 1827, 1847, 1864, 1883, 1899, 1917,
  1935, 1952, 1972, 1988, 2011, 2030, 2047, 2069, 2090, 2110, 2129, 2146, 2160, 2177,
  2197, 2223, 2240, 2262, 2284, 2305, 2323, 2343, 2362, 2385, 2405, 2429, 2449, 2470,
  2492, 2513, 2533, 2555, 2580, 2601, 2617, 2643, 2666, 2693, 2711, 2729, 2749, 2769,
  2792, 2812, 2837, 2858, 2881, 2906, 2923, 2952, 2976, 2993, 3013, 3041, 3063, 3085,
  3107, 3136, 3159, 3181, 3204, 3227, 3246, 3271, 3293, 3315, 3340, 3368, 3389, 3415,
  3433, 3460, 3489, 3512, 3540, 3562, 3590, 3620, 3643, 3668, 3693, 3720, 3744, 3767,
  3793, 3815, 3840, 3862, 3893, 3922, 3946, 3974, 3999, 4023, 4049, 4070, 4099, 4127,
  4154, 4179, 4208, 4231, 4257, 4283, 4310, 4337, 4366, 4397, 4426, 4455, 4486, 4512,
  4534, 4564, 4590, 4618, 4646, 4675, 4699, 4727, 4754, 4780, 4808, 4837, 4861, 4891,
  4921, 4950, 4975, 5005, 5033, 5066, 5095, 5126, 5157, 5186, 5211, 5239, 5273, 5304,
  5333, 5358, 5389, 5421, 5451, 5481, 5509, 5541, 5573, 5601, 5629, 5658, 5693, 5722,
  5758, 5792, 5824, 5856, 5886, 5922, 5948, 5983, 6017, 6047, 6076, 6104, 6136, 6163,
  6195, 6226, 6260, 6290, 6320, 6350, 6390, 6421, 6448, 6477, 6510, 6542, 6581, 6610,
  6641, 6675, 6708, 6743, 6779, 6806, 6840, 6870, 6904, 6931, 6968, 7003, 7037, 7076,
  7107, 7145, 7178, 7215, 7243, 7281, 7311, 7347, 7384, 7417, 7454, 7488, 7519, 7554,
  7585, 7628, 7663, 7695, 7730, 7763, 7796, 7837, 7871, 7908, 7949, 7980, 8020, 8056,
  8095, 8126, 8163, 8193, 8233, 8269, 8303, 8340, 8370, 8413, 8445, 8482, 8524, 8555,
  8584, 8624, 8663, 8701, 8745, 8781, 8818, 8856, 8889, 8930, 8974, 9013, 9047, 9085,
  9125, 9161, 9206, 9244, 9282, 9320, 9355, 9392, 9427, 9465, 9505, 9544, 9585, 9618,
  9657, 9696, 9738, 9783, 9824, 9857, 9891, 9927, 9971, 10014, 10049, 10090, 10125, 10171,
  10213, 10244, 10285, 10327, 10368, 10410, 10452, 10483, 10526, 10566, 10609, 10653, 10686, 10735,
  10769, 10811, 10849, 10888, 10929, 10976, 11013, 11056, 11095, 11143, 11179, 11220, 11258, 11306,
  11342, 11394, 11437, 11476, 11525, 11565, 11607, 11652, 11693, 11734, 11776, 11819, 11865, 11901,
  11941, 11987, 12035, 12079, 12126, 12163, 12211, 12251, 12291, 12333, 12377, 12426, 12467, 12509,
  12551, 12593, 12644, 12685, 12739, 12782, 12825, 12870, 12915, 12956, 13001, 13048, 13095, 13140,
  13188, 13231, 13271, 13314, 13356, 13399, 13442, 13491, 13537, 13580, 13629, 13672, 13714, 13763,
  13817, 13862, 13907, 13955, 14008, 14051, 14102, 14147, 14189, 14234, 14282, 14331, 14375, 14420,
  14472, 14516, 14557, 14601, 14648, 14700, 14747, 14793, 14841, 14880, 14935, 14979, 15028, 15077,
  15115, 15167, 15209, 15260, 15308, 15352, 15396, 15443, 15493, 15544, 15595, 15641, 15691, 15745,
  15785, 15838, 15887, 15929, 15973, 16033, 16088, 16130, 16175, 16227, 16282, 16342, 16391, 16429,
  16476, 16528, 16583, 16636, 16682, 16731, 16781, 16843, 16890, 16943, 16992, 17040, 17089, 17145,
  17193, 17243, 17294, 17345, 17398, 17450, 17503, 17547, 17601, 17652, 17701, 17750, 17806, 17859,
  17912, 17959, 18012, 18058, 18109, 18167, 18215, 18266, 18317, 18367, 18419, 18474, 18526, 18578,
  18637, 18693, 18743, 18801, 18860, 18915, 18969, 19012, 19063, 19114, 19171, 19222, 19271, 19321,
  19373, 19431, 19479, 19540, 19594, 19651, 19706, 19760, 19815, 19868, 19922, 19976, 20029, 20088,
  20140, 20189, 20250, 20301, 20360, 20426, 20484, 20534, 20591, 20640, 20691, 20741, 20798, 20856,
  20905, 20954, 21012, 21061, 21121, 21176, 21234, 21286, 21344, 21407, 21462, 21516, 21569, 21633,
  21688, 21745, 21805, 21859, 21921, 21981, 22038, 22081, 22147, 22208, 22260, 22312, 22376, 22427,
  22490, 22550, 22599, 22656, 22715, 22775, 22830, 22885, 22940, 22993
], [
  0, 3, 6, 9, 12, 16, 21, 24, 30, 35, 42, 47, 54, 62,
  68, 76, 84, 92, 100, 109, 121, 128, 138, 150, 159, 170, 183, 193,
  205, 217, 228, 242, 258, 270, 282, 295, 310, 326, 339, 357, 369, 382,
  403, 420, 435, 449, 466, 482, 503, 522, 539, 559, 576, 597, 615, 635,
  652, 675, 693, 712, 737, 757, 781, 801, 825, 844, 868, 890, 914, 936,
  960, 985, 1007, 1029, 1055, 1078, 1108, 1130, 1158, 1184, 1214, 1237, 1268, 1290,
  1317, 1345, 1372, 1396, 1423, 1454, 1483, 1515, 1545, 1575, 1603, 1633, 1663, 1687,
  1720, 1754, 1787, 1819, 1855, 1885, 1914, 1944, 1977, 2013, 2043, 2081, 2117, 2146,
  2172, 2212, 2243, 2284, 2317, 2348, 2387, 2425, 2461, 2500, 2534, 2576, 2609, 2648,
  2692, 2725, 2757, 2796, 2834, 2872, 2912, 2954, 2991, 3026, 3070, 3107, 3153, 3194,
  3230, 3270, 3308, 3350, 3393, 3430, 3479, 3523, 3565, 3613, 3653, 3701, 3744, 3788,
  3829, 3870, 3921, 3963, 4009, 4052, 4096, 4143, 4189, 4232, 4275, 4325, 4372, 4425,
  4480, 4522, 4565, 4615, 4665, 4711, 4754, 4802, 4850, 4899, 4950, 4999, 5051, 5103,
  5157, 5203, 5250, 5309, 5357, 5409, 5458, 5512, 5568, 5616, 5671, 5723, 5783, 5836,
  5896, 5948, 6005, 6057, 6106, 6160, 6216, 6269, 6322, 6381, 6435, 6485, 6542, 6603,
  6655, 6714, 6777, 6827, 6883, 6933, 6998, 7056, 7121, 7178, 7237, 7295, 7357, 7416,
  7477, 7536, 7595, 7659, 7718, 7776, 7839, 7900, 7967, 8029, 8096, 8153, 8214, 8273,
  8339, 8403, 8461, 8529, 8580, 8649, 8720, 8782, 8849, 8911, 8985, 9047, 9113, 9182,
  9254, 9316, 9378, 9439, 9510, 9580, 9645, 9711, 9785, 9851, 9911, 9980, 10049, 10116,
  10191, 10251, 10324, 10394, 10464, 10534, 10601, 10673, 10746, 10812, 10879, 10958, 11023, 11095,
  11169, 11238, 11313, 11388, 11460, 11538, 11612, 11684, 11758, 11834, 11901, 11980, 12055, 12136,
  12209, 12276, 12352, 12432, 12506, 12576, 12659, 12741, 12818, 12897, 12970, 13049, 13129, 13209,
  13277, 13351, 13430, 13509, 13587, 13669, 13741, 13830, 13909, 13997, 14079, 14159, 14234, 14316,
  14394, 14479, 14555, 14630, 14715, 14798, 14875, 14960, 15045, 15118, 15198, 15287, 15363, 15442,
  15530, 15612, 15700, 15783, 15869, 15944, 16038, 16124, 16205, 16299, 16391, 16461, 16558, 16644,
  16728, 16822, 16912, 17001, 17085, 17176, 17261, 17348, 17438, 17526, 17616, 17701, 17792, 17883,
  17973, 18057, 18151, 18233, 18321, 18410, 18508, 18601, 18696, 18790, 18888, 18980, 19062, 19155,
  19247, 19329, 19427, 19517, 19622, 19709, 19806, 19903, 19992, 20089, 20179, 20271, 20376, 20482,
  20576, 20664, 20748, 20851, 20936, 21024, 21126, 21221, 21317, 21420, 21517, 21619, 21715, 21813,
  21918, 22019, 22108, 22212, 22304, 22402, 22511, 22603, 22704, 22803, 22899, 22993
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check0 : checkRow 0 1 1 0 row0 = true := by
  decide +kernel

private def row1 : Row :=
  ⟨43390, [
  23055, 23113, 23171, 23229, 23287, 23349, 23404, 23484, 23530, 23595, 23650, 23716, 23772, 23831,
  23892, 23942, 24000, 24060, 24124, 24184, 24240, 24299, 24360, 24416, 24470, 24537, 24604, 24661,
  24715, 24777, 24844, 24906, 24957, 25017, 25064, 25121, 25190, 25249, 25314, 25373, 25432, 25490,
  25542, 25607, 25661, 25723, 25787, 25846, 25905, 25963, 26020, 26089, 26150, 26206, 26273, 26339,
  26408, 26473, 26536, 26599, 26653, 26711, 26780, 26836, 26896, 26954, 27020, 27085, 27154, 27211,
  27274, 27341, 27406, 27474, 27540, 27608, 27673, 27736, 27800, 27863, 27920, 27990, 28055, 28117,
  28180, 28253, 28314, 28378, 28445, 28507, 28573, 28632, 28701, 28763, 28826, 28889, 28958, 29021,
  29091, 29145, 29207, 29275, 29341, 29405, 29471, 29538, 29600, 29664, 29734, 29798, 29867, 29932,
  29996, 30064, 30130, 30197, 30261, 30338, 30401, 30467, 30523, 30595, 30658, 30730, 30786, 30842,
  30913, 30975, 31047, 31115, 31184, 31253, 31322, 31387, 31452, 31505, 31572, 31636, 31698, 31770,
  31833, 31900, 31979, 32043, 32111, 32173, 32243, 32311, 32378, 32443, 32508, 32577, 32649, 32718,
  32788, 32856, 32912, 32981, 33051, 33126, 33193, 33273, 33348, 33420, 33490, 33552, 33616, 33687,
  33760, 33831, 33898, 33961, 34023, 34093, 34160, 34222, 34296, 34360, 34426, 34500, 34571, 34647,
  34714, 34794, 34855, 34916, 34998, 35068, 35135, 35204, 35278, 35354, 35425, 35493, 35562, 35633,
  35709, 35782, 35850, 35914, 35985, 36057, 36129, 36200, 36278, 36359, 36436, 36507, 36583, 36661,
  36728, 36795, 36865, 36935, 37009, 37079, 37152, 37236, 37317, 37384, 37453, 37518, 37589, 37657,
  37734, 37814, 37887, 37946, 38017, 38088, 38166, 38236, 38311, 38376, 38450, 38516, 38590, 38660,
  38728, 38808, 38888, 38957, 39026, 39108, 39184, 39262, 39340, 39419, 39487, 39565, 39642, 39728,
  39796, 39867, 39947, 40024, 40102, 40172, 40249, 40327, 40390, 40453, 40535, 40612, 40693, 40771,
  40846, 40924, 40990, 41069, 41149, 41237, 41304, 41385, 41457, 41538, 41617, 41692, 41759, 41835,
  41910, 41993, 42069, 42143, 42218, 42295, 42369, 42450, 42525, 42603, 42677, 42746, 42834, 42921,
  42997, 43074, 43152, 43237, 43310
], [
  23095, 23195, 23300, 23399, 23512, 23620, 23722, 23821, 23921, 24015, 24129, 24231, 24331, 24427,
  24535, 24644, 24744, 24855, 24947, 25046, 25148, 25257, 25365, 25464, 25567, 25664, 25775, 25877,
  25976, 26086, 26187, 26305, 26418, 26525, 26632, 26738, 26841, 26944, 27055, 27172, 27274, 27389,
  27505, 27626, 27732, 27843, 27946, 28067, 28174, 28290, 28397, 28514, 28621, 28731, 28844, 28958,
  29077, 29177, 29288, 29401, 29509, 29621, 29739, 29858, 29972, 30085, 30202, 30316, 30437, 30538,
  30655, 30765, 30872, 30988, 31108, 31224, 31344, 31457, 31561, 31668, 31790, 31904, 32024, 32140,
  32259, 32375, 32482, 32607, 32728, 32847, 32954, 33078, 33200, 33335, 33456, 33570, 33687, 33808,
  33926, 34037, 34157, 34269, 34380, 34512, 34634, 34760, 34874, 35002, 35127, 35244, 35373, 35492,
  35613, 35740, 35862, 35981, 36097, 36232, 36367, 36492, 36632, 36750, 36868, 36991, 37119, 37257,
  37382, 37495, 37610, 37748, 37882, 37991, 38115, 38244, 38365, 38486, 38605, 38729, 38874, 38987,
  39129, 39256, 39394, 39520, 39656, 39790, 39918, 40052, 40179, 40313, 40423, 40552, 40694, 40826,
  40953, 41085, 41230, 41357, 41489, 41628, 41752, 41878, 42015, 42146, 42278, 42416, 42544, 42676,
  42811, 42954, 43090, 43227, 43359
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check1 : checkRow 262144 725 419 23000 row1 = true := by
  decide +kernel

private def row2 : Row :=
  ⟨62946, [
  43390, 43464, 43548, 43631, 43704, 43782, 43862, 43935, 44013, 44092, 44168, 44240, 44323, 44402,
  44480, 44558, 44634, 44712, 44789, 44877, 44948, 45019, 45094, 45174, 45257, 45339, 45420, 45499,
  45574, 45655, 45735, 45804, 45891, 45969, 46049, 46137, 46206, 46289, 46363, 46444, 46527, 46605,
  46682, 46762, 46844, 46931, 47012, 47098, 47173, 47253, 47343, 47419, 47505, 47585, 47663, 47748,
  47828, 47907, 47991, 48075, 48167, 48254, 48330, 48407, 48482, 48565, 48649, 48739, 48820, 48899,
  48980, 49060, 49144, 49224, 49315, 49395, 49479, 49564, 49647, 49724, 49816, 49890, 49976, 50059,
  50148, 50228, 50308, 50405, 50489, 50569, 50650, 50730, 50816, 50893, 50982, 51060, 51141, 51220,
  51294, 51376, 51462, 51551, 51631, 51723, 51808, 51891, 51970, 52043, 52128, 52210, 52289, 52369,
  52464, 52550, 52635, 52724, 52815, 52889, 52972, 53063, 53150, 53238, 53316, 53400, 53485, 53574,
  53668, 53746, 53828, 53927, 54014, 54095, 54181, 54257, 54344, 54432, 54518, 54610, 54694, 54783,
  54865, 54947, 55039, 55133, 55223, 55299, 55392, 55480, 55563, 55661, 55748, 55832, 55909, 56008,
  56095, 56182, 56269, 56359, 56450, 56529, 56613, 56695, 56791, 56883, 56972, 57067, 57160, 57244,
  57333, 57427, 57515, 57605, 57687, 57775, 57865, 57941, 58029, 58127, 58218, 58313, 58405, 58488,
  58580, 58664, 58760, 58845, 58937, 59022, 59114, 59210, 59293, 59388, 59479, 59569, 59654, 59741,
  59823, 59905, 59990, 60080, 60172, 60261, 60352, 60445, 60535, 60633, 60719, 60800, 60894, 60987,
  61084, 61177, 61268, 61360, 61462, 61553, 61646, 61735, 61830, 61922, 62011, 62104, 62192, 62283,
  62377, 62468, 62559, 62660, 62749, 62839, 62935
], [
  43495, 43641, 43769, 43907, 44042, 44171, 44302, 44441, 44572, 44709, 44846, 44973, 45104, 45250,
  45389, 45522, 45661, 45792, 45933, 46071, 46207, 46347, 46487, 46616, 46755, 46907, 47052, 47189,
  47328, 47467, 47607, 47755, 47897, 48041, 48194, 48330, 48460, 48608, 48759, 48893, 49032, 49176,
  49324, 49468, 49607, 49752, 49895, 50045, 50185, 50335, 50485, 50622, 50768, 50911, 51053, 51189,
  51326, 51470, 51615, 51770, 51918, 52046, 52190, 52326, 52483, 52631, 52779, 52925, 53072, 53230,
  53369, 53515, 53674, 53816, 53976, 54116, 54258, 54411, 54564, 54715, 54861, 55010, 55171, 55311,
  55469, 55625, 55775, 55913, 56071, 56232, 56385, 56529, 56679, 56829, 56989, 57148, 57307, 57464,
  57613, 57765, 57904, 58061, 58221, 58380, 58535, 58685, 58841, 58998, 59154, 59310, 59470, 59622,
  59778, 59910, 60064, 60221, 60382, 60536, 60698, 60846, 61009, 61171, 61332, 61501, 61659, 61821,
  61976, 62133, 62288, 62451, 62612, 62768, 62935
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check2 : checkRow 524288 1024 592 43390 row2 = true := by
  decide +kernel

private def row3 : Row :=
  ⟨82025, [
  63020, 63118, 63208, 63305, 63398, 63493, 63584, 63681, 63781, 63872, 63958, 64062, 64146, 64234,
  64336, 64433, 64517, 64604, 64702, 64798, 64895, 64986, 65075, 65165, 65267, 65348, 65453, 65544,
  65651, 65746, 65848, 65946, 66039, 66123, 66219, 66317, 66419, 66507, 66596, 66692, 66779, 66874,
  66971, 67066, 67162, 67258, 67344, 67445, 67540, 67635, 67730, 67822, 67916, 68008, 68106, 68205,
  68294, 68394, 68492, 68592, 68688, 68791, 68883, 68987, 69086, 69185, 69278, 69366, 69457, 69568,
  69654, 69759, 69859, 69960, 70053, 70152, 70240, 70345, 70445, 70539, 70632, 70734, 70829, 70926,
  71028, 71125, 71218, 71307, 71409, 71501, 71589, 71697, 71799, 71907, 72019, 72113, 72214, 72292,
  72392, 72489, 72589, 72691, 72784, 72889, 72984, 73094, 73199, 73292, 73389, 73493, 73581, 73686,
  73783, 73889, 73983, 74083, 74174, 74276, 74380, 74486, 74575, 74673, 74772, 74862, 74971, 75070,
  75169, 75264, 75364, 75454, 75553, 75651, 75766, 75864, 75966, 76067, 76161, 76267, 76366, 76476,
  76580, 76672, 76781, 76874, 76974, 77067, 77166, 77265, 77362, 77464, 77571, 77665, 77759, 77869,
  77969, 78063, 78168, 78268, 78380, 78480, 78584, 78694, 78801, 78897, 79003, 79111, 79224, 79321,
  79428, 79530, 79629, 79735, 79834, 79940, 80051, 80156, 80258, 80363, 80466, 80571, 80676, 80775,
  80867, 80979, 81082, 81190, 81288, 81386, 81487, 81594, 81697, 81810, 81904, 82011
], [
  63097, 63254, 63423, 63579, 63752, 63902, 64073, 64224, 64396, 64542, 64706, 64877, 65032, 65195,
  65347, 65520, 65692, 65866, 66032, 66180, 66356, 66516, 66677, 66833, 67000, 67164, 67328, 67489,
  67661, 67819, 67976, 68149, 68310, 68478, 68651, 68824, 68994, 69170, 69324, 69493, 69657, 69837,
  70003, 70169, 70340, 70512, 70676, 70842, 71014, 71188, 71344, 71507, 71675, 71859, 72047, 72214,
  72364, 72534, 72708, 72877, 73055, 73240, 73400, 73569, 73737, 73912, 74087, 74253, 74434, 74600,
  74768, 74937, 75114, 75283, 75446, 75618, 75796, 75977, 76145, 76321, 76508, 76678, 76855, 77026,
  77192, 77360, 77537, 77706, 77882, 78052, 78234, 78415, 78592, 78779, 78948, 79145, 79321, 79499,
  79682, 79853, 80040, 80231, 80406, 80587, 80763, 80935, 81118, 81297, 81467, 81648, 81838, 82011
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check3 : checkRow 786432 1255 725 62946 row3 = true := by
  decide +kernel

private def row4 : Row :=
  ⟨100786, [
  82116, 82213, 82315, 82413, 82518, 82625, 82725, 82832, 82931, 83024, 83141, 83241, 83343, 83455,
  83560, 83672, 83766, 83869, 83988, 84088, 84187, 84308, 84419, 84523, 84626, 84728, 84831, 84936,
  85027, 85149, 85261, 85376, 85482, 85587, 85688, 85793, 85904, 86008, 86123, 86237, 86344, 86455,
  86567, 86684, 86783, 86896, 86996, 87108, 87200, 87314, 87409, 87519, 87622, 87735, 87849, 87954,
  88064, 88178, 88290, 88400, 88495, 88602, 88716, 88820, 88922, 89027, 89141, 89236, 89346, 89467,
  89573, 89675, 89792, 89901, 90012, 90124, 90244, 90362, 90471, 90581, 90689, 90798, 90907, 91011,
  91124, 91231, 91344, 91465, 91586, 91692, 91807, 91922, 92024, 92143, 92249, 92364, 92477, 92591,
  92695, 92805, 92916, 93026, 93128, 93236, 93337, 93451, 93543, 93657, 93774, 93893, 94008, 94114,
  94232, 94351, 94451, 94559, 94666, 94780, 94888, 95005, 95109, 95228, 95327, 95434, 95536, 95650,
  95769, 95875, 95981, 96105, 96221, 96333, 96454, 96561, 96667, 96777, 96897, 97012, 97136, 97245,
  97351, 97473, 97586, 97709, 97821, 97932, 98053, 98169, 98269, 98382, 98491, 98610, 98717, 98843,
  98945, 99065, 99188, 99305, 99415, 99524, 99634, 99746, 99871, 99969, 100084, 100205, 100321, 100429,
  100544, 100655, 100775
], [
  82188, 82360, 82536, 82717, 82896, 83065, 83256, 83439, 83623, 83802, 83996, 84161, 84366, 84546,
  84726, 84911, 85091, 85282, 85471, 85644, 85835, 86022, 86217, 86409, 86599, 86785, 86971, 87151,
  87337, 87513, 87703, 87895, 88084, 88279, 88463, 88641, 88829, 89011, 89189, 89384, 89575, 89762,
  89960, 90151, 90359, 90547, 90736, 90923, 91109, 91297, 91506, 91700, 91894, 92090, 92280, 92474,
  92662, 92853, 93042, 93230, 93410, 93587, 93787, 93992, 94189, 94379, 94564, 94754, 94945, 95138,
  95324, 95499, 95702, 95896, 96094, 96290, 96494, 96680, 96879, 97078, 97278, 97475, 97680, 97877,
  98082, 98263, 98457, 98651, 98854, 99051, 99263, 99445, 99640, 99842, 100033, 100229, 100429, 100622
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check4 : checkRow 1048576 1449 837 82025 row4 = true := by
  decide +kernel

private def row5 : Row :=
  ⟨119268, [
  100891, 100998, 101106, 101224, 101339, 101456, 101573, 101705, 101816, 101931, 102037, 102152, 102268, 102383,
  102493, 102612, 102720, 102843, 102962, 103084, 103200, 103310, 103423, 103528, 103651, 103766, 103880, 104004,
  104111, 104229, 104350, 104463, 104587, 104693, 104814, 104935, 105055, 105161, 105276, 105396, 105520, 105647,
  105768, 105885, 105991, 106117, 106228, 106345, 106469, 106575, 106699, 106822, 106949, 107080, 107199, 107311,
  107423, 107537, 107659, 107772, 107895, 108022, 108129, 108239, 108348, 108459, 108579, 108691, 108815, 108945,
  109068, 109182, 109307, 109432, 109556, 109683, 109804, 109923, 110041, 110155, 110273, 110396, 110518, 110637,
  110757, 110876, 111010, 111127, 111247, 111358, 111489, 111607, 111733, 111858, 111965, 112083, 112201, 112326,
  112435, 112562, 112692, 112818, 112936, 113063, 113171, 113297, 113423, 113549, 113674, 113807, 113923, 114040,
  114151, 114279, 114406, 114538, 114668, 114781, 114911, 115038, 115164, 115273, 115400, 115521, 115644, 115756,
  115882, 116008, 116119, 116242, 116359, 116471, 116589, 116717, 116846, 116967, 117088, 117207, 117321, 117450,
  117580, 117707, 117819, 117947, 118077, 118204, 118330, 118453, 118557, 118689, 118822, 118940, 119057, 119185
], [
  100831, 101023, 101216, 101419, 101628, 101828, 102022, 102214, 102420, 102617, 102817, 103030, 103226, 103421,
  103615, 103814, 104026, 104219, 104422, 104631, 104825, 105033, 105227, 105436, 105656, 105862, 106051, 106260,
  106465, 106661, 106876, 107109, 107300, 107500, 107695, 107904, 108110, 108291, 108496, 108693, 108909, 109119,
  109334, 109548, 109763, 109968, 110174, 110384, 110585, 110796, 111019, 111221, 111420, 111640, 111858, 112053,
  112266, 112457, 112681, 112897, 113110, 113312, 113535, 113750, 113961, 114155, 114375, 114604, 114821, 115036,
  115248, 115455, 115663, 115868, 116076, 116291, 116481, 116702, 116912, 117129, 117324, 117548, 117759, 117975,
  118199, 118417, 118621, 118834, 119044
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check5 : checkRow 1310720 1620 935 100786 row5 = true := by
  decide +kernel

private def row6 : Row :=
  ⟨137524, [
  119308, 119437, 119558, 119679, 119803, 119923, 120047, 120170, 120283, 120415, 120536, 120651, 120779, 120906,
  121028, 121148, 121277, 121421, 121550, 121675, 121796, 121923, 122045, 122160, 122284, 122411, 122540, 122670,
  122791, 122912, 123054, 123183, 123307, 123434, 123571, 123702, 123819, 123931, 124051, 124176, 124305, 124442,
  124554, 124692, 124807, 124950, 125082, 125206, 125326, 125446, 125580, 125696, 125827, 125970, 126104, 126220,
  126346, 126483, 126611, 126750, 126877, 126996, 127116, 127249, 127375, 127494, 127626, 127757, 127884, 128020,
  128153, 128291, 128411, 128533, 128664, 128796, 128925, 129047, 129176, 129309, 129430, 129560, 129689, 129800,
  129932, 130074, 130199, 130321, 130450, 130574, 130702, 130833, 130972, 131094, 131223, 131351, 131486, 131632,
  131762, 131903, 132030, 132148, 132278, 132387, 132511, 132643, 132773, 132909, 133038, 133163, 133306, 133433,
  133569, 133705, 133835, 133964, 134093, 134230, 134347, 134484, 134620, 134752, 134883, 135027, 135156, 135280,
  135412, 135553, 135683, 135826, 135954, 136082, 136220, 136336, 136462, 136597, 136738, 136879, 137018, 137154,
  137290, 137422
], [
  119268, 119480, 119688, 119902, 120114, 120323, 120537, 120745, 120963, 121171, 121413, 121633, 121842, 122058,
  122271, 122490, 122704, 122921, 123161, 123372, 123606, 123819, 124020, 124241, 124464, 124681, 124904, 125133,
  125338, 125559, 125771, 126016, 126225, 126460, 126686, 126905, 127109, 127341, 127553, 127778, 128008, 128234,
  128454, 128674, 128904, 129112, 129342, 129563, 129775, 130004, 130228, 130448, 130660, 130895, 131112, 131335,
  131584, 131814, 132035, 132250, 132453, 132677, 132910, 133128, 133364, 133596, 133824, 134054, 134281, 134503,
  134737, 134963, 135199, 135419, 135656, 135891, 136117, 136334, 136563, 136804, 137035, 137281, 137511
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check6 : checkRow 1572864 1774 1024 119268 row6 = true := by
  decide +kernel

private def row7 : Row :=
  ⟨155611, [
  137556, 137673, 137792, 137925, 138069, 138200, 138335, 138467, 138594, 138739, 138875, 139015, 139149, 139285,
  139419, 139550, 139702, 139839, 139966, 140100, 140227, 140363, 140500, 140630, 140773, 140908, 141040, 141175,
  141315, 141449, 141589, 141718, 141854, 141986, 142112, 142243, 142376, 142505, 142650, 142788, 142930, 143065,
  143207, 143345, 143472, 143600, 143739, 143882, 144029, 144169, 144303, 144431, 144563, 144694, 144840, 144981,
  145119, 145253, 145401, 145526, 145657, 145793, 145937, 146062, 146200, 146343, 146478, 146607, 146737, 146863,
  146991, 147132, 147254, 147395, 147533, 147676, 147818, 147950, 148091, 148220, 148367, 148507, 148642, 148794,
  148933, 149068, 149207, 149349, 149496, 149638, 149769, 149911, 150061, 150196, 150334, 150478, 150611, 150742,
  150882, 151028, 151155, 151314, 151454, 151587, 151728, 151859, 152005, 152136, 152274, 152406, 152542, 152681,
  152813, 152964, 153108, 153239, 153393, 153530, 153667, 153814, 153950, 154083, 154218, 154354, 154500, 154630,
  154765, 154914, 155064, 155196, 155341, 155472
], [
  137722, 137940, 138180, 138413, 138637, 138881, 139119, 139352, 139583, 139835, 140060, 140282, 140524, 140760,
  140988, 141223, 141463, 141693, 141928, 142146, 142380, 142614, 142856, 143096, 143338, 143563, 143795, 144046,
  144286, 144508, 144743, 144992, 145233, 145466, 145692, 145937, 146160, 146406, 146632, 146856, 147084, 147313,
  147554, 147801, 148034, 148272, 148515, 148763, 149003, 149237, 149494, 149734, 149981, 150216, 150467, 150691,
  150940, 151174, 151430, 151659, 151905, 152142, 152372, 152609, 152849, 153102, 153346, 153589, 153836, 154069,
  154299, 154546, 154782, 155038, 155277, 155514
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check7 : checkRow 1835008 1916 1107 137524 row7 = true := by
  decide +kernel

private def row8 : Row :=
  ⟨173514, [
  155611, 155750, 155900, 156039, 156181, 156331, 156468, 156611, 156743, 156888, 157037, 157172, 157307, 157447,
  157587, 157736, 157888, 158019, 158159, 158302, 158445, 158586, 158732, 158882, 159026, 159165, 159296, 159441,
  159584, 159733, 159896, 160030, 160178, 160315, 160444, 160592, 160730, 160885, 161016, 161174, 161311, 161450,
  161585, 161732, 161874, 162023, 162163, 162314, 162452, 162589, 162718, 162859, 163009, 163154, 163301, 163461,
  163597, 163727, 163875, 164004, 164138, 164291, 164434, 164592, 164738, 164876, 165023, 165177, 165315, 165460,
  165597, 165742, 165886, 166041, 166166, 166315, 166463, 166619, 166767, 166918, 167060, 167210, 167364, 167513,
  167673, 167825, 167963, 168108, 168249, 168374, 168520, 168667, 168811, 168960, 169112, 169251, 169396, 169548,
  169702, 169848, 169976, 170137, 170289, 170417, 170566, 170699, 170853, 170986, 171139, 171275, 171435, 171570,
  171714, 171870, 172021, 172157, 172308, 172460, 172601, 172741, 172884, 173036, 173176, 173322, 173473
], [
  155754, 156005, 156252, 156498, 156736, 156992, 157230, 157469, 157715, 157964, 158202, 158456, 158702, 158962,
  159206, 159440, 159696, 159962, 160207, 160437, 160689, 160938, 161189, 161434, 161671, 161922, 162167, 162424,
  162648, 162897, 163151, 163423, 163648, 163892, 164125, 164383, 164645, 164889, 165157, 165392, 165640, 165890,
  166134, 166385, 166656, 166912, 167162, 167426, 167694, 167948, 168194, 168427, 168678, 168931, 169183, 169438,
  169705, 169947, 170207, 170450, 170693, 170946, 171191, 171455, 171694, 171960, 172207, 172467, 172710, 172965,
  173216, 173471
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check8 : checkRow 2097152 2048 1183 155611 row8 = true := by
  decide +kernel

private def row9 : Row :=
  ⟨191308, [
  173623, 173775, 173933, 174080, 174233, 174371, 174523, 174661, 174807, 174956, 175117, 175262, 175412, 175565,
  175722, 175859, 175999, 176156, 176320, 176454, 176605, 176755, 176896, 177046, 177189, 177348, 177499, 177654,
  177803, 177950, 178098, 178250, 178394, 178536, 178693, 178834, 178972, 179134, 179285, 179440, 179584, 179736,
  179897, 180045, 180195, 180353, 180510, 180656, 180805, 180955, 181098, 181254, 181398, 181545, 181696, 181847,
  181991, 182146, 182313, 182461, 182598, 182753, 182906, 183056, 183208, 183362, 183520, 183672, 183819, 183978,
  184134, 184271, 184423, 184569, 184743, 184903, 185042, 185215, 185364, 185510, 185651, 185807, 185954, 186109,
  186258, 186412, 186558, 186717, 186874, 187022, 187178, 187335, 187488, 187633, 187789, 187943, 188097, 188262,
  188426, 188583, 188749, 188903, 189049, 189211, 189358, 189506, 189670, 189826, 189973, 190123, 190276, 190419,
  190572, 190732, 190890, 191058, 191197
], [
  173730, 174001, 174261, 174510, 174760, 175022, 175274, 175544, 175808, 176047, 176327, 176578, 176833, 177078,
  177344, 177606, 177875, 178127, 178379, 178635, 178884, 179147, 179417, 179677, 179947, 180197, 180474, 180738,
  180981, 181246, 181500, 181759, 182009, 182297, 182547, 182803, 183073, 183335, 183600, 183864, 184137, 184383,
  184646, 184931, 185205, 185461, 185725, 185973, 186242, 186498, 186770, 187029, 187301, 187562, 187826, 188094,
  188384, 188662, 188926, 189200, 189451, 189733, 189988, 190252, 190513, 190772, 191063
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check9 : checkRow 2359296 2173 1255 173514 row9 = true := by
  decide +kernel

private def row10 : Row :=
  ⟨209014, [
  191350, 191511, 191656, 191807, 191975, 192148, 192288, 192441, 192593, 192752, 192909, 193069, 193232, 193392,
  193540, 193708, 193871, 194023, 194168, 194340, 194483, 194630, 194780, 194932, 195098, 195249, 195407, 195564,
  195719, 195877, 196046, 196201, 196358, 196521, 196681, 196831, 196995, 197151, 197312, 197464, 197627, 197784,
  197958, 198111, 198260, 198408, 198553, 198712, 198878, 199024, 199167, 199330, 199497, 199660, 199807, 199966,
  200121, 200277, 200426, 200586, 200754, 200920, 201077, 201234, 201385, 201547, 201713, 201867, 202019, 202179,
  202341, 202504, 202652, 202803, 202965, 203118, 203282, 203448, 203615, 203779, 203934, 204109, 204282, 204443,
  204607, 204766, 204936, 205100, 205244, 205401, 205566, 205744, 205906, 206072, 206226, 206396, 206537, 206715,
  206873, 207026, 207194, 207344, 207503, 207660, 207826, 207996, 208138, 208302, 208466, 208617, 208769, 208937
], [
  191313, 191586, 191841, 192138, 192397, 192660, 192936, 193212, 193480, 193772, 194035, 194315, 194571, 194822,
  195100, 195368, 195640, 195914, 196195, 196464, 196744, 197016, 197291, 197564, 197843, 198118, 198379, 198646,
  198916, 199167, 199449, 199726, 199992, 200263, 200533, 200820, 201092, 201366, 201646, 201919, 202183, 202471,
  202726, 203008, 203278, 203565, 203851, 204145, 204430, 204706, 204999, 205263, 205540, 205836, 206123, 206398,
  206667, 206950, 207226, 207492, 207775, 208059, 208328, 208601, 208875
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check10 : checkRow 2621440 2290 1322 191308 row10 = true := by
  decide +kernel

private def row11 : Row :=
  ⟨226549, [
  209099, 209260, 209423, 209578, 209736, 209897, 210050, 210225, 210376, 210544, 210711, 210870, 211029, 211185,
  211353, 211521, 211687, 211848, 212002, 212167, 212329, 212485, 212657, 212826, 212971, 213128, 213289, 213456,
  213629, 213779, 213929, 214087, 214261, 214429, 214595, 214763, 214922, 215076, 215250, 215403, 215581, 215745,
  215921, 216075, 216228, 216399, 216563, 216735, 216897, 217069, 217232, 217395, 217557, 217730, 217889, 218046,
  218210, 218362, 218531, 218700, 218861, 219025, 219182, 219346, 219503, 219674, 219843, 220011, 220167, 220326,
  220491, 220653, 220817, 220989, 221129, 221299, 221476, 221652, 221828, 221998, 222164, 222330, 222497, 222663,
  222846, 223016, 223172, 223345, 223494, 223653, 223826, 223993, 224169, 224333, 224497, 224671, 224845, 225010,
  225175, 225336, 225511, 225677, 225844, 226004, 226177, 226336, 226501
], [
  209154, 209434, 209709, 209981, 210265, 210546, 210833, 211100, 211388, 211682, 211954, 212231, 212506, 212804,
  213063, 213338, 213637, 213903, 214183, 214475, 214762, 215042, 215319, 215614, 215903, 216169, 216459, 216756,
  217043, 217326, 217613, 217899, 218168, 218445, 218745, 219021, 219292, 219577, 219872, 220151, 220435, 220712,
  221005, 221268, 221575, 221875, 222165, 222452, 222755, 223054, 223336, 223596, 223905, 224194, 224477, 224788,
  225069, 225353, 225653, 225936, 226217, 226502
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check11 : checkRow 2883584 2402 1387 209014 row11 = true := by
  decide +kernel

private def row12 : Row :=
  ⟨244069, [
  226666, 226838, 227011, 227190, 227366, 227519, 227667, 227848, 228034, 228189, 228369, 228543, 228702, 228856,
  229035, 229210, 229376, 229559, 229722, 229893, 230068, 230249, 230427, 230587, 230769, 230940, 231109, 231275,
  231457, 231622, 231788, 231959, 232131, 232300, 232473, 232645, 232830, 232992, 233151, 233322, 233494, 233663,
  233826, 233993, 234168, 234349, 234514, 234690, 234861, 235023, 235190, 235370, 235551, 235712, 235883, 236053,
  236223, 236405, 236560, 236733, 236896, 237059, 237228, 237403, 237582, 237758, 237927, 238098, 238260, 238441,
  238610, 238783, 238954, 239119, 239285, 239452, 239639, 239817, 239977, 240151, 240330, 240484, 240650, 240803,
  240982, 241136, 241331, 241513, 241690, 241852, 242034, 242208, 242378, 242554, 242735, 242907, 243067, 243244,
  243432, 243589, 243778, 243957
], [
  226792, 227097, 227397, 227656, 227978, 228260, 228556, 228836, 229147, 229433, 229734, 230028, 230336, 230623,
  230940, 231230, 231531, 231817, 232116, 232409, 232717, 233006, 233294, 233589, 233880, 234177, 234475, 234774,
  235062, 235367, 235665, 235953, 236256, 236544, 236846, 237118, 237421, 237731, 238028, 238305, 238614, 238916,
  239198, 239494, 239810, 240099, 240390, 240675, 240961, 241263, 241574, 241867, 242180, 242469, 242784, 243069,
  243381, 243677, 243985
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check12 : checkRow 3145728 2509 1449 226549 row12 = true := by
  decide +kernel

private def row13 : Row :=
  ⟨261378, [
  244121, 244308, 244487, 244654, 244829, 244999, 245172, 245352, 245523, 245700, 245880, 246064, 246243, 246415,
  246603, 246765, 246952, 247113, 247289, 247461, 247622, 247794, 247964, 248143, 248307, 248487, 248645, 248813,
  248987, 249154, 249328, 249486, 249668, 249847, 250010, 250184, 250356, 250544, 250705, 250883, 251072, 251241,
  251402, 251583, 251752, 251909, 252080, 252262, 252446, 252620, 252787, 252958, 253132, 253318, 253484, 253656,
  253837, 254017, 254192, 254366, 254548, 254732, 254914, 255079, 255252, 255425, 255603, 255779, 255972, 256147,
  256304, 256491, 256680, 256860, 257035, 257224, 257417, 257597, 257783, 257968, 258133, 258331, 258510, 258690,
  258871, 259054, 259222, 259397, 259578, 259745, 259923, 260089, 260254, 260433, 260623, 260786, 260972, 261155,
  261331
], [
  244294, 244599, 244894, 245196, 245505, 245809, 246125, 246423, 246729, 247038, 247333, 247621, 247910, 248224,
  248525, 248798, 249090, 249384, 249691, 249988, 250276, 250590, 250891, 251206, 251496, 251790, 252075, 252388,
  252687, 252983, 253301, 253588, 253902, 254205, 254517, 254835, 255125, 255427, 255736, 256047, 256345, 256668,
  256976, 257303, 257628, 257947, 258254, 258574, 258881, 259188, 259491, 259795, 260089, 260376, 260700, 261006,
  261318
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check13 : checkRow 3407872 2611 1508 244069 row13 = true := by
  decide +kernel

private def row14 : Row :=
  ⟨278737, [
  261514, 261695, 261889, 262088, 262255, 262428, 262606, 262796, 262964, 263163, 263343, 263525, 263707, 263874,
  264053, 264239, 264414, 264599, 264787, 264963, 265156, 265347, 265541, 265711, 265902, 266074, 266247, 266418,
  266596, 266791, 266982, 267162, 267340, 267499, 267668, 267852, 268034, 268195, 268386, 268574, 268755, 268930,
  269128, 269298, 269477, 269646, 269831, 270023, 270198, 270395, 270556, 270758, 270930, 271126, 271315, 271513,
  271694, 271868, 272066, 272234, 272412, 272591, 272789, 272965, 273152, 273342, 273515, 273692, 273879, 274064,
  274245, 274421, 274607, 274779, 274966, 275144, 275331, 275521, 275700, 275881, 276073, 276274, 276453, 276633,
  276804, 276981, 277184, 277375, 277548, 277735, 277920, 278102, 278291, 278483, 278670
], [
  261640, 261968, 262278, 262579, 262899, 263220, 263537, 263839, 264142, 264461, 264785, 265098, 265436, 265740,
  266057, 266356, 266673, 266999, 267309, 267590, 267908, 268202, 268528, 268851, 269166, 269466, 269774, 270101,
  270418, 270738, 271062, 271384, 271711, 272029, 272326, 272645, 272967, 273298, 273603, 273925, 274234, 274550,
  274850, 275167, 275496, 275815, 276137, 276465, 276775, 277089, 277417, 277734, 278049, 278372, 278708
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check14 : checkRow 3670016 2710 1565 261378 row14 = true := by
  decide +kernel

private def row15 : Row :=
  ⟨295947, [
  278855, 279026, 279217, 279407, 279603, 279785, 279978, 280151, 280337, 280520, 280697, 280882, 281052, 281240,
  281426, 281615, 281812, 281994, 282165, 282346, 282525, 282714, 282896, 283071, 283262, 283440, 283627, 283813,
  284004, 284190, 284377, 284559, 284757, 284942, 285130, 285316, 285512, 285707, 285903, 286090, 286296, 286479,
  286660, 286841, 287035, 287218, 287399, 287582, 287779, 287954, 288158, 288346, 288537, 288717, 288910, 289097,
  289284, 289475, 289664, 289850, 290031, 290236, 290424, 290613, 290790, 290970, 291154, 291330, 291525, 291714,
  291886, 292064, 292246, 292446, 292642, 292813, 293018, 293205, 293401, 293590, 293784, 293989, 294179, 294361,
  294545, 294732, 294921, 295108, 295310, 295506, 295707, 295897
], [
  279014, 279350, 279664, 280004, 280310, 280622, 280928, 281250, 281576, 281901, 282205, 282521, 282839, 283146,
  283474, 283796, 284120, 284444, 284772, 285096, 285425, 285771, 286094, 286440, 286758, 287076, 287394, 287718,
  288043, 288382, 288692, 289029, 289355, 289687, 289995, 290332, 290656, 290971, 291282, 291616, 291922, 292238,
  292569, 292893, 293228, 293566, 293910, 294243, 294556, 294874, 295219, 295553, 295893
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check15 : checkRow 3932160 2805 1620 278737 row15 = true := by
  decide +kernel

private def row16 : Row :=
  ⟨313085, [
  296081, 296262, 296457, 296644, 296846, 297038, 297225, 297411, 297596, 297797, 297991, 298172, 298357, 298554,
  298727, 298912, 299110, 299303, 299482, 299688, 299889, 300075, 300264, 300455, 300646, 300829, 301024, 301219,
  301392, 301591, 301775, 301960, 302140, 302335, 302521, 302707, 302911, 303117, 303293, 303487, 303684, 303868,
  304075, 304258, 304434, 304642, 304832, 305026, 305203, 305406, 305603, 305788, 305976, 306164, 306362, 306549,
  306734, 306927, 307114, 307314, 307498, 307720, 307900, 308096, 308295, 308486, 308677, 308874, 309050, 309244,
  309432, 309628, 309822, 310010, 310214, 310409, 310606, 310812, 311012, 311217, 311415, 311605, 311798, 312011,
  312214, 312412, 312600, 312802, 313004
], [
  296212, 296544, 296883, 297213, 297535, 297871, 298197, 298518, 298831, 299176, 299492, 299848, 300169, 300502,
  300824, 301157, 301479, 301805, 302123, 302449, 302778, 303135, 303459, 303787, 304131, 304438, 304786, 305111,
  305454, 305778, 306104, 306436, 306759, 307094, 307426, 307778, 308108, 308450, 308777, 309105, 309432, 309771,
  310104, 310447, 310799, 311150, 311489, 311828, 312187, 312528, 312864
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check16 : checkRow 4194304 2897 1673 295947 row16 = true := by
  decide +kernel

private def row17 : Row :=
  ⟨330177, [
  313196, 313397, 313587, 313788, 313985, 314172, 314368, 314572, 314763, 314973, 315175, 315371, 315559, 315760,
  315948, 316142, 316353, 316535, 316726, 316919, 317111, 317304, 317495, 317690, 317887, 318075, 318269, 318453,
  318657, 318849, 319057, 319242, 319450, 319650, 319833, 320045, 320248, 320453, 320634, 320832, 321029, 321230,
  321432, 321626, 321815, 322025, 322230, 322414, 322607, 322809, 323013, 323219, 323415, 323602, 323812, 324004,
  324211, 324397, 324588, 324795, 324988, 325190, 325374, 325585, 325782, 325972, 326153, 326349, 326552, 326750,
  326965, 327159, 327365, 327555, 327770, 327970, 328191, 328378, 328572, 328786, 328979, 329184, 329380, 329575,
  329769, 329969
], [
  313207, 313553, 313888, 314225, 314566, 314903, 315268, 315597, 315931, 316279, 316606, 316939, 317277, 317600,
  317949, 318279, 318614, 318957, 319283, 319647, 319974, 320331, 320663, 321006, 321351, 321694, 322044, 322387,
  322715, 323077, 323416, 323761, 324106, 324440, 324777, 325132, 325460, 325812, 326125, 326474, 326813, 327173,
  327523, 327884, 328244, 328572, 328928, 329281, 329614, 329958
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check17 : checkRow 4456448 2986 1724 313085 row17 = true := by
  decide +kernel

private def row18 : Row :=
  ⟨347259, [
  330177, 330380, 330568, 330777, 330972, 331192, 331391, 331582, 331793, 331985, 332179, 332375, 332573, 332761,
  332979, 333169, 333377, 333577, 333757, 333969, 334159, 334370, 334564, 334765, 334954, 335149, 335357, 335562,
  335783, 335980, 336171, 336377, 336573, 336786, 336985, 337170, 337375, 337576, 337791, 338013, 338200, 338392,
  338595, 338803, 339006, 339200, 339412, 339612, 339823, 340028, 340234, 340418, 340622, 340840, 341039, 341251,
  341468, 341674, 341888, 342112, 342300, 342506, 342700, 342898, 343101, 343300, 343515, 343715, 343917, 344127,
  344329, 344533, 344733, 344944, 345144, 345351, 345560, 345773, 345966, 346178, 346399, 346596, 346793, 347007,
  347226
], [
  330314, 330655, 330999, 331360, 331699, 332043, 332382, 332721, 333077, 333429, 333756, 334103, 334454, 334805,
  335134, 335489, 335848, 336193, 336536, 336901, 337230, 337582, 337960, 338294, 338643, 338997, 339339, 339692,
  340056, 340400, 340756, 341116, 341482, 341850, 342215, 342570, 342900, 343252, 343612, 343965, 344319, 344672,
  345036, 345381, 345744, 346100, 346468, 346804, 347179
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check18 : checkRow 4718592 3072 1774 330177 row18 = true := by
  decide +kernel

private def row19 : Row :=
  ⟨364195, [
  347414, 347640, 347847, 348064, 348259, 348450, 348658, 348856, 349065, 349260, 349457, 349662, 349879, 350075,
  350291, 350503, 350703, 350895, 351102, 351318, 351509, 351705, 351914, 352130, 352348, 352543, 352740, 352947,
  353167, 353370, 353568, 353773, 353988, 354206, 354403, 354616, 354821, 355020, 355227, 355416, 355627, 355839,
  356037, 356244, 356463, 356677, 356876, 357082, 357303, 357500, 357719, 357923, 358119, 358335, 358542, 358746,
  358956, 359158, 359363, 359574, 359784, 359978, 360182, 360388, 360596, 360801, 361005, 361214, 361425, 361641,
  361868, 362065, 362273, 362492, 362692, 362909, 363117, 363321, 363532, 363740, 363954, 364158
], [
  347532, 347906, 348257, 348609, 348950, 349298, 349648, 350002, 350373, 350721, 351078, 351429, 351773, 352141,
  352494, 352846, 353212, 353563, 353925, 354288, 354649, 354997, 355344, 355706, 356062, 356422, 356781, 357154,
  357506, 357876, 358224, 358577, 358944, 359295, 359669, 360015, 360361, 360722, 361082, 361439, 361822, 362177,
  362542, 362911, 363270, 363630, 363998
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check19 : checkRow 4980736 3157 1823 347259 row19 = true := by
  decide +kernel

private def row20 : Row :=
  ⟨381113, [
  364380, 364596, 364813, 365028, 365220, 365433, 365651, 365857, 366069, 366292, 366484, 366698, 366892, 367095,
  367323, 367531, 367744, 367949, 368171, 368388, 368587, 368788, 369007, 369210, 369416, 369629, 369839, 370060,
  370271, 370481, 370695, 370919, 371110, 371320, 371539, 371740, 371961, 372160, 372374, 372576, 372799, 373021,
  373239, 373457, 373665, 373874, 374078, 374288, 374503, 374700, 374912, 375133, 375340, 375551, 375764, 375978,
  376192, 376407, 376616, 376838, 377047, 377252, 377468, 377691, 377894, 378113, 378334, 378552, 378755, 378958,
  379176, 379387, 379599, 379808, 380018, 380221, 380445, 380655, 380874, 381090
], [
  364367, 364752, 365105, 365463, 365833, 366200, 366559, 366907, 367272, 367647, 368008, 368388, 368728, 369095,
  369452, 369821, 370196, 370561, 370943, 371293, 371656, 372023, 372382, 372744, 373120, 373497, 373867, 374221,
  374583, 374952, 375317, 375681, 376058, 376428, 376795, 377153, 377527, 377899, 378278, 378653, 379005, 379376,
  379740, 380109, 380476, 380851
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check20 : checkRow 5242880 3239 1870 364195 row20 = true := by
  decide +kernel

private def row21 : Row :=
  ⟨397906, [
  381314, 381514, 381721, 381943, 382140, 382353, 382555, 382762, 382985, 383218, 383434, 383628, 383834, 384050,
  384266, 384468, 384684, 384894, 385124, 385356, 385564, 385768, 385983, 386203, 386421, 386621, 386844, 387055,
  387273, 387480, 387699, 387919, 388130, 388343, 388554, 388769, 388985, 389205, 389422, 389638, 389845, 390051,
  390267, 390486, 390695, 390900, 391123, 391338, 391548, 391758, 391976, 392198, 392404, 392622, 392840, 393074,
  393284, 393515, 393747, 393964, 394164, 394381, 394610, 394839, 395063, 395269, 395488, 395714, 395912, 396123,
  396348, 396568, 396782, 397005, 397228, 397438, 397649, 397864
], [
  381228, 381587, 381959, 382310, 382666, 383054, 383435, 383777, 384146, 384516, 384884, 385267, 385649, 386011,
  386382, 386750, 387126, 387491, 387872, 388242, 388601, 388981, 389358, 389728, 390093, 390458, 390826, 391205,
  391573, 391942, 392320, 392691, 393081, 393460, 393856, 394215, 394600, 394989, 395367, 395744, 396095, 396491,
  396863, 397246, 397618
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check21 : checkRow 5505024 3319 1916 381113 row21 = true := by
  decide +kernel

private def row22 : Row :=
  ⟨414771, [
  398066, 398300, 398507, 398716, 398940, 399146, 399364, 399589, 399796, 400017, 400232, 400464, 400696, 400895,
  401118, 401341, 401553, 401761, 401983, 402206, 402408, 402637, 402860, 403087, 403311, 403530, 403744, 403958,
  404170, 404387, 404610, 404826, 405051, 405286, 405516, 405740, 405958, 406192, 406404, 406626, 406845, 407072,
  407305, 407535, 407759, 407986, 408209, 408428, 408655, 408871, 409097, 409324, 409539, 409753, 409978, 410189,
  410420, 410639, 410853, 411068, 411284, 411509, 411717, 411946, 412171, 412396, 412609, 412826, 413046, 413277,
  413512, 413727, 413951, 414177, 414408, 414641
], [
  397976, 398364, 398716, 399093, 399464, 399848, 400219, 400614, 400996, 401375, 401729, 402115, 402487, 402873,
  403259, 403649, 404009, 404387, 404767, 405147, 405560, 405939, 406332, 406713, 407096, 407501, 407892, 408281,
  408667, 409048, 409432, 409806, 410185, 410573, 410948, 411319, 411701, 412100, 412472, 412849, 413237, 413641,
  414023, 414415
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check22 : checkRow 5767168 3397 1961 397906 row22 = true := by
  decide +kernel

private def row23 : Row :=
  ⟨431502, [
  414873, 415069, 415276, 415493, 415722, 415930, 416166, 416388, 416617, 416829, 417051, 417262, 417501, 417723,
  417946, 418159, 418366, 418605, 418827, 419047, 419285, 419513, 419728, 419959, 420181, 420415, 420625, 420850,
  421077, 421294, 421517, 421743, 421975, 422190, 422417, 422651, 422869, 423098, 423318, 423550, 423785, 424001,
  424226, 424453, 424660, 424882, 425096, 425326, 425565, 425792, 426024, 426238, 426458, 426686, 426884, 427119,
  427339, 427571, 427801, 428030, 428250, 428472, 428696, 428925, 429151, 429389, 429606, 429849, 430068, 430304,
  430524, 430746, 430996, 431220, 431444
], [
  414814, 415165, 415547, 415921, 416321, 416715, 417082, 417475, 417856, 418242, 418621, 419006, 419410, 419792,
  420184, 420575, 420954, 421339, 421730, 422113, 422511, 422899, 423285, 423692, 424080, 424467, 424834, 425207,
  425623, 426022, 426400, 426777, 427161, 427556, 427950, 428337, 428718, 429123, 429512, 429911, 430318, 430693,
  431111
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check23 : checkRow 6029312 3473 2005 414771 row23 = true := by
  decide +kernel

private def row24 : Row :=
  ⟨448182, [
  431672, 431917, 432155, 432395, 432622, 432841, 433050, 433293, 433515, 433750, 433982, 434218, 434439, 434653,
  434887, 435096, 435336, 435562, 435793, 436006, 436231, 436463, 436673, 436897, 437110, 437344, 437566, 437781,
  438009, 438239, 438468, 438697, 438928, 439156, 439375, 439607, 439839, 440074, 440301, 440520, 440734, 440962,
  441194, 441414, 441656, 441892, 442117, 442351, 442579, 442806, 443030, 443254, 443481, 443712, 443943, 444174,
  444397, 444626, 444871, 445108, 445330, 445564, 445783, 446020, 446251, 446477, 446713, 446942, 447172, 447397,
  447630, 447866, 448089
], [
  431502, 431910, 432327, 432711, 433099, 433495, 433901, 434283, 434674, 435070, 435453, 435855, 436240, 436617,
  436999, 437393, 437773, 438162, 438564, 438958, 439350, 439753, 440153, 440536, 440919, 441318, 441719, 442118,
  442517, 442910, 443302, 443699, 444091, 444488, 444898, 445301, 445696, 446096, 446490, 446897, 447293, 447693,
  448082
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check24 : checkRow 6291456 3548 2048 431502 row24 = true := by
  decide +kernel

private def row25 : Row :=
  ⟨464881, [
  448322, 448548, 448799, 449019, 449250, 449484, 449716, 449953, 450200, 450433, 450654, 450886, 451116, 451349,
  451590, 451819, 452059, 452301, 452531, 452748, 452983, 453208, 453433, 453656, 453899, 454129, 454353, 454583,
  454811, 455035, 455271, 455502, 455734, 455970, 456198, 456423, 456650, 456877, 457122, 457362, 457594, 457825,
  458065, 458306, 458553, 458772, 459020, 459250, 459482, 459720, 459956, 460179, 460414, 460655, 460888, 461130,
  461383, 461605, 461825, 462067, 462294, 462529, 462756, 462990, 463223, 463440, 463663, 463918, 464149, 464395,
  464627, 464859
], [
  448480, 448896, 449296, 449696, 450116, 450517, 450904, 451314, 451719, 452131, 452539, 452925, 453321, 453714,
  454123, 454519, 454900, 455307, 455712, 456111, 456504, 456898, 457308, 457723, 458140, 458557, 458953, 459366,
  459770, 460170, 460580, 460983, 461415, 461801, 462204, 462609, 463008, 463389, 463801, 464211, 464628
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check25 : checkRow 6553600 3621 2091 448182 row25 = true := by
  decide +kernel

private def row26 : Row :=
  ⟨481615, [
  465108, 465339, 465570, 465805, 466041, 466270, 466503, 466753, 466980, 467213, 467461, 467704, 467956, 468203,
  468431, 468664, 468896, 469137, 469389, 469618, 469856, 470101, 470320, 470545, 470788, 471029, 471256, 471500,
  471741, 471967, 472198, 472436, 472681, 472925, 473159, 473404, 473654, 473897, 474114, 474359, 474605, 474836,
  475080, 475304, 475544, 475765, 476016, 476245, 476488, 476723, 476960, 477199, 477427, 477659, 477907, 478153,
  478385, 478637, 478886, 479131, 479377, 479619, 479864, 480099, 480340, 480571, 480791, 481022, 481266, 481510
], [
  465033, 465439, 465847, 466255, 466671, 467063, 467495, 467919, 468337, 468738, 469147, 469564, 469979, 470383,
  470785, 471192, 471611, 472007, 472416, 472841, 473237, 473682, 474073, 474507, 474902, 475314, 475717, 476127,
  476548, 476952, 477357, 477769, 478186, 478614, 479035, 479459, 479884, 480298, 480687, 481078, 481511
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check26 : checkRow 6815744 3693 2132 464881 row26 = true := by
  decide +kernel

private def row27 : Row :=
  ⟨498177, [
  481751, 481986, 482225, 482481, 482708, 482950, 483205, 483447, 483690, 483924, 484158, 484384, 484633, 484848,
  485079, 485325, 485550, 485800, 486040, 486278, 486517, 486762, 486991, 487239, 487475, 487720, 487939, 488186,
  488418, 488658, 488904, 489138, 489389, 489630, 489862, 490109, 490344, 490581, 490830, 491067, 491299, 491543,
  491780, 492030, 492271, 492529, 492761, 492995, 493239, 493487, 493722, 493971, 494217, 494454, 494691, 494936,
  495192, 495433, 495668, 495901, 496147, 496385, 496613, 496871, 497115, 497355, 497596, 497837, 498074
], [
  481921, 482347, 482753, 483192, 483608, 484028, 484421, 484818, 485219, 485633, 486053, 486469, 486886, 487300,
  487719, 488117, 488531, 488942, 489373, 489786, 490204, 490610, 491039, 491437, 491858, 492282, 492703, 493109,
  493544, 493966, 494386, 494799, 495232, 495648, 496060, 496466, 496893, 497318, 497730, 498139
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check27 : checkRow 7077888 3763 2173 481615 row27 = true := by
  decide +kernel

private def row28 : Row :=
  ⟨514705, [
  498308, 498539, 498785, 499032, 499280, 499523, 499762, 500014, 500242, 500509, 500752, 501004, 501220, 501469,
  501704, 501943, 502191, 502423, 502663, 502915, 503156, 503402, 503654, 503894, 504138, 504372, 504625, 504879,
  505134, 505375, 505608, 505847, 506080, 506315, 506545, 506817, 507061, 507310, 507556, 507788, 508016, 508265,
  508499, 508746, 508986, 509232, 509479, 509723, 509948, 510205, 510450, 510686, 510948, 511196, 511446, 511698,
  511949, 512187, 512425, 512674, 512910, 513148, 513393, 513631, 513885, 514125, 514388, 514641
], [
  498543, 498969, 499396, 499816, 500237, 500677, 501101, 501502, 501912, 502327, 502743, 503181, 503602, 504029,
  504447, 504881, 505314, 505725, 506127, 506529, 506981, 507403, 507820, 508240, 508663, 509060, 509495, 509906,
  510329, 510753, 511194, 511631, 512065, 512465, 512890, 513301, 513717, 514162, 514603
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check28 : checkRow 7340032 3832 2213 498177 row28 = true := by
  decide +kernel

private def row29 : Row :=
  ⟨531252, [
  514891, 515155, 515401, 515626, 515873, 516114, 516389, 516630, 516868, 517104, 517359, 517605, 517853, 518112,
  518353, 518597, 518842, 519089, 519345, 519584, 519833, 520083, 520338, 520583, 520836, 521083, 521319, 521562,
  521820, 522071, 522326, 522572, 522815, 523050, 523288, 523539, 523777, 524025, 524280, 524527, 524769, 525017,
  525247, 525520, 525750, 526012, 526254, 526483, 526726, 526983, 527237, 527486, 527736, 527997, 528251, 528483,
  528747, 528976, 529220, 529476, 529735, 530001, 530262, 530510, 530755, 531002
], [
  515044, 515471, 515882, 516326, 516745, 517161, 517597, 518031, 518464, 518885, 519320, 519733, 520177, 520612,
  521046, 521455, 521885, 522329, 522751, 523183, 523589, 524015, 524441, 524866, 525287, 525724, 526170, 526571,
  527004, 527431, 527871, 528313, 528748, 529166, 529601, 530055, 530493, 530925
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check29 : checkRow 7602176 3900 2252 514705 row29 = true := by
  decide +kernel

private def row30 : Row :=
  ⟨547712, [
  531266, 531498, 531757, 532012, 532276, 532526, 532779, 533032, 533276, 533526, 533742, 534017, 534267, 534522,
  534765, 535019, 535268, 535510, 535770, 536021, 536275, 536538, 536783, 537019, 537264, 537521, 537766, 538014,
  538272, 538528, 538787, 539047, 539288, 539533, 539777, 540029, 540284, 540532, 540779, 541025, 541280, 541533,
  541779, 542020, 542264, 542525, 542783, 543022, 543286, 543553, 543817, 544067, 544318, 544562, 544806, 545046,
  545305, 545545, 545801, 546039, 546290, 546535, 546797, 547047, 547299, 547573
], [
  531353, 531789, 532234, 532666, 533118, 533536, 533958, 534401, 534825, 535263, 535704, 536134, 536582, 536999,
  537431, 537857, 538306, 538736, 539179, 539614, 540042, 540477, 540904, 541343, 541768, 542185, 542646, 543064,
  543533, 543973, 544413, 544831, 545258, 545682, 546111, 546537, 546973, 547431
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check30 : checkRow 7864320 3966 2290 531252 row30 = true := by
  decide +kernel

private def row31 : Row :=
  ⟨564163, [
  547841, 548081, 548335, 548570, 548820, 549059, 549332, 549593, 549850, 550111, 550354, 550612, 550851, 551120,
  551388, 551637, 551885, 552144, 552385, 552648, 552918, 553176, 553441, 553677, 553925, 554190, 554451, 554711,
  554969, 555232, 555477, 555728, 555972, 556222, 556472, 556733, 556987, 557241, 557503, 557780, 558013, 558267,
  558526, 558785, 559043, 559294, 559556, 559810, 560067, 560316, 560569, 560816, 561074, 561351, 561613, 561877,
  562129, 562387, 562621, 562877, 563126, 563383, 563653, 563910
], [
  547893, 548318, 548742, 549175, 549638, 550081, 550513, 550943, 551405, 551833, 552268, 552722, 553176, 553613,
  554046, 554506, 554950, 555392, 555824, 556259, 556696, 557137, 557587, 558023, 558469, 558916, 559356, 559804,
  560244, 560680, 561124, 561593, 562045, 562470, 562904, 563345, 563796
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check31 : checkRow 8126464 4032 2328 547712 row31 = true := by
  decide +kernel

private def row32 : Row :=
  ⟨580619, [
  564163, 564426, 564678, 564939, 565185, 565447, 565707, 565962, 566216, 566471, 566721, 566978, 567232, 567479,
  567719, 567976, 568243, 568501, 568767, 569021, 569263, 569527, 569789, 570047, 570323, 570577, 570842, 571095,
  571359, 571609, 571881, 572138, 572403, 572667, 572940, 573190, 573455, 573718, 573975, 574230, 574498, 574758,
  575013, 575257, 575528, 575802, 576075, 576344, 576586, 576845, 577101, 577362, 577624, 577882, 578159, 578424,
  578685, 578937, 579200, 579445, 579713, 579981, 580230, 580472
], [
  564244, 564685, 565132, 565568, 566024, 566466, 566897, 567340, 567754, 568210, 568663, 569094, 569544, 570005,
  570456, 570917, 571361, 571808, 572265, 572730, 573176, 573627, 574082, 574539, 574979, 575412, 575892, 576359,
  576793, 577245, 577694, 578157, 578614, 579059, 579497, 579964, 580393
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check32 : checkRow 8388608 4096 2365 564163 row32 = true := by
  decide +kernel

private def row33 : Row :=
  ⟨597016, [
  580754, 581037, 581292, 581546, 581811, 582074, 582308, 582565, 582840, 583099, 583367, 583625, 583894, 584158,
  584412, 584683, 584955, 585214, 585485, 585748, 586001, 586260, 586526, 586778, 587038, 587301, 587577, 587847,
  588117, 588374, 588630, 588892, 589174, 589425, 589682, 589944, 590204, 590454, 590719, 590987, 591236, 591489,
  591778, 592035, 592283, 592551, 592806, 593078, 593342, 593592, 593855, 594103, 594358, 594641, 594906, 595164,
  595428, 595677, 595955, 596220, 596464, 596725, 597000
], [
  580863, 581326, 581770, 582201, 582651, 583113, 583567, 584019, 584479, 584951, 585405, 585867, 586304, 586750,
  587193, 587673, 588145, 588592, 589057, 589502, 589950, 590407, 590842, 591296, 591768, 592207, 592651, 593117,
  593561, 594006, 594454, 594928, 595371, 595828, 596289, 596727
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check33 : checkRow 8650752 4160 2402 580619 row33 = true := by
  decide +kernel

private def row34 : Row :=
  ⟨613334, [
  597273, 597536, 597813, 598086, 598343, 598615, 598878, 599138, 599396, 599674, 599920, 600169, 600447, 600705,
  600963, 601224, 601502, 601779, 602041, 602316, 602579, 602817, 603074, 603332, 603587, 603855, 604120, 604379,
  604645, 604909, 605173, 605455, 605696, 605966, 606225, 606493, 606762, 607027, 607293, 607554, 607826, 608108,
  608369, 608623, 608910, 609182, 609428, 609679, 609956, 610197, 610476, 610741, 611016, 611299, 611569, 611828,
  612084, 612349, 612608, 612885, 613148
], [
  597205, 597670, 598137, 598597, 599045, 599516, 599950, 600412, 600856, 601310, 601795, 602263, 602694, 603138,
  603584, 604051, 604499, 604959, 605437, 605873, 606327, 606792, 607244, 607718, 608191, 608637, 609122, 609558,
  610016, 610469, 610930, 611414, 611873, 612317, 612782, 613247
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check34 : checkRow 8912896 4223 2438 597016 row34 = true := by
  decide +kernel

private def row35 : Row :=
  ⟨629686, [
  613413, 613698, 613963, 614238, 614502, 614780, 615042, 615292, 615563, 615855, 616108, 616392, 616665, 616941,
  617210, 617473, 617748, 618006, 618292, 618570, 618820, 619083, 619355, 619626, 619891, 620160, 620420, 620681,
  620957, 621238, 621511, 621772, 622050, 622311, 622564, 622844, 623104, 623378, 623658, 623909, 624201, 624470,
  624743, 625013, 625293, 625561, 625823, 626081, 626349, 626623, 626899, 627155, 627428, 627689, 627957, 628237,
  628506, 628771, 629029, 629300, 629559
], [
  613717, 614185, 614654, 615115, 615572, 616049, 616526, 616999, 617462, 617920, 618393, 618857, 619321, 619786,
  620251, 620701, 621187, 621643, 622124, 622564, 623039, 623502, 623970, 624452, 624926, 625393, 625852, 626307,
  626788, 627245, 627704, 628172, 628647, 629102, 629556
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check35 : checkRow 9175040 4284 2474 613334 row35 = true := by
  decide +kernel

private def row36 : Row :=
  ⟨646005, [
  629829, 630110, 630374, 630658, 630905, 631173, 631443, 631720, 631992, 632256, 632524, 632796, 633069, 633340,
  633605, 633889, 634169, 634440, 634705, 634976, 635244, 635504, 635795, 636053, 636325, 636611, 636870, 637150,
  637419, 637682, 637958, 638233, 638510, 638813, 639101, 639371, 639637, 639912, 640178, 640446, 640710, 640992,
  641254, 641541, 641811, 642079, 642343, 642617, 642913, 643178, 643454, 643728, 644005, 644287, 644553, 644835,
  645101, 645380, 645647, 645917
], [
  630028, 630506, 630950, 631416, 631897, 632362, 632829, 633304, 633766, 634248, 634715, 635177, 635649, 636120,
  636598, 637072, 637537, 637998, 638482, 638997, 639464, 639933, 640391, 640869, 641344, 641818, 642278, 642761,
  643236, 643714, 644205, 644664, 645146, 645614
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check36 : checkRow 9437184 4345 2509 629686 row36 = true := by
  decide +kernel

private def row37 : Row :=
  ⟨662226, [
  646176, 646450, 646723, 646994, 647256, 647541, 647820, 648095, 648389, 648652, 648941, 649207, 649477, 649749,
  650018, 650287, 650554, 650825, 651099, 651376, 651648, 651937, 652207, 652490, 652780, 653036, 653306, 653605,
  653868, 654154, 654423, 654694, 654948, 655228, 655493, 655768, 656052, 656330, 656596, 656876, 657138, 657415,
  657682, 657967, 658257, 658523, 658798, 659064, 659328, 659613, 659882, 660152, 660430, 660725, 661002, 661270,
  661540, 661824, 662086
], [
  646068, 646547, 647016, 647479, 647978, 648461, 648940, 649405, 649883, 650337, 650802, 651277, 651752, 652247,
  652737, 653191, 653695, 654170, 654635, 655086, 655558, 656045, 656514, 656987, 657458, 657943, 658423, 658896,
  659355, 659835, 660312, 660798, 661278, 661752, 662220
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check37 : checkRow 9699328 4405 2543 646005 row37 = true := by
  decide +kernel

private def row38 : Row :=
  ⟨678426, [
  662362, 662637, 662911, 663190, 663456, 663732, 663985, 664274, 664545, 664819, 665091, 665377, 665649, 665934,
  666226, 666492, 666779, 667062, 667340, 667628, 667906, 668184, 668471, 668755, 669011, 669296, 669578, 669866,
  670139, 670416, 670695, 670972, 671245, 671527, 671800, 672087, 672366, 672643, 672909, 673202, 673490, 673770,
  674068, 674326, 674612, 674881, 675157, 675431, 675709, 675981, 676264, 676526, 676801, 677077, 677359, 677629,
  677902, 678172
], [
  662700, 663180, 663640, 664104, 664581, 665064, 665550, 666039, 666515, 667009, 667502, 667985, 668473, 668941,
  669432, 669920, 670397, 670888, 671363, 671842, 672329, 672810, 673290, 673788, 674273, 674756, 675227, 675709,
  676195, 676641, 677129, 677608, 678077
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check38 : checkRow 9961472 4464 2578 662226 row38 = true := by
  decide +kernel

private def row39 : Row :=
  ⟨694716, [
  678471, 678766, 679043, 679317, 679592, 679877, 680146, 680441, 680724, 681016, 681313, 681593, 681873, 682134,
  682416, 682705, 682981, 683252, 683526, 683816, 684074, 684371, 684652, 684939, 685230, 685505, 685806, 686054,
  686338, 686622, 686905, 687188, 687474, 687765, 688031, 688308, 688605, 688883, 689187, 689472, 689747, 690017,
  690322, 690606, 690890, 691173, 691457, 691736, 692015, 692309, 692581, 692876, 693153, 693436, 693738, 694018,
  694302, 694582
], [
  678581, 679076, 679548, 680037, 680520, 681025, 681515, 682006, 682483, 682976, 683444, 683924, 684419, 684909,
  685404, 685903, 686369, 686859, 687342, 687844, 688313, 688818, 689325, 689812, 690305, 690798, 691293, 691783,
  692272, 692760, 693255, 693760, 694251
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check39 : checkRow 10223616 4522 2611 678426 row39 = true := by
  decide +kernel

private def row40 : Row :=
  ⟨710976, [
  694862, 695173, 695440, 695728, 696016, 696300, 696592, 696866, 697145, 697413, 697700, 697978, 698262, 698565,
  698847, 699142, 699419, 699712, 699997, 700275, 700560, 700834, 701129, 701408, 701683, 701972, 702257, 702537,
  702826, 703097, 703392, 703686, 703967, 704245, 704532, 704839, 705110, 705393, 705685, 705963, 706267, 706574,
  706856, 707149, 707438, 707728, 708001, 708292, 708585, 708882, 709180, 709462, 709744, 710023, 710301, 710600,
  710865
], [
  694737, 695241, 695730, 696231, 696720, 697207, 697678, 698171, 698682, 699170, 699673, 700166, 700650, 701143,
  701631, 702122, 702608, 703094, 703603, 704087, 704578, 705085, 705586, 706070, 706601, 707099, 707599, 708091,
  708596, 709119, 709600, 710097, 710593
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check40 : checkRow 10485760 4580 2644 694716 row40 = true := by
  decide +kernel

private def row41 : Row :=
  ⟨727128, [
  711168, 711445, 711732, 712002, 712276, 712554, 712860, 713139, 713414, 713701, 713986, 714276, 714568, 714860,
  715141, 715418, 715699, 715983, 716277, 716570, 716882, 717162, 717456, 717729, 718030, 718322, 718611, 718891,
  719163, 719442, 719740, 720022, 720326, 720623, 720904, 721187, 721472, 721768, 722065, 722346, 722647, 722928,
  723236, 723522, 723806, 724096, 724396, 724679, 724945, 725242, 725532, 725821, 726111, 726400, 726696, 726973
], [
  711079, 711558, 712058, 712523, 713027, 713506, 714008, 714510, 715025, 715502, 715987, 716491, 717013, 717512,
  718015, 718521, 719003, 719478, 719984, 720501, 721006, 721493, 722015, 722505, 723009, 723522, 724014, 724526,
  725003, 725515, 726002, 726512, 727012
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check41 : checkRow 10747904 4637 2677 710976 row41 = true := by
  decide +kernel

private def row42 : Row :=
  ⟨743287, [
  727256, 727531, 727823, 728111, 728401, 728683, 728980, 729277, 729563, 729865, 730164, 730455, 730739, 731031,
  731334, 731628, 731910, 732211, 732513, 732804, 733088, 733394, 733684, 733978, 734232, 734506, 734794, 735081,
  735377, 735685, 735975, 736268, 736561, 736856, 737148, 737462, 737747, 738054, 738338, 738626, 738912, 739208,
  739495, 739782, 740069, 740358, 740645, 740933, 741223, 741517, 741811, 742126, 742409, 742704, 742989, 743263
], [
  727491, 727996, 728495, 728991, 729508, 730007, 730528, 731023, 731548, 732034, 732561, 733062, 733587, 734070,
  734540, 735039, 735537, 736053, 736575, 737073, 737606, 738117, 738613, 739130, 739621, 740122, 740617, 741110,
  741627, 742153, 742644, 743139
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check42 : checkRow 11010048 4693 2710 727128 row42 = true := by
  decide +kernel

private def row43 : Row :=
  ⟨759401, [
  743556, 743829, 744138, 744429, 744740, 745012, 745304, 745584, 745892, 746177, 746475, 746787, 747065, 747359,
  747632, 747926, 748237, 748528, 748815, 749112, 749396, 749689, 749976, 750260, 750546, 750849, 751142, 751447,
  751733, 752023, 752326, 752621, 752917, 753190, 753472, 753784, 754075, 754365, 754678, 754984, 755284, 755577,
  755879, 756178, 756458, 756749, 757041, 757341, 757645, 757914, 758206, 758496, 758796, 759099
], [
  743630, 744142, 744669, 745145, 745659, 746160, 746695, 747185, 747674, 748201, 748704, 749199, 749713, 750211,
  750710, 751234, 751732, 752234, 752755, 753251, 753756, 754257, 754801, 755318, 755840, 756336, 756828, 757360,
  757856, 758353, 758877, 759399
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check43 : checkRow 11272192 4749 2742 743287 row43 = true := by
  decide +kernel

private def row44 : Row :=
  ⟨775549, [
  759405, 759709, 760035, 760316, 760616, 760905, 761202, 761505, 761792, 762077, 762378, 762687, 762988, 763274,
  763569, 763871, 764200, 764498, 764813, 765117, 765404, 765682, 765956, 766250, 766552, 766869, 767162, 767453,
  767759, 768052, 768322, 768620, 768925, 769222, 769523, 769845, 770119, 770420, 770715, 771012, 771301, 771591,
  771910, 772201, 772494, 772800, 773092, 773388, 773659, 773974, 774265, 774558, 774883, 775182, 775467
], [
  759942, 760448, 760952, 761478, 761977, 762491, 763012, 763510, 764050, 764600, 765124, 765613, 766098, 766619,
  767153, 767672, 768173, 768670, 769194, 769725, 770226, 770744, 771243, 771765, 772276, 772802, 773314, 773818,
  774318, 774862, 775378
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check44 : checkRow 11534336 4803 2774 759401 row44 = true := by
  decide +kernel

private def row45 : Row :=
  ⟨791652, [
  775780, 776089, 776389, 776678, 776976, 777273, 777578, 777864, 778159, 778436, 778727, 779030, 779334, 779640,
  779953, 780240, 780546, 780858, 781157, 781446, 781745, 782045, 782355, 782645, 782942, 783243, 783554, 783853,
  784151, 784450, 784760, 785066, 785381, 785689, 785984, 786273, 786578, 786861, 787184, 787479, 787773, 788065,
  788357, 788649, 788962, 789275, 789559, 789856, 790146, 790446, 790754, 791053, 791354
], [
  775897, 776430, 776940, 777449, 777958, 778452, 778974, 779496, 780029, 780544, 781067, 781575, 782100, 782621,
  783141, 783690, 784186, 784713, 785254, 785781, 786283, 786790, 787326, 787851, 788347, 788871, 789389, 789912,
  790420, 790944, 791466
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check45 : checkRow 11796480 4858 2805 775549 row45 = true := by
  decide +kernel

private def row46 : Row :=
  ⟨807738, [
  791670, 791990, 792278, 792575, 792880, 793164, 793465, 793756, 794043, 794346, 794663, 794965, 795273, 795585,
  795877, 796163, 796474, 796792, 797092, 797403, 797698, 798002, 798297, 798589, 798899, 799191, 799501, 799802,
  800088, 800393, 800681, 801002, 801324, 801623, 801919, 802230, 802544, 802839, 803135, 803429, 803729, 804039,
  804337, 804641, 804954, 805260, 805555, 805863, 806168, 806486, 806786, 807106, 807430, 807730
], [
  792013, 792519, 793036, 793561, 794055, 794585, 795118, 795643, 796145, 796682, 797233, 797741, 798256, 798789,
  799294, 799818, 800335, 800860, 801402, 801920, 802472, 802979, 803484, 804018, 804539, 805078, 805596, 806133,
  806656, 807221
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check46 : checkRow 12058624 4911 2836 791652 row46 = true := by
  decide +kernel

private def row47 : Row :=
  ⟨823749, [
  808037, 808317, 808622, 808903, 809208, 809514, 809824, 810140, 810471, 810793, 811086, 811401, 811702, 811991,
  812305, 812611, 812912, 813232, 813546, 813854, 814151, 814465, 814760, 815056, 815372, 815675, 815977, 816288,
  816604, 816884, 817197, 817513, 817821, 818122, 818422, 818703, 818989, 819303, 819605, 819930, 820254, 820551,
  820844, 821134, 821456, 821753, 822070, 822364, 822660, 822967, 823272, 823578
], [
  807747, 808262, 808777, 809290, 809819, 810381, 810928, 811459, 811971, 812502, 813034, 813586, 814106, 814631,
  815150, 815682, 816218, 816740, 817262, 817814, 818335, 818829, 819345, 819895, 820441, 820949, 821481, 822016,
  822531, 823057, 823582
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check47 : checkRow 12320768 4965 2866 807738 row47 = true := by
  decide +kernel

private def row48 : Row :=
  ⟨839845, [
  823889, 824209, 824507, 824817, 825125, 825450, 825744, 826060, 826363, 826679, 826989, 827296, 827594, 827908,
  828195, 828504, 828811, 829116, 829424, 829750, 830064, 830355, 830660, 830983, 831279, 831589, 831910, 832229,
  832546, 832840, 833173, 833484, 833798, 834097, 834417, 834725, 835035, 835344, 835664, 835975, 836284, 836580,
  836892, 837207, 837518, 837819, 838131, 838426, 838741, 839065, 839373, 839680
], [
  824132, 824658, 825196, 825729, 826262, 826806, 827342, 827873, 828389, 828907, 829439, 829998, 830527, 831061,
  831589, 832148, 832689, 833229, 833775, 834298, 834852, 835389, 835928, 836453, 836995, 837535, 838062, 838596,
  839150, 839676
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check48 : checkRow 12582912 5017 2897 823749 row48 = true := by
  decide +kernel

private def row49 : Row :=
  ⟨855732, [
  839997, 840313, 840622, 840933, 841256, 841567, 841864, 842165, 842458, 842782, 843084, 843378, 843690, 843991,
  844295, 844609, 844907, 845220, 845523, 845831, 846142, 846455, 846760, 847064, 847380, 847690, 847993, 848292,
  848596, 848910, 849239, 849555, 849875, 850176, 850509, 850811, 851115, 851407, 851730, 852026, 852343, 852670,
  852958, 853255, 853555, 853871, 854187, 854497, 854800, 855094, 855408
], [
  840221, 840751, 841310, 841843, 842350, 842900, 843412, 843944, 844478, 845008, 845536, 846074, 846608, 847142,
  847678, 848194, 848735, 849295, 849844, 850378, 850915, 851438, 851971, 852530, 853029, 853559, 854114, 854641,
  855167, 855712
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check49 : checkRow 12845056 5069 2927 839845 row49 = true := by
  decide +kernel

private def row50 : Row :=
  ⟨871735, [
  855732, 856038, 856340, 856654, 856977, 857287, 857605, 857928, 858226, 858544, 858856, 859148, 859461, 859773,
  860093, 860409, 860738, 861054, 861373, 861686, 861995, 862315, 862619, 862946, 863259, 863569, 863881, 864178,
  864495, 864822, 865112, 865430, 865747, 866068, 866386, 866701, 866995, 867305, 867639, 867949, 868266, 868591,
  868908, 869207, 869524, 869844, 870152, 870463, 870784, 871102, 871434
], [
  856246, 856780, 857332, 857882, 858418, 858954, 859477, 860036, 860589, 861133, 861684, 862222, 862775, 863319,
  863848, 864401, 864922, 865462, 866020, 866564, 867083, 867652, 868202, 868762, 869273, 869831, 870377, 870920,
  871492
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check50 : checkRow 13107200 5120 2957 855732 row50 = true := by
  decide +kernel

private def row51 : Row :=
  ⟨887642, [
  871749, 872064, 872381, 872687, 873003, 873312, 873648, 873949, 874251, 874568, 874865, 875204, 875505, 875836,
  876144, 876440, 876751, 877068, 877385, 877692, 878014, 878336, 878639, 878959, 879276, 879587, 879908, 880211,
  880523, 880847, 881152, 881478, 881786, 882115, 882406, 882741, 883050, 883370, 883674, 884000, 884315, 884629,
  884962, 885278, 885590, 885906, 886249, 886577, 886890, 887197, 887519
], [
  872029, 872579, 873119, 873676, 874200, 874737, 875286, 875843, 876370, 876911, 877451, 878005, 878545, 879078,
  879640, 880175, 880730, 881265, 881812, 882358, 882907, 883453, 884001, 884549, 885127, 885652, 886233, 886786,
  887313
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check51 : checkRow 13369344 5171 2986 871735 row51 = true := by
  decide +kernel

private def row52 : Row :=
  ⟨903648, [
  887843, 888154, 888482, 888781, 889110, 889440, 889757, 890089, 890416, 890736, 891044, 891380, 891682, 891985,
  892325, 892633, 892957, 893280, 893598, 893911, 894220, 894523, 894858, 895199, 895499, 895819, 896140, 896450,
  896768, 897104, 897438, 897762, 898059, 898398, 898712, 899024, 899350, 899660, 899980, 900291, 900632, 900967,
  901287, 901602, 901920, 902247, 902565, 902884, 903224, 903535
], [
  887879, 888439, 888981, 889545, 890108, 890668, 891224, 891758, 892322, 892873, 893422, 893958, 894497, 895087,
  895620, 896171, 896719, 897307, 897863, 898408, 898954, 899509, 900053, 900621, 901194, 901754, 902294, 902853,
  903426
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check52 : checkRow 13631488 5222 3015 887642 row52 = true := by
  decide +kernel

private def row53 : Row :=
  ⟨919552, [
  903865, 904203, 904520, 904850, 905165, 905499, 905813, 906126, 906434, 906753, 907087, 907383, 907712, 908018,
  908341, 908645, 908965, 909291, 909588, 909911, 910231, 910547, 910875, 911192, 911518, 911841, 912177, 912481,
  912803, 913115, 913435, 913760, 914073, 914397, 914730, 915061, 915379, 915711, 916029, 916346, 916682, 917021,
  917345, 917647, 917991, 918307, 918641, 918951, 919274
], [
  903983, 904548, 905113, 905673, 906222, 906761, 907310, 907858, 908410, 908945, 909485, 910051, 910594, 911150,
  911716, 912286, 912834, 913377, 913933, 914489, 915062, 915622, 916181, 916747, 917317, 917878, 918433, 918999
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check53 : checkRow 13893632 5272 3044 903648 row53 = true := by
  decide +kernel

private def row54 : Row :=
  ⟨935512, [
  919595, 919918, 920240, 920564, 920881, 921194, 921516, 921813, 922141, 922452, 922788, 923111, 923444, 923761,
  924075, 924414, 924733, 925064, 925397, 925718, 926035, 926370, 926690, 927032, 927359, 927695, 928003, 928330,
  928645, 928972, 929310, 929627, 929942, 930275, 930602, 930930, 931250, 931616, 931951, 932269, 932595, 932914,
  933239, 933591, 933927, 934258, 934576, 934893, 935221
], [
  919552, 920106, 920659, 921213, 921747, 922298, 922868, 923438, 923977, 924559, 925122, 925685, 926258, 926819,
  927397, 927961, 928506, 929070, 929638, 930204, 930765, 931329, 931943, 932488, 933060, 933651, 934217, 934775,
  935321
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check54 : checkRow 14155776 5321 3072 919552 row54 = true := by
  decide +kernel

private def row55 : Row :=
  ⟨951351, [
  935548, 935870, 936186, 936508, 936833, 937169, 937486, 937816, 938136, 938452, 938778, 939111, 939455, 939772,
  940095, 940410, 940743, 941052, 941380, 941705, 942033, 942365, 942681, 943020, 943339, 943670, 943991, 944328,
  944647, 944990, 945325, 945653, 945981, 946311, 946646, 946957, 947288, 947611, 947920, 948242, 948568, 948897,
  949227, 949521, 949865, 950188, 950529, 950847, 951188
], [
  935894, 936461, 937016, 937576, 938139, 938702, 939288, 939838, 940392, 940948, 941510, 942086, 942640, 943212,
  943777, 944349, 944923, 945502, 946071, 946646, 947196, 947754, 948309, 948877, 949418, 949995, 950577, 951136
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check55 : checkRow 14417920 5370 3101 935512 row55 = true := by
  decide +kernel

private def row56 : Row :=
  ⟨967230, [
  951527, 951858, 952188, 952503, 952826, 953157, 953495, 953839, 954148, 954491, 954816, 955144, 955478, 955803,
  956141, 956460, 956802, 957159, 957486, 957805, 958147, 958456, 958780, 959137, 959456, 959782, 960113, 960437,
  960770, 961104, 961464, 961766, 962090, 962427, 962750, 963084, 963423, 963721, 964043, 964389, 964710, 965035,
  965362, 965697, 966018, 966326, 966675, 967004
], [
  951719, 952302, 952847, 953412, 953992, 954570, 955138, 955717, 956286, 956865, 957448, 958016, 958583, 959171,
  959725, 960291, 960867, 961473, 962016, 962590, 963152, 963709, 964286, 964853, 965408, 965982, 966554, 967124
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check56 : checkRow 14680064 5419 3129 951351 row56 = true := by
  decide +kernel

private def row57 : Row :=
  ⟨983029, [
  967345, 967694, 968025, 968339, 968643, 968981, 969305, 969633, 969955, 970300, 970631, 970960, 971292, 971614,
  971952, 972288, 972630, 972952, 973301, 973619, 973958, 974296, 974617, 974951, 975268, 975596, 975934, 976269,
  976604, 976933, 977264, 977597, 977916, 978254, 978585, 978928, 979251, 979585, 979921, 980241, 980591, 980942,
  981272, 981599, 981914, 982250, 982566, 982892
], [
  967718, 968286, 968825, 969391, 969959, 970549, 971121, 971679, 972271, 972842, 973426, 974010, 974573, 975133,
  975700, 976285, 976873, 977442, 978008, 978582, 979170, 979727, 980306, 980912, 981487, 982039, 982601
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check57 : checkRow 14942208 5467 3157 967230 row57 = true := by
  decide +kernel

private def row58 : Row :=
  ⟨998840, [
  983228, 983557, 983897, 984222, 984550, 984908, 985238, 985583, 985913, 986256, 986584, 986930, 987273, 987610,
  987945, 988280, 988613, 988946, 989276, 989601, 989954, 990285, 990614, 990940, 991273, 991617, 991955, 992289,
  992639, 992972, 993286, 993613, 993932, 994268, 994595, 994906, 995235, 995579, 995918, 996244, 996583, 996915,
  997240, 997576, 997902, 998252, 998580
], [
  983175, 983758, 984326, 984924, 985511, 986091, 986681, 987262, 987850, 988422, 989003, 989570, 990170, 990740,
  991307, 991904, 992489, 993053, 993621, 994186, 994752, 995312, 995899, 996477, 997049, 997629, 998207, 998794
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check58 : checkRow 15204352 5515 3184 983029 row58 = true := by
  decide +kernel

private def row59 : Row :=
  ⟨1014733, [
  998920, 999257, 999594, 999917, 1000268, 1000599, 1000945, 1001289, 1001633, 1001976, 1002321, 1002664, 1003000, 1003340,
  1003675, 1004012, 1004371, 1004714, 1005039, 1005381, 1005716, 1006047, 1006408, 1006757, 1007073, 1007410, 1007748, 1008098,
  1008424, 1008767, 1009101, 1009439, 1009767, 1010107, 1010449, 1010784, 1011152, 1011480, 1011806, 1012134, 1012488, 1012814,
  1013160, 1013490, 1013846, 1014183, 1014516
], [
  999382, 999940, 1000530, 1001140, 1001731, 1002324, 1002912, 1003492, 1004086, 1004691, 1005261, 1005852, 1006454, 1007025,
  1007619, 1008196, 1008785, 1009372, 1009951, 1010534, 1011148, 1011719, 1012295, 1012880, 1013464, 1014071, 1014642
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check59 : checkRow 15466496 5562 3212 998840 row59 = true := by
  decide +kernel

private def row60 : Row :=
  ⟨1030567, [
  1014845, 1015174, 1015532, 1015868, 1016199, 1016533, 1016881, 1017207, 1017542, 1017885, 1018220, 1018543, 1018878, 1019210,
  1019554, 1019895, 1020224, 1020578, 1020919, 1021266, 1021603, 1021947, 1022313, 1022661, 1023012, 1023349, 1023692, 1024042,
  1024379, 1024714, 1025039, 1025385, 1025717, 1026053, 1026397, 1026742, 1027095, 1027442, 1027767, 1028087, 1028441, 1028776,
  1029125, 1029465, 1029805, 1030145, 1030481
], [
  1015208, 1015812, 1016397, 1016983, 1017556, 1018152, 1018721, 1019291, 1019882, 1020468, 1021062, 1021654, 1022275, 1022878,
  1023468, 1024070, 1024655, 1025236, 1025815, 1026405, 1027005, 1027601, 1028172, 1028760, 1029369, 1029946, 1030546
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check60 : checkRow 15728640 5609 3239 1014733 row60 = true := by
  decide +kernel

private def row61 : Row :=
  ⟨1046324, [
  1030829, 1031174, 1031503, 1031835, 1032182, 1032521, 1032872, 1033219, 1033542, 1033884, 1034219, 1034537, 1034874, 1035237,
  1035590, 1035941, 1036266, 1036603, 1036941, 1037291, 1037616, 1037968, 1038309, 1038656, 1038997, 1039336, 1039685, 1040047,
  1040365, 1040689, 1041033, 1041379, 1041708, 1042048, 1042388, 1042732, 1043084, 1043433, 1043785, 1044135, 1044481, 1044818,
  1045159, 1045521, 1045860, 1046188
], [
  1031137, 1031708, 1032298, 1032900, 1033479, 1034065, 1034633, 1035238, 1035857, 1036432, 1037005, 1037592, 1038187, 1038797,
  1039379, 1039994, 1040557, 1041145, 1041729, 1042312, 1042919, 1043533, 1044125, 1044720, 1045309, 1045921
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check61 : checkRow 15990784 5656 3266 1030567 row61 = true := by
  decide +kernel

private def row62 : Row :=
  ⟨1062101, [
  1046544, 1046889, 1047236, 1047586, 1047926, 1048255, 1048617, 1048957, 1049298, 1049656, 1049994, 1050315, 1050657, 1050993,
  1051329, 1051649, 1052000, 1052350, 1052691, 1053032, 1053367, 1053715, 1054061, 1054407, 1054757, 1055098, 1055435, 1055780,
  1056139, 1056474, 1056845, 1057189, 1057539, 1057885, 1058209, 1058546, 1058889, 1059246, 1059589, 1059944, 1060291, 1060655,
  1060996, 1061346, 1061693, 1062040
], [
  1046511, 1047111, 1047725, 1048291, 1048904, 1049506, 1050095, 1050671, 1051245, 1051821, 1052432, 1053018, 1053615, 1054203,
  1054809, 1055400, 1055999, 1056625, 1057218, 1057822, 1058408, 1058995, 1059593, 1060201, 1060829, 1061424, 1062016
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check62 : checkRow 16252928 5702 3292 1046324 row62 = true := by
  decide +kernel

private def row63 : Row :=
  ⟨1077871, [
  1062372, 1062718, 1063057, 1063402, 1063743, 1064074, 1064410, 1064749, 1065106, 1065456, 1065767, 1066131, 1066486, 1066850,
  1067201, 1067551, 1067907, 1068264, 1068606, 1068933, 1069285, 1069633, 1069987, 1070341, 1070695, 1071034, 1071378, 1071719,
  1072076, 1072421, 1072772, 1073108, 1073457, 1073797, 1074151, 1074498, 1074839, 1075196, 1075560, 1075912, 1076248, 1076607,
  1076950, 1077295, 1077654
], [
  1062605, 1063194, 1063798, 1064363, 1064969, 1065555, 1066154, 1066777, 1067386, 1068000, 1068604, 1069190, 1069794, 1070405,
  1071007, 1071611, 1072211, 1072819, 1073398, 1074003, 1074611, 1075215, 1075836, 1076435, 1077040, 1077648
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check63 : checkRow 16515072 5748 3319 1062101 row63 = true := by
  decide +kernel

private def row64 : Row :=
  ⟨1093705, [
  1077997, 1078347, 1078703, 1079076, 1079422, 1079744, 1080116, 1080480, 1080824, 1081156, 1081513, 1081854, 1082200, 1082533,
  1082890, 1083237, 1083588, 1083938, 1084279, 1084618, 1084969, 1085322, 1085682, 1086026, 1086378, 1086721, 1087071, 1087427,
  1087769, 1088137, 1088504, 1088880, 1089227, 1089572, 1089929, 1090287, 1090626, 1090990, 1091322, 1091684, 1092054, 1092406,
  1092752, 1093110, 1093461
], [
  1078253, 1078871, 1079474, 1080075, 1080690, 1081281, 1081890, 1082479, 1083094, 1083704, 1084290, 1084892, 1085504, 1086101,
  1086708, 1087315, 1087930, 1088565, 1089185, 1089792, 1090413, 1091021, 1091624, 1092250, 1092850, 1093467
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check64 : checkRow 16777216 5793 3345 1077871 row64 = true := by
  decide +kernel

private def row65 : Row :=
  ⟨1109376, [
  1093800, 1094150, 1094486, 1094844, 1095195, 1095562, 1095915, 1096271, 1096599, 1096975, 1097337, 1097667, 1098025, 1098373,
  1098723, 1099072, 1099419, 1099761, 1100107, 1100446, 1100806, 1101150, 1101486, 1101835, 1102176, 1102514, 1102873, 1103206,
  1103565, 1103906, 1104252, 1104614, 1104955, 1105328, 1105695, 1106043, 1106384, 1106730, 1107087, 1107427, 1107787, 1108143,
  1108499, 1108854, 1109215
], [
  1094068, 1094641, 1095278, 1095896, 1096497, 1097119, 1097719, 1098330, 1098925, 1099530, 1100132, 1100739, 1101323, 1101926,
  1102512, 1103124, 1103726, 1104318, 1104928, 1105563, 1106163, 1106776, 1107373, 1107993, 1108609, 1109232
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check65 : checkRow 17039360 5838 3371 1093705 row65 = true := by
  decide +kernel

private def row66 : Row :=
  ⟨1125209, [
  1109581, 1109939, 1110296, 1110678, 1111037, 1111405, 1111752, 1112102, 1112440, 1112795, 1113146, 1113479, 1113843, 1114201,
  1114557, 1114906, 1115264, 1115636, 1116019, 1116375, 1116713, 1117064, 1117425, 1117773, 1118130, 1118486, 1118829, 1119175,
  1119532, 1119906, 1120285, 1120639, 1120991, 1121361, 1121743, 1122083, 1122426, 1122777, 1123130, 1123487, 1123838, 1124207,
  1124572, 1124917
], [
  1109858, 1110490, 1111129, 1111739, 1112339, 1112953, 1113540, 1114169, 1114774, 1115401, 1116051, 1116656, 1117263, 1117883,
  1118497, 1119090, 1119719, 1120356, 1120970, 1121624, 1122240, 1122824, 1123446, 1124073, 1124695
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check66 : checkRow 17301504 5883 3397 1109376 row66 = true := by
  decide +kernel

private def row67 : Row :=
  ⟨1140879, [
  1125266, 1125636, 1125992, 1126358, 1126712, 1127080, 1127416, 1127755, 1128108, 1128465, 1128835, 1129191, 1129560, 1129925,
  1130265, 1130608, 1130951, 1131289, 1131650, 1131993, 1132354, 1132715, 1133089, 1133448, 1133808, 1134148, 1134495, 1134851,
  1135216, 1135572, 1135920, 1136261, 1136607, 1136963, 1137305, 1137661, 1138041, 1138400, 1138786, 1139156, 1139497, 1139857,
  1140210, 1140553
], [
  1125297, 1125924, 1126559, 1127163, 1127755, 1128373, 1129008, 1129625, 1130245, 1130837, 1131438, 1132042, 1132672, 1133302,
  1133910, 1134511, 1135142, 1135755, 1136340, 1136960, 1137567, 1138197, 1138859, 1139466, 1140093, 1140699
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check67 : checkRow 17563648 5927 3422 1125209 row67 = true := by
  decide +kernel

private def row68 : Row :=
  ⟨1156532, [
  1140914, 1141269, 1141620, 1141974, 1142316, 1142664, 1143041, 1143421, 1143769, 1144130, 1144479, 1144826, 1145188, 1145560,
  1145900, 1146247, 1146610, 1146975, 1147325, 1147708, 1148066, 1148447, 1148828, 1149192, 1149561, 1149920, 1150292, 1150651,
  1151007, 1151367, 1151723, 1152068, 1152428, 1152783, 1153132, 1153496, 1153851, 1154192, 1154551, 1154927, 1155270, 1155615,
  1155985, 1156336
], [
  1141304, 1141910, 1142520, 1143149, 1143786, 1144396, 1145019, 1145633, 1146234, 1146870, 1147494, 1148129, 1148783, 1149422,
  1150053, 1150688, 1151312, 1151912, 1152528, 1153142, 1153766, 1154367, 1155004, 1155591, 1156212
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check68 : checkRow 17825792 5971 3448 1140879 row68 = true := by
  decide +kernel

private def row69 : Row :=
  ⟨1172267, [
  1156656, 1157032, 1157409, 1157768, 1158123, 1158484, 1158833, 1159192, 1159561, 1159937, 1160293, 1160631, 1160991, 1161340,
  1161709, 1162074, 1162403, 1162763, 1163122, 1163477, 1163835, 1164205, 1164577, 1164920, 1165312, 1165713, 1166067, 1166418,
  1166780, 1167162, 1167529, 1167882, 1168257, 1168612, 1168992, 1169334, 1169703, 1170073, 1170455, 1170825, 1171191, 1171554,
  1171901, 1172246
], [
  1156814, 1157466, 1158084, 1158697, 1159317, 1159959, 1160565, 1161173, 1161816, 1162403, 1163035, 1163647, 1164275, 1164891,
  1165563, 1166213, 1166825, 1167481, 1168107, 1168731, 1169350, 1170001, 1170632, 1171273, 1171892
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check69 : checkRow 18087936 6015 3473 1156532 row69 = true := by
  decide +kernel

private def row70 : Row :=
  ⟨1187884, [
  1172608, 1172943, 1173302, 1173661, 1174026, 1174386, 1174742, 1175105, 1175480, 1175847, 1176223, 1176583, 1176921, 1177278,
  1177668, 1178038, 1178388, 1178744, 1179114, 1179456, 1179797, 1180168, 1180527, 1180886, 1181244, 1181594, 1181948, 1182322,
  1182684, 1183052, 1183418, 1183790, 1184137, 1184509, 1184867, 1185235, 1185607, 1185966, 1186338, 1186720, 1187095, 1187454,
  1187816
], [
  1172507, 1173099, 1173726, 1174351, 1174972, 1175615, 1176268, 1176862, 1177499, 1178137, 1178755, 1179386, 1179987, 1180607,
  1181229, 1181847, 1182472, 1183110, 1183742, 1184367, 1184990, 1185642, 1186272, 1186928, 1187562
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check70 : checkRow 18350080 6059 3498 1172267 row70 = true := by
  decide +kernel

private def row71 : Row :=
  ⟨1203569, [
  1188189, 1188541, 1188918, 1189281, 1189651, 1190028, 1190405, 1190775, 1191138, 1191508, 1191863, 1192208, 1192558, 1192928,
  1193276, 1193643, 1194019, 1194368, 1194741, 1195122, 1195501, 1195872, 1196221, 1196604, 1196982, 1197337, 1197711, 1198063,
  1198426, 1198798, 1199149, 1199511, 1199875, 1200229, 1200601, 1200976, 1201360, 1201705, 1202070, 1202454, 1202818, 1203187
], [
  1188192, 1188825, 1189461, 1190106, 1190755, 1191392, 1192014, 1192608, 1193235, 1193877, 1194486, 1195145, 1195803, 1196432,
  1197078, 1197709, 1198330, 1198959, 1199579, 1200202, 1200855, 1201496, 1202120, 1202770, 1203416
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check71 : checkRow 18612224 6102 3523 1187884 row71 = true := by
  decide +kernel

private def row72 : Row :=
  ⟨1219173, [
  1203569, 1203916, 1204273, 1204629, 1205000, 1205351, 1205719, 1206097, 1206453, 1206830, 1207210, 1207583, 1207958, 1208337,
  1208691, 1209064, 1209408, 1209775, 1210157, 1210540, 1210904, 1211262, 1211616, 1211985, 1212344, 1212704, 1213100, 1213460,
  1213835, 1214204, 1214575, 1214918, 1215284, 1215658, 1216026, 1216407, 1216767, 1217134, 1217484, 1217846, 1218227, 1218604,
  1218964
], [
  1204042, 1204648, 1205279, 1205899, 1206533, 1207203, 1207853, 1208489, 1209122, 1209733, 1210399, 1211035, 1211663, 1212288,
  1212921, 1213569, 1214217, 1214837, 1215476, 1216114, 1216754, 1217375, 1217995, 1218656
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check72 : checkRow 18874368 6144 3548 1203569 row72 = true := by
  decide +kernel

private def row73 : Row :=
  ⟨1234798, [
  1219341, 1219710, 1220075, 1220459, 1220815, 1221180, 1221543, 1221913, 1222288, 1222660, 1223042, 1223394, 1223748, 1224118,
  1224491, 1224849, 1225211, 1225582, 1225963, 1226337, 1226713, 1227072, 1227440, 1227824, 1228182, 1228547, 1228911, 1229309,
  1229680, 1230037, 1230428, 1230808, 1231165, 1231528, 1231886, 1232283, 1232655, 1233029, 1233385, 1233768, 1234153, 1234535
], [
  1219300, 1219935, 1220584, 1221216, 1221836, 1222486, 1223142, 1223755, 1224382, 1225031, 1225667, 1226313, 1226956, 1227594,
  1228224, 1228852, 1229527, 1230170, 1230832, 1231466, 1232105, 1232754, 1233380, 1234052, 1234699
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check73 : checkRow 19136512 6187 3572 1219173 row73 = true := by
  decide +kernel

private def row74 : Row :=
  ⟨1250343, [
  1234886, 1235259, 1235651, 1236022, 1236404, 1236765, 1237142, 1237539, 1237899, 1238273, 1238664, 1239004, 1239374, 1239755,
  1240109, 1240460, 1240833, 1241214, 1241575, 1241961, 1242323, 1242694, 1243055, 1243430, 1243787, 1244150, 1244509, 1244882,
  1245254, 1245602, 1245956, 1246334, 1246723, 1247108, 1247476, 1247863, 1248240, 1248623, 1248979, 1249352, 1249717, 1250096
], [
  1235329, 1235989, 1236636, 1237295, 1237943, 1238605, 1239214, 1239876, 1240484, 1241133, 1241782, 1242412, 1243049, 1243673,
  1244304, 1244951, 1245565, 1246193, 1246856, 1247508, 1248173, 1248821, 1249455, 1250103
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check74 : checkRow 19398656 6229 3597 1234798 row74 = true := by
  decide +kernel

private def row75 : Row :=
  ⟨1266011, [
  1250458, 1250843, 1251203, 1251581, 1251944, 1252320, 1252713, 1253093, 1253485, 1253848, 1254204, 1254573, 1254942, 1255332,
  1255716, 1256094, 1256465, 1256846, 1257222, 1257585, 1257971, 1258363, 1258750, 1259126, 1259492, 1259863, 1260243, 1260611,
  1260982, 1261356, 1261743, 1262123, 1262492, 1262858, 1263237, 1263608, 1263996, 1264362, 1264722, 1265102, 1265474, 1265869
], [
  1250740, 1251392, 1252028, 1252695, 1253363, 1253995, 1254630, 1255283, 1255949, 1256594, 1257251, 1257893, 1258557, 1259224,
  1259864, 1260514, 1261143, 1261820, 1262467, 1263108, 1263774, 1264408, 1265048, 1265707
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check75 : checkRow 19660800 6271 3621 1250343 row75 = true := by
  decide +kernel

private def row76 : Row :=
  ⟨1281651, [
  1266248, 1266622, 1267011, 1267384, 1267755, 1268145, 1268533, 1268892, 1269250, 1269631, 1270020, 1270403, 1270776, 1271150,
  1271525, 1271908, 1272294, 1272680, 1273050, 1273421, 1273809, 1274185, 1274559, 1274933, 1275326, 1275700, 1276076, 1276461,
  1276823, 1277208, 1277570, 1277938, 1278322, 1278694, 1279045, 1279430, 1279823, 1280184, 1280577, 1280972, 1281371
], [
  1266374, 1267033, 1267680, 1268351, 1268970, 1269627, 1270288, 1270946, 1271595, 1272256, 1272920, 1273574, 1274222, 1274873,
  1275535, 1276188, 1276841, 1277488, 1278136, 1278784, 1279413, 1280073, 1280756, 1281431
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check76 : checkRow 19922944 6313 3645 1266011 row76 = true := by
  decide +kernel

private def row77 : Row :=
  ⟨1297106, [
  1281741, 1282114, 1282477, 1282854, 1283216, 1283565, 1283947, 1284318, 1284716, 1285099, 1285474, 1285852, 1286232, 1286607,
  1286976, 1287366, 1287740, 1288104, 1288478, 1288865, 1289241, 1289638, 1289995, 1290374, 1290731, 1291121, 1291505, 1291888,
  1292282, 1292667, 1293038, 1293421, 1293807, 1294175, 1294554, 1294910, 1295285, 1295659, 1296057, 1296413, 1296780
], [
  1282074, 1282717, 1283343, 1283986, 1284643, 1285316, 1285956, 1286611, 1287265, 1287915, 1288554, 1289220, 1289884, 1290517,
  1291178, 1291836, 1292516, 1293172, 1293832, 1294476, 1295112, 1295760, 1296413, 1297049
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check77 : checkRow 20185088 6354 3669 1281651 row77 = true := by
  decide +kernel

private def row78 : Row :=
  ⟨1312746, [
  1297151, 1297541, 1297930, 1298306, 1298699, 1299069, 1299426, 1299815, 1300193, 1300589, 1300956, 1301362, 1301746, 1302114,
  1302486, 1302876, 1303252, 1303627, 1304009, 1304404, 1304786, 1305164, 1305550, 1305949, 1306319, 1306683, 1307066, 1307440,
  1307843, 1308223, 1308599, 1308954, 1309359, 1309738, 1310096, 1310489, 1310895, 1311298, 1311686, 1312068, 1312465
], [
  1297721, 1298386, 1299044, 1299684, 1300348, 1301009, 1301696, 1302334, 1302982, 1303649, 1304315, 1304978, 1305651, 1306314,
  1306965, 1307614, 1308288, 1308920, 1309594, 1310241, 1310942, 1311631, 1312297
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check78 : checkRow 20447232 6395 3693 1297106 row78 = true := by
  decide +kernel

private def row79 : Row :=
  ⟨1328230, [
  1312849, 1313243, 1313626, 1314007, 1314384, 1314762, 1315140, 1315535, 1315921, 1316288, 1316667, 1317052, 1317423, 1317816,
  1318206, 1318579, 1318952, 1319319, 1319698, 1320058, 1320456, 1320860, 1321242, 1321610, 1322009, 1322396, 1322781, 1323166,
  1323550, 1323927, 1324306, 1324682, 1325063, 1325450, 1325837, 1326228, 1326573, 1326967, 1327358, 1327738, 1328115
], [
  1312977, 1313635, 1314293, 1314948, 1315619, 1316273, 1316943, 1317602, 1318261, 1318904, 1319548, 1320192, 1320889, 1321540,
  1322223, 1322895, 1323554, 1324212, 1324861, 1325527, 1326209, 1326838, 1327512, 1328161
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check79 : checkRow 20709376 6436 3716 1312746 row79 = true := by
  decide +kernel

private def row80 : Row :=
  ⟨1343756, [
  1328492, 1328898, 1329287, 1329673, 1330043, 1330452, 1330838, 1331241, 1331622, 1331995, 1332386, 1332773, 1333157, 1333556,
  1333937, 1334314, 1334686, 1335075, 1335447, 1335822, 1336219, 1336585, 1336979, 1337380, 1337757, 1338147, 1338534, 1338928,
  1339286, 1339646, 1340050, 1340439, 1340823, 1341186, 1341585, 1341978, 1342358, 1342732, 1343112, 1343490
], [
  1328841, 1329517, 1330183, 1330869, 1331537, 1332199, 1332873, 1333554, 1334201, 1334868, 1335517, 1336187, 1336836, 1337526,
  1338199, 1338868, 1339487, 1340170, 1340843, 1341496, 1342167, 1342832, 1343481
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check80 : checkRow 20971520 6477 3740 1328230 row80 = true := by
  decide +kernel

private def row81 : Row :=
  ⟨1359382, [
  1343862, 1344256, 1344641, 1345030, 1345421, 1345821, 1346222, 1346633, 1347020, 1347407, 1347794, 1348174, 1348556, 1348941,
  1349326, 1349712, 1350098, 1350500, 1350866, 1351255, 1351646, 1352036, 1352416, 1352812, 1353213, 1353593, 1353956, 1354374,
  1354750, 1355114, 1355514, 1355898, 1356295, 1356682, 1357104, 1357494, 1357888, 1358287, 1358683, 1359070
], [
  1344144, 1344805, 1345487, 1346176, 1346878, 1347544, 1348212, 1348875, 1349551, 1350212, 1350879, 1351547, 1352218, 1352896,
  1353571, 1354240, 1354907, 1355571, 1356242, 1356939, 1357633, 1358316, 1358989
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check81 : checkRow 21233664 6517 3763 1343756 row81 = true := by
  decide +kernel

private def row82 : Row :=
  ⟨1374873, [
  1359454, 1359821, 1360198, 1360572, 1360958, 1361343, 1361724, 1362124, 1362510, 1362894, 1363287, 1363669, 1364058, 1364467,
  1364852, 1365251, 1365630, 1366037, 1366418, 1366813, 1367201, 1367593, 1367971, 1368346, 1368727, 1369128, 1369518, 1369917,
  1370312, 1370690, 1371091, 1371485, 1371883, 1372275, 1372661, 1373045, 1373442, 1373842, 1374242, 1374630
], [
  1359673, 1360310, 1360962, 1361629, 1362305, 1362972, 1363644, 1364334, 1365006, 1365677, 1366370, 1367044, 1367716, 1368371,
  1369049, 1369725, 1370412, 1371085, 1371775, 1372456, 1373126, 1373809, 1374508
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check82 : checkRow 21495808 6557 3786 1359382 row82 = true := by
  decide +kernel

private def row83 : Row :=
  ⟨1390439, [
  1375009, 1375413, 1375791, 1376204, 1376583, 1376992, 1377376, 1377739, 1378148, 1378523, 1378933, 1379316, 1379717, 1380105,
  1380504, 1380888, 1381276, 1381672, 1382069, 1382462, 1382863, 1383241, 1383635, 1384019, 1384426, 1384832, 1385222, 1385639,
  1386038, 1386453, 1386830, 1387207, 1387606, 1387984, 1388369, 1388774, 1389157, 1389558, 1389942, 1390329
], [
  1375147, 1375834, 1376522, 1377212, 1377870, 1378539, 1379223, 1379902, 1380589, 1381266, 1381957, 1382646, 1383296, 1383982,
  1384682, 1385370, 1386081, 1386754, 1387428, 1388091, 1388786, 1389459, 1390148
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check83 : checkRow 21757952 6597 3809 1374873 row83 = true := by
  decide +kernel

private def row84 : Row :=
  ⟨1405839, [
  1390740, 1391144, 1391551, 1391956, 1392356, 1392731, 1393119, 1393511, 1393893, 1394268, 1394637, 1395027, 1395415, 1395791,
  1396195, 1396587, 1396985, 1397378, 1397774, 1398161, 1398544, 1398930, 1399335, 1399726, 1400129, 1400513, 1400887, 1401266,
  1401653, 1402041, 1402436, 1402823, 1403214, 1403602, 1404000, 1404386, 1404786, 1405180, 1405576
], [
  1390829, 1391529, 1392234, 1392900, 1393568, 1394223, 1394876, 1395551, 1396227, 1396904, 1397579, 1398257, 1398932, 1399623,
  1400300, 1400960, 1401632, 1402293, 1402962, 1403647, 1404344, 1405016, 1405704
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check84 : checkRow 22020096 6637 3832 1390439 row84 = true := by
  decide +kernel

private def row85 : Row :=
  ⟨1421284, [
  1405959, 1406351, 1406744, 1407147, 1407535, 1407954, 1408360, 1408744, 1409117, 1409509, 1409894, 1410279, 1410677, 1411076,
  1411471, 1411866, 1412250, 1412641, 1413038, 1413442, 1413834, 1414229, 1414609, 1415004, 1415379, 1415774, 1416181, 1416570,
  1416975, 1417367, 1417770, 1418161, 1418572, 1418958, 1419339, 1419751, 1420154, 1420554, 1420973
], [
  1406374, 1407064, 1407747, 1408458, 1409109, 1409782, 1410460, 1411147, 1411837, 1412497, 1413187, 1413881, 1414550, 1415214,
  1415896, 1416581, 1417266, 1417977, 1418655, 1419326, 1420032, 1420733
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check85 : checkRow 22282240 6676 3855 1405839 row85 = true := by
  decide +kernel

private def row86 : Row :=
  ⟨1436785, [
  1421361, 1421764, 1422167, 1422560, 1422980, 1423362, 1423765, 1424172, 1424576, 1424954, 1425342, 1425746, 1426175, 1426572,
  1426953, 1427330, 1427733, 1428115, 1428524, 1428898, 1429334, 1429722, 1430130, 1430549, 1430943, 1431347, 1431737, 1432130,
  1432541, 1432944, 1433336, 1433736, 1434139, 1434526, 1434912, 1435323, 1435706, 1436103, 1436491
], [
  1421432, 1422123, 1422819, 1423501, 1424214, 1424886, 1425568, 1426290, 1426957, 1427632, 1428311, 1428986, 1429692, 1430413,
  1431119, 1431794, 1432483, 1433188, 1433872, 1434556, 1435241, 1435925, 1436595
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check86 : checkRow 22544384 6715 3877 1421284 row86 = true := by
  decide +kernel

private def row87 : Row :=
  ⟨1452313, [
  1436892, 1437286, 1437678, 1438071, 1438461, 1438875, 1439292, 1439699, 1440095, 1440501, 1440888, 1441302, 1441699, 1442105,
  1442512, 1442902, 1443318, 1443711, 1444114, 1444503, 1444902, 1445296, 1445693, 1446086, 1446493, 1446892, 1447298, 1447681,
  1448091, 1448504, 1448922, 1449327, 1449739, 1450145, 1450537, 1450941, 1451343, 1451745, 1452127
], [
  1437285, 1437959, 1438642, 1439374, 1440064, 1440750, 1441459, 1442159, 1442839, 1443555, 1444232, 1444928, 1445602, 1446302,
  1446988, 1447672, 1448381, 1449098, 1449816, 1450498, 1451190, 1451890
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check87 : checkRow 22806528 6754 3900 1436785 row87 = true := by
  decide +kernel

private def row88 : Row :=
  ⟨1467772, [
  1452536, 1452948, 1453326, 1453718, 1454122, 1454521, 1454934, 1455321, 1455701, 1456091, 1456515, 1456896, 1457306, 1457729,
  1458166, 1458564, 1458957, 1459339, 1459718, 1460123, 1460509, 1460919, 1461319, 1461715, 1462125, 1462517, 1462913, 1463327,
  1463726, 1464135, 1464548, 1464974, 1465368, 1465758, 1466177, 1466593, 1466991, 1467408
], [
  1452585, 1453264, 1453937, 1454643, 1455329, 1456005, 1456706, 1457402, 1458148, 1458824, 1459497, 1460186, 1460875, 1461576,
  1462254, 1462948, 1463652, 1464370, 1465088, 1465763, 1466482, 1467192
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check88 : checkRow 23068672 6793 3922 1452313 row88 = true := by
  decide +kernel

private def row89 : Row :=
  ⟨1483173, [
  1467796, 1468190, 1468595, 1469007, 1469424, 1469815, 1470249, 1470647, 1471029, 1471406, 1471798, 1472199, 1472599, 1472998,
  1473395, 1473795, 1474205, 1474619, 1475017, 1475434, 1475850, 1476272, 1476669, 1477062, 1477448, 1477870, 1478259, 1478656,
  1479059, 1479470, 1479875, 1480289, 1480706, 1481099, 1481505, 1481904, 1482301, 1482695, 1483082
], [
  1467876, 1468575, 1469279, 1469989, 1470692, 1471352, 1472033, 1472726, 1473416, 1474128, 1474818, 1475539, 1476266, 1476951,
  1477648, 1478337, 1479024, 1479727, 1480434, 1481153, 1481841, 1482537
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check89 : checkRow 23330816 6831 3944 1467772 row89 = true := by
  decide +kernel

private def row90 : Row :=
  ⟨1498551, [
  1483508, 1483926, 1484321, 1484722, 1485134, 1485550, 1485938, 1486337, 1486752, 1487161, 1487579, 1487980, 1488384, 1488792,
  1489182, 1489600, 1490001, 1490394, 1490791, 1491203, 1491587, 1491984, 1492399, 1492799, 1493206, 1493622, 1494025, 1494438,
  1494834, 1495238, 1495642, 1496043, 1496454, 1496885, 1497268, 1497661, 1498064, 1498450
], [
  1483221, 1483946, 1484639, 1485351, 1486040, 1486743, 1487458, 1488164, 1488858, 1489562, 1490242, 1490935, 1491629, 1492337,
  1493041, 1493733, 1494449, 1495151, 1495843, 1496548, 1497256, 1497945
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check90 : checkRow 23592960 6870 3966 1483173 row90 = true := by
  decide +kernel

private def row91 : Row :=
  ⟨1514022, [
  1498845, 1499271, 1499678, 1500083, 1500494, 1500910, 1501311, 1501752, 1502176, 1502560, 1502970, 1503376, 1503796, 1504195,
  1504588, 1504977, 1505390, 1505799, 1506208, 1506613, 1507036, 1507452, 1507874, 1508263, 1508682, 1509078, 1509496, 1509895,
  1510315, 1510733, 1511140, 1511548, 1511941, 1512362, 1512758, 1513151, 1513560, 1513977
], [
  1498615, 1499332, 1500038, 1500757, 1501464, 1502210, 1502888, 1503602, 1504297, 1504983, 1505691, 1506398, 1507122, 1507843,
  1508542, 1509226, 1509950, 1510680, 1511377, 1512088, 1512777, 1513473
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check91 : checkRow 23855104 6908 3988 1498551 row91 = true := by
  decide +kernel

private def row92 : Row :=
  ⟨1529497, [
  1514356, 1514754, 1515177, 1515586, 1516010, 1516438, 1516858, 1517264, 1517666, 1518082, 1518501, 1518893, 1519297, 1519705,
  1520124, 1520537, 1520968, 1521376, 1521775, 1522202, 1522614, 1523009, 1523419, 1523849, 1524279, 1524673, 1525096, 1525510,
  1525923, 1526314, 1526732, 1527145, 1527538, 1527961, 1528382, 1528791, 1529187
], [
  1514182, 1514861, 1515581, 1516318, 1517042, 1517746, 1518463, 1519152, 1519868, 1520585, 1521316, 1522018, 1522719, 1523441,
  1524180, 1524892, 1525609, 1526304, 1527021, 1527716, 1528447, 1529150
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check92 : checkRow 24117248 6946 4010 1514022 row92 = true := by
  decide +kernel

private def row93 : Row :=
  ⟨1544878, [
  1529608, 1530017, 1530443, 1530851, 1531268, 1531692, 1532089, 1532497, 1532916, 1533302, 1533710, 1534104, 1534508, 1534906,
  1535349, 1535758, 1536167, 1536569, 1536990, 1537401, 1537810, 1538231, 1538645, 1539055, 1539479, 1539901, 1540291, 1540695,
  1541131, 1541525, 1541934, 1542343, 1542747, 1543154, 1543558, 1543990, 1544401, 1544801
], [
  1529866, 1530583, 1531309, 1532014, 1532724, 1533427, 1534113, 1534814, 1535538, 1536254, 1536970, 1537677, 1538398, 1539111,
  1539849, 1540540, 1541267, 1541964, 1542683, 1543374, 1544101, 1544801
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check93 : checkRow 24379392 6983 4032 1529497 row93 = true := by
  decide +kernel

private def row94 : Row :=
  ⟨1560304, [
  1545218, 1545611, 1546034, 1546451, 1546883, 1547312, 1547750, 1548159, 1548566, 1548992, 1549407, 1549832, 1550248, 1550631,
  1551046, 1551460, 1551867, 1552278, 1552721, 1553144, 1553554, 1553968, 1554349, 1554760, 1555193, 1555590, 1555992, 1556388,
  1556796, 1557208, 1557647, 1558057, 1558483, 1558905, 1559299, 1559715, 1560129
], [
  1545502, 1546223, 1546970, 1547720, 1548425, 1549159, 1549879, 1550572, 1551289, 1551997, 1552746, 1553462, 1554167, 1554878,
  1555582, 1556269, 1556983, 1557723, 1558434, 1559151, 1559869
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check94 : checkRow 24641536 7021 4054 1544878 row94 = true := by
  decide +kernel

private def row95 : Row :=
  ⟨1575661, [
  1560537, 1560958, 1561349, 1561757, 1562168, 1562569, 1562979, 1563407, 1563826, 1564252, 1564688, 1565094, 1565506, 1565900,
  1566346, 1566770, 1567181, 1567595, 1567982, 1568383, 1568793, 1569219, 1569639, 1570053, 1570484, 1570910, 1571321, 1571739,
  1572166, 1572601, 1573027, 1573436, 1573848, 1574241, 1574646, 1575037, 1575451
], [
  1560586, 1561270, 1561986, 1562700, 1563420, 1564154, 1564890, 1565602, 1566329, 1567058, 1567750, 1568454, 1569170, 1569905,
  1570628, 1571349, 1572087, 1572833, 1573550, 1574250, 1574932
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check95 : checkRow 24903680 7058 4075 1560304 row95 = true := by
  decide +kernel

private def row96 : Row :=
  ⟨1590923, [
  1575864, 1576295, 1576689, 1577129, 1577522, 1577930, 1578339, 1578751, 1579169, 1579567, 1579960, 1580377, 1580769, 1581209,
  1581612, 1582069, 1582469, 1582873, 1583277, 1583715, 1584136, 1584562, 1584981, 1585389, 1585818, 1586227, 1586628, 1587048,
  1587444, 1587862, 1588300, 1588711, 1589147, 1589558, 1589974, 1590389, 1590792
], [
  1575661, 1576369, 1577103, 1577804, 1578517, 1579226, 1579917, 1580616, 1581353, 1582090, 1582799, 1583505, 1584240, 1584980,
  1585716, 1586412, 1587124, 1587830, 1588566, 1589317, 1590014, 1590726
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check96 : checkRow 25165824 7095 4096 1575661 row96 = true := by
  decide +kernel

private def row97 : Row :=
  ⟨1606310, [
  1591208, 1591612, 1592039, 1592469, 1592898, 1593341, 1593767, 1594176, 1594585, 1595003, 1595399, 1595811, 1596216, 1596652,
  1597082, 1597509, 1597935, 1598338, 1598768, 1599177, 1599603, 1600034, 1600467, 1600877, 1601289, 1601689, 1602117, 1602536,
  1602948, 1603398, 1603821, 1604258, 1604645, 1605037, 1605443, 1605869
], [
  1591441, 1592172, 1592919, 1593675, 1594395, 1595104, 1595804, 1596525, 1597268, 1598009, 1598728, 1599437, 1600188, 1600930,
  1601625, 1602342, 1603086, 1603828, 1604544, 1605243, 1605976
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check97 : checkRow 25427968 7132 4118 1590923 row97 = true := by
  decide +kernel

private def row98 : Row :=
  ⟨1621721, [
  1606310, 1606712, 1607149, 1607576, 1608012, 1608429, 1608819, 1609258, 1609672, 1610100, 1610536, 1610962, 1611375, 1611789,
  1612214, 1612648, 1613067, 1613507, 1613938, 1614356, 1614781, 1615216, 1615636, 1616046, 1616460, 1616888, 1617288, 1617714,
  1618163, 1618576, 1618985, 1619402, 1619830, 1620256, 1620695, 1621116, 1621526
], [
  1606695, 1607441, 1608199, 1608877, 1609624, 1610384, 1611118, 1611827, 1612568, 1613306, 1614037, 1614784, 1615523, 1616246,
  1616976, 1617687, 1618434, 1619143, 1619884, 1620628, 1621361
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check98 : checkRow 25690112 7168 4139 1606310 row98 = true := by
  decide +kernel

private def row99 : Row :=
  ⟨1637054, [
  1621937, 1622346, 1622772, 1623209, 1623648, 1624081, 1624485, 1624913, 1625326, 1625741, 1626165, 1626583, 1627021, 1627433,
  1627854, 1628291, 1628693, 1629110, 1629528, 1629978, 1630401, 1630805, 1631228, 1631664, 1632102, 1632519, 1632949, 1633369,
  1633779, 1634214, 1634625, 1635057, 1635469, 1635883, 1636299, 1636717
], [
  1622075, 1622798, 1623554, 1624298, 1625014, 1625738, 1626470, 1627210, 1627938, 1628668, 1629381, 1630138, 1630846, 1631601,
  1632345, 1633070, 1633801, 1634536, 1635260, 1635971, 1636705
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check99 : checkRow 25952256 7205 4160 1621721 row99 = true := by
  decide +kernel

private def row100 : Row :=
  ⟨1652422, [
  1637153, 1637583, 1638005, 1638445, 1638834, 1639240, 1639653, 1640078, 1640512, 1640941, 1641371, 1641784, 1642223, 1642644,
  1643064, 1643499, 1643939, 1644356, 1644760, 1645184, 1645610, 1646042, 1646463, 1646900, 1647315, 1647751, 1648217, 1648645,
  1649082, 1649515, 1649930, 1650327, 1650738, 1651147, 1651602, 1652023
], [
  1637466, 1638194, 1638910, 1639608, 1640352, 1641094, 1641825, 1642573, 1643291, 1644064, 1644767, 1645498, 1646254, 1646992,
  1647727, 1648498, 1649271, 1649994, 1650682, 1651429, 1652194
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check100 : checkRow 26214400 7241 4181 1637054 row100 = true := by
  decide +kernel

private def row101 : Row :=
  ⟨1667776, [
  1652474, 1652887, 1653318, 1653753, 1654190, 1654626, 1655031, 1655458, 1655898, 1656335, 1656768, 1657205, 1657640, 1658053,
  1658463, 1658902, 1659339, 1659762, 1660165, 1660585, 1661020, 1661445, 1661873, 1662321, 1662734, 1663164, 1663599, 1664021,
  1664453, 1664890, 1665287, 1665717, 1666164, 1666600, 1667011, 1667417
], [
  1652920, 1653666, 1654440, 1655163, 1655900, 1656651, 1657411, 1658134, 1658868, 1659620, 1660335, 1661072, 1661812, 1662565,
  1663296, 1664043, 1664814, 1665513, 1666283, 1667008, 1667722
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check101 : checkRow 26476544 7277 4202 1652422 row101 = true := by
  decide +kernel

private def row102 : Row :=
  ⟨1683115, [
  1667848, 1668265, 1668682, 1669083, 1669532, 1669949, 1670370, 1670815, 1671251, 1671668, 1672090, 1672540, 1672943, 1673377,
  1673805, 1674230, 1674660, 1675094, 1675527, 1675966, 1676405, 1676824, 1677260, 1677678, 1678120, 1678560, 1678970, 1679413,
  1679828, 1680267, 1680690, 1681149, 1681564, 1681994, 1682418, 1682860
], [
  1668447, 1669166, 1669919, 1670658, 1671400, 1672143, 1672883, 1673624, 1674370, 1675105, 1675867, 1676613, 1677357, 1678104,
  1678843, 1679601, 1680330, 1681102, 1681833, 1682567
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check102 : checkRow 26738688 7313 4223 1667776 row102 = true := by
  decide +kernel

private def row103 : Row :=
  ⟨1698416, [
  1683290, 1683719, 1684153, 1684586, 1685010, 1685417, 1685850, 1686283, 1686717, 1687145, 1687596, 1688028, 1688479, 1688922,
  1689336, 1689762, 1690186, 1690624, 1691048, 1691488, 1691934, 1692379, 1692795, 1693216, 1693666, 1694083, 1694491, 1694928,
  1695338, 1695779, 1696208, 1696657, 1697084, 1697490, 1697927, 1698342
], [
  1683331, 1684070, 1684823, 1685545, 1686291, 1687037, 1687805, 1688589, 1689317, 1690057, 1690809, 1691554, 1692321, 1693050,
  1693811, 1694514, 1695265, 1696018, 1696771, 1697490, 1698240
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check103 : checkRow 27000832 7349 4243 1683115 row103 = true := by
  decide +kernel

private def row104 : Row :=
  ⟨1713701, [
  1698779, 1699182, 1699616, 1700060, 1700485, 1700929, 1701340, 1701766, 1702196, 1702626, 1703067, 1703495, 1703936, 1704362,
  1704773, 1705210, 1705641, 1706073, 1706515, 1706946, 1707382, 1707817, 1708275, 1708704, 1709154, 1709573, 1709990, 1710429,
  1710864, 1711279, 1711715, 1712133, 1712566, 1712999, 1713447
], [
  1698962, 1699692, 1700456, 1701197, 1701935, 1702685, 1703435, 1704180, 1704903, 1705660, 1706428, 1707181, 1707928, 1708693,
  1709446, 1710184, 1710937, 1711675, 1712400, 1713170
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check104 : checkRow 27262976 7385 4264 1698416 row104 = true := by
  decide +kernel

private def row105 : Row :=
  ⟨1729040, [
  1713879, 1714305, 1714753, 1715187, 1715615, 1716054, 1716492, 1716925, 1717378, 1717825, 1718289, 1718719, 1719128, 1719557,
  1720004, 1720437, 1720863, 1721287, 1721732, 1722156, 1722571, 1723010, 1723422, 1723853, 1724309, 1724750, 1725159, 1725600,
  1726078, 1726539, 1726978, 1727375, 1727821, 1728237, 1728683
], [
  1713919, 1714675, 1715432, 1716179, 1716939, 1717708, 1718516, 1719229, 1719986, 1720742, 1721471, 1722227, 1722967, 1723696,
  1724458, 1725194, 1725998, 1726780, 1727498, 1728241, 1729010
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check105 : checkRow 27525120 7420 4284 1713701 row105 = true := by
  decide +kernel

private def row106 : Row :=
  ⟨1744365, [
  1729116, 1729529, 1729973, 1730421, 1730829, 1731254, 1731687, 1732123, 1732534, 1732963, 1733405, 1733842, 1734295, 1734739,
  1735142, 1735615, 1736062, 1736499, 1736943, 1737376, 1737817, 1738254, 1738688, 1739124, 1739580, 1740017, 1740443, 1740876,
  1741304, 1741733, 1742174, 1742616, 1743087, 1743531, 1743959
], [
  1729739, 1730514, 1731233, 1731991, 1732721, 1733470, 1734234, 1734983, 1735757, 1736516, 1737292, 1738037, 1738795, 1739578,
  1740329, 1741065, 1741819, 1742586, 1743363, 1744119
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check106 : checkRow 27787264 7455 4305 1729040 row106 = true := by
  decide +kernel

private def row107 : Row :=
  ⟨1759651, [
  1744403, 1744784, 1745223, 1745664, 1746099, 1746560, 1746985, 1747440, 1747851, 1748290, 1748711, 1749154, 1749597, 1750051,
  1750490, 1750927, 1751344, 1751788, 1752210, 1752628, 1753062, 1753514, 1753963, 1754392, 1754855, 1755295, 1755747, 1756179,
  1756607, 1757061, 1757501, 1757934, 1758375, 1758837, 1759284
], [
  1744838, 1745594, 1746371, 1747136, 1747876, 1748614, 1749381, 1750158, 1750912, 1751669, 1752395, 1753127, 1753917, 1754693,
  1755450, 1756220, 1756972, 1757762, 1758518, 1759298
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check107 : checkRow 28049408 7490 4325 1744365 row107 = true := by
  decide +kernel

private def row108 : Row :=
  ⟨1774897, [
  1759726, 1760171, 1760615, 1761054, 1761478, 1761912, 1762334, 1762756, 1763202, 1763636, 1764067, 1764516, 1764952, 1765386,
  1765797, 1766253, 1766695, 1767139, 1767598, 1768016, 1768461, 1768893, 1769322, 1769767, 1770210, 1770682, 1771142, 1771585,
  1772021, 1772448, 1772888, 1773317, 1773768, 1774206, 1774641
], [
  1760062, 1760819, 1761579, 1762314, 1763065, 1763816, 1764584, 1765334, 1766085, 1766854, 1767633, 1768380, 1769130, 1769880,
  1770682, 1771471, 1772227, 1772978, 1773746, 1774494
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check108 : checkRow 28311552 7525 4345 1759651 row108 = true := by
  decide +kernel

private def row109 : Row :=
  ⟨1790108, [
  1775076, 1775520, 1775979, 1776410, 1776835, 1777281, 1777736, 1778181, 1778614, 1779063, 1779508, 1779943, 1780389, 1780829,
  1781278, 1781724, 1782140, 1782553, 1782998, 1783443, 1783886, 1784328, 1784791, 1785221, 1785663, 1786084, 1786514, 1786954,
  1787399, 1787860, 1788287, 1788713, 1789135, 1789588, 1790028
], [
  1775253, 1776043, 1776779, 1777543, 1778325, 1779093, 1779849, 1780613, 1781383, 1782136, 1782869, 1783638, 1784421, 1785191,
  1785932, 1786689, 1787451, 1788227, 1788946, 1789727
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check109 : checkRow 28573696 7560 4365 1774897 row109 = true := by
  decide +kernel

private def row110 : Row :=
  ⟨1805352, [
  1790463, 1790906, 1791369, 1791829, 1792263, 1792693, 1793136, 1793576, 1794023, 1794462, 1794915, 1795376, 1795814, 1796244,
  1796665, 1797132, 1797549, 1797994, 1798435, 1798883, 1799329, 1799766, 1800217, 1800662, 1801101, 1801556, 1801991, 1802436,
  1802867, 1803308, 1803738, 1804189, 1804634, 1805078
], [
  1790476, 1791271, 1792032, 1792801, 1793562, 1794337, 1795129, 1795886, 1796623, 1797395, 1798146, 1798928, 1799695, 1800460,
  1801237, 1802004, 1802756, 1803516, 1804292, 1805059
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check110 : checkRow 28835840 7595 4385 1790108 row110 = true := by
  decide +kernel

private def row111 : Row :=
  ⟨1820645, [
  1805524, 1805961, 1806411, 1806853, 1807302, 1807730, 1808167, 1808623, 1809063, 1809485, 1809930, 1810375, 1810804, 1811278,
  1811715, 1812179, 1812593, 1813028, 1813448, 1813889, 1814336, 1814790, 1815244, 1815693, 1816144, 1816613, 1817073, 1817520,
  1817961, 1818418, 1818846, 1819304, 1819754, 1820208
], [
  1805821, 1806591, 1807359, 1808118, 1808884, 1809631, 1810408, 1811188, 1811957, 1812696, 1813449, 1814206, 1815004, 1815779,
  1816582, 1817367, 1818135, 1818910, 1819687, 1820500
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check111 : checkRow 29097984 7629 4405 1805352 row111 = true := by
  decide +kernel

private def row112 : Row :=
  ⟨1835828, [
  1820692, 1821120, 1821584, 1822023, 1822453, 1822898, 1823337, 1823777, 1824208, 1824621, 1825079, 1825507, 1825951, 1826390,
  1826840, 1827289, 1827730, 1828192, 1828640, 1829074, 1829510, 1829965, 1830426, 1830876, 1831313, 1831770, 1832213, 1832644,
  1833093, 1833539, 1833988, 1834467, 1834902, 1835336, 1835804
], [
  1821259, 1822043, 1822812, 1823568, 1824319, 1825067, 1825831, 1826603, 1827368, 1828152, 1828915, 1829691, 1830482, 1831248,
  1832036, 1832788, 1833552, 1834343, 1835106
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check112 : checkRow 29360128 7663 4425 1820645 row112 = true := by
  decide +kernel

private def row113 : Row :=
  ⟨1851080, [
  1836236, 1836674, 1837130, 1837570, 1838034, 1838486, 1838933, 1839369, 1839828, 1840292, 1840738, 1841197, 1841669, 1842125,
  1842580, 1843014, 1843434, 1843877, 1844311, 1844757, 1845199, 1845646, 1846072, 1846515, 1846956, 1847406, 1847858, 1848307,
  1848762, 1849229, 1849696, 1850157, 1850611, 1851067
], [
  1835916, 1836659, 1837437, 1838222, 1839009, 1839779, 1840575, 1841377, 1842168, 1842930, 1843683, 1844419, 1845210, 1845960,
  1846736, 1847493, 1848284, 1849074, 1849879, 1850671
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check113 : checkRow 29622272 7698 4444 1835828 row113 = true := by
  decide +kernel

private def row114 : Row :=
  ⟨1866444, [
  1851521, 1851988, 1852416, 1852869, 1853325, 1853760, 1854235, 1854712, 1855171, 1855595, 1856059, 1856519, 1856954, 1857425,
  1857879, 1858336, 1858797, 1859255, 1859700, 1860150, 1860606, 1861040, 1861511, 1861957, 1862401, 1862887, 1863341, 1863777,
  1864219, 1864653, 1865106, 1865587, 1866034
], [
  1851464, 1852245, 1853007, 1853792, 1854622, 1855406, 1856185, 1856954, 1857752, 1858546, 1859335, 1860119, 1860886, 1861681,
  1862458, 1863279, 1864028, 1864809, 1865605, 1866409
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check114 : checkRow 29884416 7732 4464 1851080 row114 = true := by
  decide +kernel

private def row115 : Row :=
  ⟨1881720, [
  1866512, 1866954, 1867387, 1867824, 1868290, 1868740, 1869180, 1869656, 1870104, 1870567, 1871019, 1871469, 1871926, 1872373,
  1872800, 1873266, 1873716, 1874162, 1874626, 1875084, 1875553, 1875993, 1876452, 1876901, 1877376, 1877841, 1878285, 1878744,
  1879186, 1879626, 1880069, 1880540, 1880990, 1881447
], [
  1867180, 1867945, 1868731, 1869522, 1870306, 1871106, 1871876, 1872643, 1873436, 1874213, 1875014, 1875790, 1876575, 1877387,
  1878180, 1878960, 1879725, 1880526, 1881315
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check115 : checkRow 30146560 7765 4484 1866444 row115 = true := by
  decide +kernel

private def row116 : Row :=
  ⟨1896956, [
  1881916, 1882352, 1882786, 1883232, 1883645, 1884093, 1884551, 1884991, 1885464, 1885912, 1886360, 1886810, 1887251, 1887712,
  1888175, 1888620, 1889091, 1889559, 1890008, 1890443, 1890915, 1891371, 1891832, 1892289, 1892772, 1893217, 1893671, 1894130,
  1894570, 1895030, 1895500, 1895988, 1896452, 1896921
], [
  1882107, 1882857, 1883594, 1884359, 1885157, 1885947, 1886736, 1887502, 1888306, 1889095, 1889898, 1890668, 1891461, 1892262,
  1893054, 1893859, 1894642, 1895444, 1896263
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check116 : checkRow 30408704 7799 4503 1881720 row116 = true := by
  decide +kernel

private def row117 : Row :=
  ⟨1912154, [
  1897361, 1897808, 1898267, 1898717, 1899162, 1899604, 1900073, 1900532, 1900996, 1901434, 1901877, 1902334, 1902784, 1903241,
  1903696, 1904139, 1904596, 1905050, 1905509, 1905977, 1906443, 1906899, 1907333, 1907809, 1908268, 1908720, 1909194, 1909654,
  1910109, 1910574, 1911033, 1911489, 1911932
], [
  1897072, 1897844, 1898626, 1899413, 1900201, 1900993, 1901761, 1902538, 1903321, 1904110, 1904894, 1905677, 1906487, 1907270,
  1908086, 1908878, 1909681, 1910475, 1911270, 1912045
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check117 : checkRow 30670848 7833 4522 1896956 row117 = true := by
  decide +kernel

private def row118 : Row :=
  ⟨1927204, [
  1912385, 1912838, 1913277, 1913739, 1914193, 1914626, 1915076, 1915524, 1915976, 1916438, 1916902, 1917354, 1917805, 1918282,
  1918711, 1919132, 1919603, 1920034, 1920503, 1920949, 1921398, 1921850, 1922293, 1922763, 1923233, 1923686, 1924151, 1924627,
  1925083, 1925535, 1925963, 1926408, 1926868
], [
  1912825, 1913606, 1914386, 1915146, 1915928, 1916734, 1917529, 1918324, 1919056, 1919850, 1920643, 1921408, 1922183, 1922990,
  1923801, 1924602, 1925395, 1926155, 1926937
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check118 : checkRow 30932992 7866 4542 1912154 row118 = true := by
  decide +kernel

private def row119 : Row :=
  ⟨1942384, [
  1927320, 1927790, 1928239, 1928694, 1929150, 1929621, 1930080, 1930528, 1930976, 1931436, 1931882, 1932374, 1932851, 1933281,
  1933759, 1934233, 1934673, 1935141, 1935609, 1936071, 1936523, 1936967, 1937431, 1937886, 1938330, 1938797, 1939261, 1939719,
  1940182, 1940637, 1941093, 1941545, 1942003
], [
  1927734, 1928521, 1929323, 1930120, 1930895, 1931675, 1932513, 1933286, 1934120, 1934882, 1935701, 1936502, 1937281, 1938063,
  1938863, 1939656, 1940448, 1941239, 1942037
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check119 : checkRow 31195136 7899 4561 1927204 row119 = true := by
  decide +kernel

private def row120 : Row :=
  ⟨1957543, [
  1942442, 1942900, 1943354, 1943805, 1944243, 1944716, 1945159, 1945615, 1946080, 1946538, 1946976, 1947428, 1947892, 1948373,
  1948855, 1949331, 1949795, 1950249, 1950708, 1951151, 1951615, 1952091, 1952556, 1953002, 1953465, 1953921, 1954380, 1954851,
  1955341, 1955785, 1956256, 1956722, 1957186
], [
  1942816, 1943596, 1944367, 1945156, 1945955, 1946720, 1947515, 1948334, 1949155, 1949967, 1950756, 1951537, 1952352, 1953134,
  1953944, 1954737, 1955567, 1956358, 1957166
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check120 : checkRow 31457280 7932 4580 1942384 row120 = true := by
  decide +kernel

private def row121 : Row :=
  ⟨1972741, [
  1957607, 1958067, 1958530, 1958990, 1959445, 1959882, 1960356, 1960830, 1961296, 1961755, 1962202, 1962674, 1963148, 1963615,
  1964071, 1964538, 1965016, 1965492, 1965964, 1966412, 1966894, 1967346, 1967784, 1968240, 1968717, 1969177, 1969640, 1970081,
  1970555, 1971031, 1971478, 1971951, 1972428
], [
  1957921, 1958713, 1959517, 1960299, 1961124, 1961904, 1962718, 1963531, 1964331, 1965136, 1965976, 1966770, 1967551, 1968346,
  1969154, 1969937, 1970742, 1971548, 1972373
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check121 : checkRow 31719424 7965 4599 1957543 row121 = true := by
  decide +kernel

private def row122 : Row :=
  ⟨1987890, [
  1972866, 1973334, 1973815, 1974259, 1974726, 1975179, 1975641, 1976092, 1976550, 1977019, 1977487, 1977943, 1978422, 1978888,
  1979335, 1979805, 1980312, 1980779, 1981225, 1981681, 1982159, 1982627, 1983107, 1983544, 1984010, 1984473, 1984929, 1985386,
  1985839, 1986303, 1986741, 1987208, 1987691
], [
  1973152, 1973974, 1974756, 1975538, 1976345, 1977131, 1977944, 1978762, 1979551, 1980411, 1981188, 1981988, 1982824, 1983611,
  1984411, 1985194, 1985986, 1986768, 1987591
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check122 : checkRow 31981568 7998 4618 1972741 row122 = true := by
  decide +kernel

private def row123 : Row :=
  ⟨2003091, [
  1988166, 1988629, 1989074, 1989546, 1990018, 1990480, 1990963, 1991435, 1991887, 1992362, 1992821, 1993294, 1993750, 1994213,
  1994688, 1995164, 1995619, 1996080, 1996559, 1997031, 1997482, 1997951, 1998429, 1998876, 1999319, 1999798, 2000281, 2000735,
  2001219, 2001705, 2002159, 2002639
], [
  1988391, 1989193, 1990012, 1990819, 1991643, 1992440, 1993250, 1994057, 1994872, 1995667, 1996472, 1997291, 1998094, 1998892,
  1999688, 2000508, 2001339, 2002140, 2002952
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check123 : checkRow 32243712 8031 4637 1987890 row123 = true := by
  decide +kernel

private def row124 : Row :=
  ⟨2018258, [
  2003098, 2003560, 2004020, 2004486, 2004968, 2005437, 2005889, 2006348, 2006826, 2007303, 2007783, 2008256, 2008730, 2009191,
  2009652, 2010125, 2010597, 2011055, 2011497, 2011962, 2012453, 2012909, 2013364, 2013853, 2014326, 2014792, 2015257, 2015730,
  2016192, 2016651, 2017127, 2017578, 2018049
], [
  2003755, 2004562, 2005398, 2006179, 2007004, 2007823, 2008640, 2009453, 2010269, 2011062, 2011841, 2012683, 2013469, 2014297,
  2015107, 2015917, 2016713, 2017524
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check124 : checkRow 32505856 8063 4656 2003091 row124 = true := by
  decide +kernel

private def row125 : Row :=
  ⟨2033399, [
  2018504, 2018968, 2019440, 2019933, 2020391, 2020853, 2021315, 2021755, 2022238, 2022694, 2023162, 2023640, 2024096, 2024550,
  2025040, 2025513, 2025992, 2026450, 2026896, 2027382, 2027867, 2028353, 2028814, 2029305, 2029788, 2030249, 2030721, 2031197,
  2031651, 2032122, 2032580, 2033047
], [
  2018330, 2019130, 2019959, 2020759, 2021550, 2022362, 2023162, 2023969, 2024772, 2025601, 2026414, 2027221, 2028046, 2028874,
  2029709, 2030522, 2031334, 2032144, 2032947
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check125 : checkRow 32768000 8096 4674 2018258 row125 = true := by
  decide +kernel

private def row126 : Row :=
  ⟨2048560, [
  2033525, 2033956, 2034424, 2034888, 2035362, 2035816, 2036295, 2036768, 2037225, 2037705, 2038197, 2038646, 2039128, 2039597,
  2040057, 2040547, 2041013, 2041503, 2041959, 2042438, 2042908, 2043365, 2043832, 2044297, 2044775, 2045245, 2045717, 2046206,
  2046691, 2047160, 2047614, 2048089
], [
  2033733, 2034550, 2035350, 2036162, 2036968, 2037791, 2038599, 2039426, 2040239, 2041072, 2041880, 2042706, 2043505, 2044308,
  2045137, 2045960, 2046796, 2047598, 2048433
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check126 : checkRow 33030144 8128 4693 2033399 row126 = true := by
  decide +kernel

private def row127 : Row :=
  ⟨2063689, [
  2048585, 2049044, 2049515, 2049992, 2050464, 2050957, 2051426, 2051886, 2052358, 2052847, 2053321, 2053795, 2054281, 2054744,
  2055227, 2055704, 2056165, 2056644, 2057109, 2057580, 2058060, 2058524, 2059012, 2059464, 2059957, 2060419, 2060889, 2061343,
  2061799, 2062269, 2062722, 2063216
], [
  2049252, 2050062, 2050899, 2051721, 2052529, 2053359, 2054201, 2055002, 2055828, 2056649, 2057468, 2058273, 2059104, 2059926,
  2060735, 2061539, 2062320, 2063150
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check127 : checkRow 33292288 8160 4712 2048560 row127 = true := by
  decide +kernel

private def row128 : Row :=
  ⟨2078843, [
  2063689, 2064195, 2064658, 2065131, 2065580, 2066067, 2066531, 2066993, 2067460, 2067931, 2068397, 2068871, 2069350, 2069827,
  2070316, 2070775, 2071240, 2071730, 2072209, 2072677, 2073163, 2073619, 2074084, 2074545, 2075049, 2075532, 2076008, 2076492,
  2076969, 2077444, 2077896, 2078366
], [
  2063992, 2064820, 2065616, 2066430, 2067252, 2068045, 2068868, 2069690, 2070520, 2071340, 2072165, 2072995, 2073804, 2074611,
  2075456, 2076299, 2077134, 2077919, 2078748
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check128 : checkRow 33554432 8192 4730 2063689 row128 = true := by
  decide +kernel

private def row129 : Row :=
  ⟨2093862, [
  2078872, 2079370, 2079827, 2080323, 2080771, 2081253, 2081734, 2082207, 2082691, 2083173, 2083640, 2084091, 2084582, 2085056,
  2085524, 2085991, 2086460, 2086901, 2087376, 2087852, 2088318, 2088799, 2089283, 2089755, 2090227, 2090695, 2091160, 2091635,
  2092106, 2092577, 2093038, 2093503
], [
  2079596, 2080430, 2081238, 2082064, 2082902, 2083719, 2084531, 2085361, 2086146, 2086951, 2087768, 2088576, 2089416, 2090235,
  2091047, 2091880, 2092678, 2093489
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check129 : checkRow 33816576 8224 4749 2078843 row129 = true := by
  decide +kernel

private def row130 : Row :=
  ⟨2108859, [
  2093985, 2094467, 2094926, 2095420, 2095901, 2096374, 2096836, 2097312, 2097782, 2098256, 2098717, 2099174, 2099646, 2100110,
  2100590, 2101064, 2101553, 2102027, 2102489, 2102957, 2103435, 2103892, 2104374, 2104851, 2105342, 2105806, 2106297, 2106775,
  2107239, 2107694, 2108169, 2108664
], [
  2094323, 2095138, 2095968, 2096773, 2097605, 2098414, 2099212, 2100025, 2100840, 2101684, 2102491, 2103313, 2104127, 2104963,
  2105780, 2106619, 2107426, 2108235
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check130 : checkRow 34078720 8256 4767 2093862 row130 = true := by
  decide +kernel

private def row131 : Row :=
  ⟨2123972, [
  2109111, 2109563, 2110061, 2110515, 2110974, 2111464, 2111950, 2112422, 2112921, 2113392, 2113867, 2114338, 2114805, 2115289,
  2115764, 2116266, 2116751, 2117234, 2117709, 2118182, 2118666, 2119153, 2119649, 2120137, 2120601, 2121070, 2121561, 2122021,
  2122506, 2122995, 2123484, 2123961
], [
  2109048, 2109867, 2110667, 2111494, 2112319, 2113178, 2114009, 2114800, 2115636, 2116484, 2117325, 2118148, 2118987, 2119840,
  2120670, 2121490, 2122305, 2123134
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check131 : checkRow 34340864 8288 4785 2108859 row131 = true := by
  decide +kernel

private def row132 : Row :=
  ⟨2138970, [
  2124434, 2124912, 2125370, 2125867, 2126349, 2126804, 2127245, 2127717, 2128182, 2128678, 2129153, 2129623, 2130101, 2130593,
  2131083, 2131558, 2132013, 2132473, 2132948, 2133445, 2133930, 2134408, 2134911, 2135397, 2135868, 2136352, 2136817, 2137292,
  2137745, 2138235, 2138733
], [
  2123983, 2124800, 2125616, 2126461, 2127231, 2128041, 2128891, 2129712, 2130538, 2131397, 2132196, 2132982, 2133843, 2134692,
  2135538, 2136361, 2137169, 2137977, 2138841
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check132 : checkRow 34603008 8320 4803 2123972 row132 = true := by
  decide +kernel

private def row133 : Row :=
  ⟨2154052, [
  2139248, 2139737, 2140213, 2140702, 2141190, 2141678, 2142147, 2142669, 2143134, 2143605, 2144079, 2144575, 2145061, 2145534,
  2146010, 2146479, 2146961, 2147443, 2147917, 2148399, 2148884, 2149339, 2149831, 2150298, 2150780, 2151263, 2151739, 2152205,
  2152702, 2153211, 2153660
], [
  2139708, 2140547, 2141369, 2142222, 2143076, 2143879, 2144735, 2145577, 2146391, 2147205, 2148049, 2148884, 2149701, 2150517,
  2151339, 2152174, 2153036, 2153863
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check133 : checkRow 34865152 8351 4822 2138970 row133 = true := by
  decide +kernel

private def row134 : Row :=
  ⟨2169168, [
  2154153, 2154616, 2155104, 2155611, 2156091, 2156587, 2157044, 2157529, 2157988, 2158493, 2158980, 2159473, 2159963, 2160440,
  2160934, 2161423, 2161920, 2162393, 2162841, 2163350, 2163817, 2164296, 2164805, 2165290, 2165772, 2166256, 2166741, 2167208,
  2167691, 2168167, 2168645, 2169156
], [
  2154681, 2155538, 2156390, 2157200, 2158024, 2158878, 2159717, 2160555, 2161418, 2162256, 2163073, 2163907, 2164758, 2165592,
  2166437, 2167254, 2168085, 2168939
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check134 : checkRow 35127296 8382 4840 2154052 row134 = true := by
  decide +kernel

private def row135 : Row :=
  ⟨2184255, [
  2169650, 2170156, 2170639, 2171117, 2171592, 2172082, 2172565, 2173061, 2173528, 2174008, 2174475, 2174975, 2175448, 2175928,
  2176414, 2176896, 2177398, 2177898, 2178382, 2178874, 2179359, 2179813, 2180303, 2180785, 2181261, 2181756, 2182237, 2182723,
  2183215, 2183702, 2184193
], [
  2169797, 2170657, 2171489, 2172316, 2173176, 2173990, 2174824, 2175664, 2176483, 2177344, 2178194, 2179038, 2179863, 2180691,
  2181529, 2182378, 2183226, 2184072
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check135 : checkRow 35389440 8414 4858 2169168 row135 = true := by
  decide +kernel

private def row136 : Row :=
  ⟨2199279, [
  2184674, 2185173, 2185657, 2186150, 2186629, 2187105, 2187576, 2188045, 2188538, 2189030, 2189534, 2190041, 2190508, 2191000,
  2191482, 2191988, 2192482, 2192976, 2193424, 2193917, 2194398, 2194893, 2195385, 2195866, 2196355, 2196820, 2197313, 2197796,
  2198268, 2198733, 2199222
], [
  2184921, 2185759, 2186601, 2187418, 2188254, 2189098, 2189973, 2190811, 2191656, 2192517, 2193340, 2194165, 2195031, 2195864,
  2196692, 2197530, 2198361, 2199180
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check136 : checkRow 35651584 8445 4876 2184255 row136 = true := by
  decide +kernel

private def row137 : Row :=
  ⟨2214355, [
  2199718, 2200206, 2200697, 2201189, 2201666, 2202155, 2202624, 2203130, 2203610, 2204121, 2204604, 2205116, 2205611, 2206114,
  2206590, 2207066, 2207539, 2208034, 2208502, 2209004, 2209494, 2209996, 2210495, 2210980, 2211476, 2211956, 2212444, 2212939,
  2213409, 2213876
], [
  2200039, 2200891, 2201716, 2202553, 2203393, 2204276, 2205138, 2206012, 2206846, 2207654, 2208488, 2209343, 2210203, 2211062,
  2211911, 2212752, 2213578
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check137 : checkRow 35913728 8476 4894 2199279 row137 = true := by
  decide +kernel

private def row138 : Row :=
  ⟨2229453, [
  2214365, 2214844, 2215324, 2215818, 2216285, 2216794, 2217290, 2217786, 2218267, 2218760, 2219272, 2219779, 2220245, 2220764,
  2221260, 2221755, 2222226, 2222705, 2223216, 2223734, 2224223, 2224697, 2225203, 2225708, 2226185, 2226661, 2227140, 2227624,
  2228117, 2228583, 2229081
], [
  2214417, 2215234, 2216083, 2216930, 2217800, 2218638, 2219518, 2220360, 2221244, 2222085, 2222925, 2223810, 2224640, 2225500,
  2226348, 2227179, 2228028, 2228858
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check138 : checkRow 36175872 8506 4911 2214355 row138 = true := by
  decide +kernel

private def row139 : Row :=
  ⟨2244481, [
  2229585, 2230069, 2230551, 2231048, 2231567, 2232047, 2232550, 2233032, 2233525, 2234015, 2234492, 2234987, 2235469, 2235975,
  2236456, 2236918, 2237422, 2237945, 2238435, 2238934, 2239421, 2239897, 2240411, 2240868, 2241354, 2241851, 2242363, 2242843,
  2243307, 2243783, 2244294
], [
  2229711, 2230558, 2231426, 2232290, 2233134, 2233990, 2234815, 2235671, 2236519, 2237355, 2238243, 2239080, 2239930, 2240773,
  2241617, 2242480, 2243304, 2244155
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check139 : checkRow 36438016 8537 4929 2229453 row139 = true := by
  decide +kernel

private def row140 : Row :=
  ⟨2259433, [
  2244766, 2245261, 2245736, 2246218, 2246704, 2247201, 2247720, 2248229, 2248730, 2249222, 2249703, 2250202, 2250685, 2251203,
  2251702, 2252147, 2252612, 2253127, 2253622, 2254118, 2254598, 2255096, 2255549, 2256041, 2256490, 2256980, 2257480, 2257978,
  2258486, 2258975
], [
  2244986, 2245826, 2246663, 2247538, 2248420, 2249282, 2250114, 2250989, 2251838, 2252637, 2253515, 2254366, 2255209, 2256023,
  2256818, 2257701, 2258575, 2259413
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check140 : checkRow 36700160 8568 4947 2244481 row140 = true := by
  decide +kernel

private def row141 : Row :=
  ⟨2274583, [
  2259456, 2259969, 2260470, 2260976, 2261478, 2261973, 2262463, 2262959, 2263448, 2263951, 2264453, 2264925, 2265450, 2265934,
  2266434, 2266919, 2267425, 2267950, 2268451, 2268972, 2269471, 2269982, 2270471, 2270946, 2271439, 2271941, 2272431, 2272933,
  2273431, 2273924, 2274405
], [
  2260289, 2261162, 2262021, 2262875, 2263743, 2264594, 2265456, 2266301, 2267175, 2268058, 2268944, 2269827, 2270672, 2271515,
  2272376, 2273225, 2274092
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check141 : checkRow 36962304 8598 4965 2259433 row141 = true := by
  decide +kernel

private def row142 : Row :=
  ⟨2289574, [
  2274880, 2275368, 2275871, 2276349, 2276823, 2277323, 2277820, 2278318, 2278792, 2279294, 2279802, 2280289, 2280787, 2281274,
  2281778, 2282298, 2282790, 2283274, 2283778, 2284288, 2284790, 2285290, 2285762, 2286253, 2286744, 2287220, 2287710, 2288214,
  2288710, 2289217
], [
  2274909, 2275778, 2276602, 2277450, 2278323, 2279162, 2280032, 2280886, 2281744, 2282625, 2283464, 2284349, 2285218, 2286038,
  2286893, 2287746, 2288606, 2289484
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check142 : checkRow 37224448 8629 4982 2274583 row142 = true := by
  decide +kernel

private def row143 : Row :=
  ⟨2304655, [
  2289735, 2290222, 2290736, 2291250, 2291750, 2292246, 2292754, 2293251, 2293734, 2294235, 2294719, 2295189, 2295690, 2296194,
  2296676, 2297203, 2297689, 2298193, 2298702, 2299192, 2299688, 2300207, 2300698, 2301170, 2301689, 2302181, 2302681, 2303176,
  2303691, 2304167
], [
  2290350, 2291242, 2292090, 2292982, 2293836, 2294676, 2295508, 2296383, 2297269, 2298113, 2298994, 2299852, 2300717, 2301581,
  2302431, 2303296, 2304152
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check143 : checkRow 37486592 8659 5000 2289574 row143 = true := by
  decide +kernel

private def row144 : Row :=
  ⟨2319602, [
  2304688, 2305168, 2305649, 2306166, 2306658, 2307158, 2307646, 2308121, 2308618, 2309109, 2309629, 2310152, 2310646, 2311132,
  2311616, 2312104, 2312596, 2313096, 2313603, 2314102, 2314602, 2315101, 2315587, 2316079, 2316585, 2317101, 2317581, 2318085,
  2318561, 2319069, 2319573
], [
  2305030, 2305870, 2306738, 2307595, 2308438, 2309304, 2310190, 2311047, 2311885, 2312730, 2313616, 2314467, 2315351, 2316188,
  2317068, 2317913, 2318771
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check144 : checkRow 37748736 8689 5017 2304655 row144 = true := by
  decide +kernel

private def row145 : Row :=
  ⟨2334718, [
  2320081, 2320570, 2321056, 2321561, 2322077, 2322591, 2323100, 2323624, 2324125, 2324587, 2325109, 2325605, 2326115, 2326608,
  2327114, 2327628, 2328117, 2328612, 2329143, 2329665, 2330165, 2330658, 2331152, 2331654, 2332162, 2332668, 2333160, 2333674,
  2334188, 2334681
], [
  2319660, 2320509, 2321372, 2322253, 2323139, 2324038, 2324872, 2325750, 2326608, 2327494, 2328344, 2329244, 2330129, 2330986,
  2331842, 2332724, 2333591, 2334478
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check145 : checkRow 38010880 8720 5034 2319602 row145 = true := by
  decide +kernel

private def row146 : Row :=
  ⟨2349759, [
  2335184, 2335698, 2336241, 2336741, 2337216, 2337721, 2338238, 2338737, 2339227, 2339714, 2340212, 2340729, 2341235, 2341721,
  2342201, 2342709, 2343235, 2343736, 2344237, 2344756, 2345243, 2345741, 2346249, 2346750, 2347247, 2347744, 2348278, 2348779,
  2349285
], [
  2335340, 2336263, 2337125, 2338004, 2338847, 2339705, 2340581, 2341446, 2342285, 2343193, 2344057, 2344945, 2345795, 2346675,
  2347527, 2348434, 2349298
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check146 : checkRow 38273024 8750 5052 2334718 row146 = true := by
  decide +kernel

private def row147 : Row :=
  ⟨2364789, [
  2349776, 2350245, 2350760, 2351266, 2351752, 2352238, 2352744, 2353255, 2353763, 2354243, 2354756, 2355257, 2355743, 2356258,
  2356757, 2357244, 2357749, 2358267, 2358780, 2359277, 2359804, 2360329, 2360815, 2361342, 2361848, 2362361, 2362856, 2363355,
  2363861, 2364367
], [
  2350132, 2351006, 2351863, 2352730, 2353604, 2354470, 2355341, 2356203, 2357064, 2357924, 2358824, 2359713, 2360599, 2361486,
  2362370, 2363235, 2364112
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check147 : checkRow 38535168 8779 5069 2349759 row147 = true := by
  decide +kernel

private def row148 : Row :=
  ⟨2379786, [
  2364911, 2365411, 2365902, 2366403, 2366919, 2367420, 2367932, 2368456, 2368965, 2369473, 2369985, 2370467, 2370980, 2371483,
  2372001, 2372537, 2373038, 2373537, 2374048, 2374526, 2375015, 2375516, 2376021, 2376511, 2377020, 2377526, 2378030, 2378527,
  2379044, 2379542
], [
  2365016, 2365878, 2366749, 2367620, 2368528, 2369401, 2370290, 2371143, 2372032, 2372935, 2373807, 2374664, 2375516, 2376387,
  2377264, 2378119, 2379005
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check148 : checkRow 38797312 8809 5086 2364789 row148 = true := by
  decide +kernel

private def row149 : Row :=
  ⟨2394890, [
  2380054, 2380546, 2381060, 2381561, 2382081, 2382572, 2383086, 2383608, 2384093, 2384624, 2385132, 2385642, 2386165, 2386628,
  2387155, 2387650, 2388160, 2388645, 2389172, 2389700, 2390206, 2390731, 2391198, 2391698, 2392206, 2392751, 2393287, 2393796,
  2394328, 2394842
], [
  2379869, 2380739, 2381627, 2382510, 2383388, 2384269, 2385162, 2386051, 2386902, 2387765, 2388633, 2389543, 2390427, 2391287,
  2392154, 2393099, 2393995
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check149 : checkRow 39059456 8839 5103 2379786 row149 = true := by
  decide +kernel

private def row150 : Row :=
  ⟨2409895, [
  2395358, 2395852, 2396365, 2396882, 2397381, 2397866, 2398375, 2398878, 2399389, 2399915, 2400435, 2400937, 2401439, 2401956,
  2402461, 2402957, 2403472, 2403966, 2404498, 2404997, 2405516, 2406048, 2406571, 2407058, 2407567, 2408080, 2408587, 2409073,
  2409587
], [
  2394890, 2395780, 2396664, 2397525, 2398387, 2399268, 2400179, 2401062, 2401930, 2402803, 2403676, 2404576, 2405454, 2406386,
  2407228, 2408117, 2408982, 2409865
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check150 : checkRow 39321600 8869 5120 2394890 row150 = true := by
  decide +kernel

private def row151 : Row :=
  ⟨2424907, [
  2410098, 2410613, 2411126, 2411660, 2412186, 2412710, 2413214, 2413729, 2414223, 2414733, 2415260, 2415767, 2416273, 2416798,
  2417274, 2417776, 2418276, 2418777, 2419296, 2419799, 2420310, 2420821, 2421350, 2421857, 2422371, 2422879, 2423374, 2423872,
  2424375, 2424890
], [
  2410736, 2411665, 2412569, 2413450, 2414322, 2415220, 2416103, 2416997, 2417843, 2418717, 2419585, 2420478, 2421388, 2422260,
  2423142, 2424010, 2424884
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check151 : checkRow 39583744 8898 5138 2409895 row151 = true := by
  decide +kernel

private def row152 : Row :=
  ⟨2439815, [
  2425404, 2425920, 2426427, 2426924, 2427433, 2427937, 2428447, 2428977, 2429479, 2429984, 2430458, 2430963, 2431478, 2431973,
  2432496, 2432993, 2433512, 2434038, 2434546, 2435047, 2435554, 2436055, 2436554, 2437063, 2437563, 2438094, 2438591, 2439130,
  2439650
], [
  2425771, 2426653, 2427527, 2428396, 2429303, 2430166, 2431023, 2431905, 2432792, 2433672, 2434569, 2435433, 2436299, 2437192,
  2438075, 2438954
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check152 : checkRow 39845888 8928 5155 2424907 row152 = true := by
  decide +kernel

private def row153 : Row :=
  ⟨2454858, [
  2440154, 2440695, 2441199, 2441710, 2442222, 2442724, 2443253, 2443761, 2444258, 2444766, 2445273, 2445774, 2446287, 2446789,
  2447311, 2447811, 2448317, 2448828, 2449382, 2449910, 2450437, 2450945, 2451470, 2451979, 2452509, 2453030, 2453528, 2454060,
  2454571
], [
  2439862, 2440767, 2441652, 2442542, 2443431, 2444304, 2445187, 2446051, 2446938, 2447826, 2448707, 2449633, 2450538, 2451444,
  2452347, 2453226, 2454143
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check153 : checkRow 40108032 8957 5171 2439815 row153 = true := by
  decide +kernel

private def row154 : Row :=
  ⟨2469725, [
  2455090, 2455588, 2456115, 2456641, 2457128, 2457625, 2458136, 2458660, 2459163, 2459668, 2460195, 2460706, 2461209, 2461733,
  2462273, 2462774, 2463282, 2463802, 2464313, 2464838, 2465331, 2465824, 2466335, 2466842, 2467334, 2467853, 2468367, 2468877,
  2469378
], [
  2455025, 2455920, 2456811, 2457661, 2458549, 2459437, 2460340, 2461212, 2462127, 2462996, 2463890, 2464801, 2465654, 2466528,
  2467395, 2468302, 2469181
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check154 : checkRow 40370176 8986 5188 2454858 row154 = true := by
  decide +kernel

private def row155 : Row :=
  ⟨2484775, [
  2469879, 2470406, 2470927, 2471437, 2471954, 2472465, 2472959, 2473500, 2474016, 2474545, 2475066, 2475624, 2476135, 2476648,
  2477172, 2477685, 2478215, 2478744, 2479280, 2479774, 2480292, 2480788, 2481339, 2481864, 2482367, 2482891, 2483410, 2483932,
  2484419
], [
  2470056, 2470956, 2471840, 2472723, 2473631, 2474535, 2475471, 2476372, 2477262, 2478174, 2479080, 2479957, 2480856, 2481781,
  2482661, 2483575, 2484437
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check155 : checkRow 40632320 9015 5205 2469725 row155 = true := by
  decide +kernel

private def row156 : Row :=
  ⟨2499710, [
  2484916, 2485410, 2485927, 2486421, 2486931, 2487441, 2487957, 2488484, 2488996, 2489503, 2490041, 2490582, 2491070, 2491591,
  2492118, 2492623, 2493141, 2493640, 2494141, 2494658, 2495198, 2495716, 2496249, 2496774, 2497285, 2497813, 2498327, 2498846,
  2499370
], [
  2485297, 2486175, 2487056, 2487937, 2488834, 2489739, 2490645, 2491532, 2492442, 2493323, 2494195, 2495104, 2496013, 2496915,
  2497822, 2498706, 2499627
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check156 : checkRow 40894464 9044 5222 2484775 row156 = true := by
  decide +kernel

private def row157 : Row :=
  ⟨2514594, [
  2499889, 2500411, 2500920, 2501437, 2501973, 2502494, 2502987, 2503515, 2504023, 2504539, 2505059, 2505543, 2506072, 2506582,
  2507105, 2507627, 2508132, 2508655, 2509170, 2509705, 2510235, 2510739, 2511263, 2511760, 2512283, 2512800, 2513309, 2513828,
  2514337
], [
  2500522, 2501411, 2502322, 2503189, 2504098, 2504989, 2505869, 2506752, 2507663, 2508548, 2509459, 2510373, 2511262, 2512146,
  2513050, 2513913
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check157 : checkRow 41156608 9073 5239 2499710 row157 = true := by
  decide +kernel

private def row158 : Row :=
  ⟨2529470, [
  2514839, 2515367, 2515893, 2516423, 2516957, 2517470, 2517971, 2518499, 2519026, 2519553, 2520049, 2520571, 2521077, 2521604,
  2522135, 2522670, 2523167, 2523669, 2524167, 2524679, 2525199, 2525698, 2526224, 2526716, 2527230, 2527749, 2528288, 2528811,
  2529331
], [
  2514796, 2515723, 2516635, 2517536, 2518413, 2519326, 2520217, 2521100, 2522030, 2522930, 2523794, 2524668, 2525551, 2526448,
  2527322, 2528243, 2529149
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check158 : checkRow 41418752 9102 5255 2514594 row158 = true := by
  decide +kernel

private def row159 : Row :=
  ⟨2544401, [
  2529844, 2530381, 2530917, 2531423, 2531941, 2532467, 2532986, 2533502, 2534030, 2534566, 2535078, 2535588, 2536142, 2536660,
  2537185, 2537705, 2538254, 2538780, 2539297, 2539824, 2540318, 2540853, 2541361, 2541895, 2542420, 2542918, 2543429, 2543948
], [
  2530055, 2530971, 2531851, 2532744, 2533659, 2534581, 2535466, 2536377, 2537295, 2538227, 2539145, 2540043, 2540931, 2541831,
  2542724, 2543602
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check159 : checkRow 41680896 9131 5272 2529470 row159 = true := by
  decide +kernel

private def row160 : Row :=
  ⟨2559336, [
  2544438, 2544975, 2545492, 2546004, 2546505, 2547016, 2547532, 2548045, 2548589, 2549106, 2549619, 2550144, 2550670, 2551182,
  2551701, 2552223, 2552748, 2553277, 2553807, 2554336, 2554826, 2555370, 2555896, 2556443, 2556954, 2557486, 2558027, 2558525,
  2559049
], [
  2544486, 2545402, 2546283, 2547158, 2548055, 2548978, 2549864, 2550768, 2551668, 2552573, 2553497, 2554394, 2555294, 2556228,
  2557136, 2558058, 2558943
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check160 : checkRow 41943040 9159 5288 2544401 row160 = true := by
  decide +kernel

private def row161 : Row :=
  ⟨2574297, [
  2559601, 2560120, 2560638, 2561145, 2561699, 2562221, 2562749, 2563291, 2563800, 2564352, 2564902, 2565438, 2565960, 2566459,
  2566985, 2567494, 2568030, 2568548, 2569103, 2569626, 2570128, 2570648, 2571168, 2571680, 2572202, 2572719, 2573257, 2573773
], [
  2559867, 2560774, 2561697, 2562605, 2563528, 2564455, 2565391, 2566278, 2567197, 2568094, 2569008, 2569922, 2570790, 2571698,
  2572613, 2573530
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check161 : checkRow 42205184 9188 5305 2559336 row161 = true := by
  decide +kernel

private def row162 : Row :=
  ⟨2589210, [
  2574297, 2574835, 2575380, 2575910, 2576444, 2576969, 2577484, 2578011, 2578515, 2579035, 2579574, 2580095, 2580610, 2581115,
  2581644, 2582161, 2582695, 2583234, 2583733, 2584258, 2584807, 2585346, 2585872, 2586383, 2586907, 2587431, 2587975, 2588496,
  2589015
], [
  2574432, 2575363, 2576283, 2577193, 2578101, 2578982, 2579902, 2580797, 2581698, 2582602, 2583509, 2584422, 2585357, 2586265,
  2587163, 2588095, 2588996
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check162 : checkRow 42467328 9216 5321 2574297 row162 = true := by
  decide +kernel

private def row163 : Row :=
  ⟨2604053, [
  2589524, 2590061, 2590580, 2591112, 2591632, 2592156, 2592696, 2593228, 2593782, 2594302, 2594797, 2595335, 2595849, 2596393,
  2596920, 2597402, 2597941, 2598448, 2598960, 2599475, 2599994, 2600533, 2601079, 2601600, 2602102, 2602640, 2603144, 2603673
], [
  2589902, 2590794, 2591708, 2592640, 2593561, 2594483, 2595371, 2596291, 2597178, 2598076, 2598964, 2599860, 2600780, 2601707,
  2602597, 2603493
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check163 : checkRow 42729472 9245 5338 2589210 row163 = true := by
  decide +kernel

private def row164 : Row :=
  ⟨2618966, [
  2604212, 2604732, 2605236, 2605761, 2606281, 2606817, 2607328, 2607852, 2608394, 2608920, 2609478, 2610021, 2610540, 2611070,
  2611588, 2612126, 2612643, 2613169, 2613711, 2614267, 2614781, 2615314, 2615822, 2616370, 2616894, 2617422, 2617949, 2618470
], [
  2604423, 2605314, 2606209, 2607141, 2608034, 2608954, 2609904, 2610827, 2611734, 2612642, 2613559, 2614500, 2615406, 2616322,
  2617236, 2618145
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check164 : checkRow 42991616 9273 5354 2604053 row164 = true := by
  decide +kernel

private def row165 : Row :=
  ⟨2633905, [
  2618989, 2619516, 2620027, 2620562, 2621096, 2621614, 2622165, 2622697, 2623201, 2623731, 2624281, 2624832, 2625331, 2625871,
  2626409, 2626943, 2627471, 2627980, 2628536, 2629043, 2629575, 2630143, 2630670, 2631184, 2631708, 2632245, 2632798, 2633335,
  2633864
], [
  2619048, 2619945, 2620855, 2621777, 2622709, 2623609, 2624556, 2625464, 2626397, 2627313, 2628226, 2629129, 2630093, 2630997,
  2631899, 2632841, 2633766
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check165 : checkRow 43253760 9301 5370 2618966 row165 = true := by
  decide +kernel

private def row166 : Row :=
  ⟨2648744, [
  2634388, 2634927, 2635459, 2636006, 2636544, 2637087, 2637611, 2638136, 2638661, 2639171, 2639696, 2640222, 2640754, 2641273,
  2641804, 2642308, 2642826, 2643362, 2643889, 2644409, 2644957, 2645483, 2646009, 2646552, 2647060, 2647589, 2648129, 2648662
], [
  2634691, 2635625, 2636561, 2637492, 2638384, 2639277, 2640196, 2641104, 2642015, 2642913, 2643823, 2644725, 2645656, 2646594,
  2647489, 2648424
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check166 : checkRow 43515904 9330 5387 2633905 row166 = true := by
  decide +kernel

private def row167 : Row :=
  ⟨2663655, [
  2649189, 2649727, 2650242, 2650762, 2651298, 2651850, 2652388, 2652910, 2653449, 2654002, 2654507, 2655039, 2655551, 2656069,
  2656615, 2657121, 2657664, 2658215, 2658775, 2659339, 2659873, 2660416, 2660948, 2661464, 2662006, 2662528, 2663041, 2663590
], [
  2649345, 2650243, 2651152, 2652102, 2652999, 2653962, 2654857, 2655745, 2656679, 2657583, 2658539, 2659512, 2660443, 2661364,
  2662284, 2663171
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check167 : checkRow 43778048 9358 5403 2648744 row167 = true := by
  decide +kernel

private def row168 : Row :=
  ⟨2678553, [
  2664136, 2664665, 2665198, 2665748, 2666273, 2666780, 2667317, 2667832, 2668362, 2668884, 2669422, 2669946, 2670490, 2671015,
  2671551, 2672103, 2672634, 2673183, 2673715, 2674236, 2674765, 2675297, 2675828, 2676351, 2676926, 2677479, 2678017, 2678552
], [
  2664127, 2665071, 2665984, 2666874, 2667793, 2668692, 2669621, 2670544, 2671475, 2672400, 2673344, 2674256, 2675177, 2676093,
  2677040, 2678001
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check168 : checkRow 44040192 9386 5419 2663655 row168 = true := by
  decide +kernel

private def row169 : Row :=
  ⟨2693393, [
  2679082, 2679604, 2680134, 2680673, 2681186, 2681733, 2682268, 2682793, 2683312, 2683843, 2684383, 2684932, 2685481, 2685999,
  2686534, 2687082, 2687628, 2688160, 2688687, 2689216, 2689727, 2690282, 2690806, 2691357, 2691897, 2692417, 2692959
], [
  2678930, 2679822, 2680754, 2681673, 2682589, 2683508, 2684436, 2685390, 2686296, 2687227, 2688168, 2689092, 2689994, 2690938,
  2691863, 2692791
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check169 : checkRow 44302336 9414 5435 2678553 row169 = true := by
  decide +kernel

private def row170 : Row :=
  ⟨2708355, [
  2693499, 2694051, 2694589, 2695143, 2695692, 2696228, 2696777, 2697289, 2697828, 2698370, 2698929, 2699416, 2699956, 2700512,
  2701069, 2701608, 2702143, 2702675, 2703222, 2703764, 2704318, 2704874, 2705399, 2705930, 2706470, 2706997, 2707519, 2708070
], [
  2693731, 2694660, 2695623, 2696581, 2697460, 2698408, 2699322, 2700261, 2701219, 2702143, 2703081, 2704006, 2704974, 2705884,
  2706822, 2707728
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check170 : checkRow 44564480 9441 5451 2693393 row170 = true := by
  decide +kernel

private def row171 : Row :=
  ⟨2723262, [
  2708598, 2709102, 2709639, 2710196, 2710728, 2711275, 2711802, 2712337, 2712882, 2713412, 2713945, 2714480, 2715021, 2715583,
  2716126, 2716655, 2717197, 2717728, 2718260, 2718797, 2719344, 2719870, 2720400, 2720952, 2721526, 2722089, 2722634, 2723176
], [
  2708658, 2709561, 2710515, 2711445, 2712372, 2713306, 2714229, 2715154, 2716114, 2717040, 2717962, 2718887, 2719815, 2720763,
  2721735, 2722697
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check171 : checkRow 44826624 9469 5467 2708355 row171 = true := by
  decide +kernel

private def row172 : Row :=
  ⟨2738200, [
  2723683, 2724217, 2724752, 2725303, 2725854, 2726377, 2726919, 2727430, 2727955, 2728502, 2729042, 2729567, 2730108, 2730657,
  2731215, 2731760, 2732317, 2732857, 2733388, 2733939, 2734493, 2735052, 2735580, 2736144, 2736698, 2737236, 2737771
], [
  2723597, 2724527, 2725460, 2726392, 2727301, 2728230, 2729161, 2730082, 2731044, 2732004, 2732939, 2733880, 2734838, 2735773,
  2736748, 2737660
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check172 : checkRow 45088768 9497 5483 2723262 row172 = true := by
  decide +kernel

private def row173 : Row :=
  ⟨2753124, [
  2738341, 2738881, 2739422, 2739973, 2740487, 2741042, 2741567, 2742093, 2742642, 2743199, 2743757, 2744318, 2744868, 2745424,
  2745948, 2746462, 2747001, 2747547, 2748102, 2748650, 2749213, 2749726, 2750265, 2750793, 2751339, 2751921, 2752448, 2752997
], [
  2738644, 2739571, 2740494, 2741437, 2742349, 2743309, 2744281, 2745240, 2746139, 2747081, 2748030, 2748991, 2749895, 2750830,
  2751796, 2752732
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check173 : checkRow 45350912 9524 5499 2738200 row173 = true := by
  decide +kernel

private def row174 : Row :=
  ⟨2767974, [
  2753553, 2754079, 2754630, 2755161, 2755710, 2756244, 2756796, 2757325, 2757865, 2758398, 2758957, 2759496, 2760011, 2760577,
  2761144, 2761695, 2762245, 2762779, 2763304, 2763800, 2764352, 2764900, 2765417, 2765955, 2766518, 2767060, 2767609
], [
  2753682, 2754625, 2755553, 2756491, 2757441, 2758358, 2759302, 2760230, 2761209, 2762162, 2763080, 2763965, 2764924, 2765834,
  2766793, 2767739
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check174 : checkRow 45613056 9552 5515 2753124 row174 = true := by
  decide +kernel

private def row175 : Row :=
  ⟨2782805, [
  2768163, 2768708, 2769273, 2769823, 2770373, 2770935, 2771461, 2772019, 2772556, 2773092, 2773612, 2774136, 2774690, 2775245,
  2775791, 2776335, 2776875, 2777400, 2777966, 2778503, 2779056, 2779600, 2780142, 2780686, 2781212, 2781744, 2782275
], [
  2768693, 2769667, 2770609, 2771563, 2772505, 2773410, 2774324, 2775298, 2776242, 2777163, 2778124, 2779068, 2780017, 2780938,
  2781870, 2782794
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check175 : checkRow 45875200 9579 5531 2767974 row175 = true := by
  decide +kernel

private def row176 : Row :=
  ⟨2797625, [
  2782814, 2783370, 2783899, 2784435, 2785001, 2785550, 2786072, 2786656, 2787206, 2787736, 2788275, 2788819, 2789358, 2789893,
  2790442, 2790972, 2791488, 2792043, 2792601, 2793131, 2793695, 2794248, 2794782, 2795326, 2795871, 2796426, 2796964, 2797509
], [
  2783731, 2784675, 2785630, 2786583, 2787523, 2788472, 2789398, 2790352, 2791247, 2792192, 2793135, 2794101, 2795058, 2795981,
  2796931
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check176 : checkRow 46137344 9606 5547 2782805 row176 = true := by
  decide +kernel

private def row177 : Row :=
  ⟨2812509, [
  2798058, 2798602, 2799157, 2799698, 2800241, 2800771, 2801312, 2801863, 2802410, 2802973, 2803515, 2804094, 2804641, 2805164,
  2805716, 2806248, 2806777, 2807330, 2807883, 2808430, 2808965, 2809550, 2810101, 2810660, 2811207, 2811754, 2812288
], [
  2797873, 2798834, 2799758, 2800692, 2801634, 2802593, 2803547, 2804530, 2805463, 2806385, 2807327, 2808279, 2809241, 2810201,
  2811151, 2812090
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check177 : checkRow 46399488 9634 5562 2797625 row177 = true := by
  decide +kernel

private def row178 : Row :=
  ⟨2827371, [
  2812858, 2813400, 2813949, 2814496, 2815056, 2815586, 2816120, 2816655, 2817201, 2817754, 2818308, 2818854, 2819417, 2819953,
  2820521, 2821068, 2821612, 2822167, 2822710, 2823243, 2823787, 2824331, 2824904, 2825444, 2826019, 2826577, 2827106
], [
  2813054, 2814007, 2814965, 2815890, 2816819, 2817776, 2818720, 2819687, 2820658, 2821594, 2822548, 2823491, 2824428, 2825379,
  2826370, 2827295
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check178 : checkRow 46661632 9661 5578 2812509 row178 = true := by
  decide +kernel

private def row179 : Row :=
  ⟨2842191, [
  2827639, 2828199, 2828745, 2829290, 2829829, 2830381, 2830932, 2831476, 2832053, 2832580, 2833131, 2833679, 2834225, 2834764,
  2835286, 2835813, 2836361, 2836916, 2837452, 2838028, 2838561, 2839137, 2839692, 2840252, 2840796, 2841349, 2841891
], [
  2828253, 2829199, 2830123, 2831088, 2832064, 2833000, 2833954, 2834864, 2835789, 2836728, 2837700, 2838643, 2839630, 2840588,
  2841527
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check179 : checkRow 46923776 9688 5594 2827371 row179 = true := by
  decide +kernel

private def row180 : Row :=
  ⟨2856983, [
  2842447, 2843016, 2843576, 2844107, 2844639, 2845185, 2845733, 2846273, 2846829, 2847410, 2847957, 2848489, 2849051, 2849620,
  2850174, 2850715, 2851256, 2851790, 2852329, 2852905, 2853457, 2854014, 2854568, 2855117, 2855656, 2856197, 2856744
], [
  2842488, 2843465, 2844402, 2845338, 2846273, 2847263, 2848205, 2849165, 2850135, 2851076, 2851991, 2852969, 2853947, 2854874,
  2855830, 2856778
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check180 : checkRow 47185920 9715 5609 2842191 row180 = true := by
  decide +kernel

private def row181 : Row :=
  ⟨2871770, [
  2857278, 2857826, 2858362, 2858939, 2859503, 2860079, 2860621, 2861165, 2861723, 2862280, 2862823, 2863377, 2863921, 2864471,
  2865015, 2865569, 2866129, 2866671, 2867224, 2867765, 2868306, 2868835, 2869380, 2869924, 2870496, 2871045, 2871608
], [
  2857701, 2858677, 2859649, 2860613, 2861547, 2862525, 2863481, 2864422, 2865378, 2866319, 2867282, 2868213, 2869144, 2870095,
  2871063
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check181 : checkRow 47448064 9742 5625 2856983 row181 = true := by
  decide +kernel

private def row182 : Row :=
  ⟨2886618, [
  2872134, 2872704, 2873248, 2873783, 2874342, 2874890, 2875442, 2876009, 2876555, 2877104, 2877664, 2878226, 2878755, 2879339,
  2879885, 2880455, 2881022, 2881600, 2882141, 2882686, 2883235, 2883786, 2884332, 2884878, 2885423, 2885972, 2886530
], [
  2872003, 2872985, 2873912, 2874869, 2875841, 2876769, 2877745, 2878699, 2879669, 2880646, 2881646, 2882577, 2883538, 2884475,
  2885428, 2886393
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check182 : checkRow 47710208 9769 5640 2871770 row182 = true := by
  decide +kernel

private def row183 : Row :=
  ⟨2901307, [
  2887071, 2887598, 2888167, 2888713, 2889269, 2889838, 2890383, 2890912, 2891456, 2892003, 2892539, 2893103, 2893677, 2894239,
  2894781, 2895348, 2895904, 2896449, 2897000, 2897551, 2898117, 2898655, 2899201, 2899773, 2900328, 2900842
], [
  2887317, 2888275, 2889239, 2890207, 2891142, 2892072, 2893027, 2894018, 2894970, 2895938, 2896893, 2897848, 2898792, 2899771,
  2900700
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check183 : checkRow 47972352 9796 5656 2886618 row183 = true := by
  decide +kernel

private def row184 : Row :=
  ⟨2916148, [
  2901383, 2901941, 2902493, 2903046, 2903616, 2904184, 2904730, 2905293, 2905854, 2906425, 2906981, 2907537, 2908105, 2908644,
  2909176, 2909745, 2910319, 2910888, 2911427, 2911996, 2912516, 2913050, 2913612, 2914164, 2914733, 2915283, 2915856
], [
  2901648, 2902616, 2903577, 2904541, 2905508, 2906491, 2907457, 2908426, 2909368, 2910347, 2911309, 2912252, 2913195, 2914148,
  2915128, 2916109
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check184 : checkRow 48234496 9822 5671 2901307 row184 = true := by
  decide +kernel

private def row185 : Row :=
  ⟨2930883, [
  2916423, 2916987, 2917567, 2918117, 2918665, 2919228, 2919739, 2920289, 2920853, 2921421, 2921973, 2922546, 2923109, 2923671,
  2924199, 2924728, 2925313, 2925876, 2926420, 2926989, 2927547, 2928087, 2928649, 2929188, 2929746, 2930287, 2930832
], [
  2917083, 2918062, 2919018, 2919945, 2920913, 2921886, 2922866, 2923824, 2924746, 2925753, 2926705, 2927670, 2928622, 2929569,
  2930527
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check185 : checkRow 48496640 9849 5687 2916148 row185 = true := by
  decide +kernel

private def row186 : Row :=
  ⟨2945718, [
  2931375, 2931931, 2932490, 2933063, 2933621, 2934214, 2934788, 2935344, 2935884, 2936442, 2937002, 2937555, 2938128, 2938680,
  2939235, 2939796, 2940339, 2940918, 2941484, 2942022, 2942603, 2943148, 2943714, 2944273, 2944809, 2945362
], [
  2931460, 2932425, 2933397, 2934421, 2935391, 2936339, 2937309, 2938299, 2939236, 2940204, 2941184, 2942146, 2943117, 2944084,
  2945041
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check186 : checkRow 48758784 9876 5702 2930883 row186 = true := by
  decide +kernel

private def row187 : Row :=
  ⟨2960538, [
  2945922, 2946469, 2947039, 2947618, 2948177, 2948725, 2949270, 2949848, 2950420, 2950962, 2951526, 2952063, 2952624, 2953192,
  2953755, 2954304, 2954865, 2955444, 2956023, 2956625, 2957170, 2957726, 2958268, 2958831, 2959389, 2959959, 2960512
], [
  2945988, 2946957, 2947951, 2948902, 2949883, 2950854, 2951818, 2952778, 2953753, 2954708, 2955710, 2956712, 2957681, 2958647,
  2959620
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check187 : checkRow 49020928 9902 5717 2945718 row187 = true := by
  decide +kernel

private def row188 : Row :=
  ⟨2975410, [
  2961068, 2961623, 2962164, 2962738, 2963309, 2963862, 2964434, 2965004, 2965571, 2966137, 2966698, 2967285, 2967826, 2968402,
  2968975, 2969523, 2970082, 2970646, 2971179, 2971792, 2972367, 2972933, 2973501, 2974067, 2974622, 2975175
], [
  2960569, 2961540, 2962503, 2963478, 2964467, 2965449, 2966420, 2967396, 2968388, 2969362, 2970314, 2971277, 2972303, 2973290,
  2974275, 2975232
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check188 : checkRow 49283072 9929 5732 2960538 row188 = true := by
  decide +kernel

private def row189 : Row :=
  ⟨2990235, [
  2975744, 2976300, 2976877, 2977455, 2978022, 2978600, 2979156, 2979736, 2980293, 2980842, 2981395, 2981970, 2982519, 2983087,
  2983649, 2984212, 2984754, 2985328, 2985876, 2986433, 2987026, 2987591, 2988155, 2988706, 2989276, 2989840
], [
  2976198, 2977191, 2978196, 2979172, 2980160, 2981118, 2982092, 2983053, 2984036, 2984999, 2985958, 2986954, 2987933, 2988903,
  2989880
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check189 : checkRow 49545216 9955 5748 2975410 row189 = true := by
  decide +kernel

private def row190 : Row :=
  ⟨3005005, [
  2990417, 2990960, 2991502, 2992058, 2992653, 2993231, 2993784, 2994349, 2994939, 2995511, 2996064, 2996632, 2997185, 2997753,
  2998299, 2998854, 2999434, 3000019, 3000581, 3001134, 3001668, 3002231, 3002809, 3003350, 3003927, 3004477
], [
  2990863, 2991812, 2992815, 2993787, 2994765, 2995761, 2996740, 2997724, 2998679, 2999665, 3000650, 3001588, 3002584, 3003529,
  3004509
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check190 : checkRow 49807360 9981 5763 2990235 row190 = true := by
  decide +kernel

private def row191 : Row :=
  ⟨3019815, [
  3005038, 3005608, 3006160, 3006729, 3007314, 3007881, 3008475, 3009034, 3009578, 3010152, 3010695, 3011255, 3011800, 3012377,
  3012951, 3013514, 3014082, 3014652, 3015203, 3015752, 3016310, 3016905, 3017450, 3018041, 3018613, 3019186, 3019756
], [
  3005496, 3006465, 3007452, 3008469, 3009417, 3010397, 3011360, 3012324, 3013309, 3014304, 3015261, 3016227, 3017223, 3018214,
  3019208
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check191 : checkRow 50069504 10007 5778 3005005 row191 = true := by
  decide +kernel

private def row192 : Row :=
  ⟨3034622, [
  3020335, 3020903, 3021451, 3022018, 3022573, 3023129, 3023690, 3024241, 3024801, 3025371, 3025955, 3026523, 3027082, 3027662,
  3028224, 3028794, 3029363, 3029925, 3030504, 3031083, 3031631, 3032204, 3032805, 3033370, 3033928, 3034512
], [
  3020206, 3021170, 3022142, 3023112, 3024073, 3025047, 3026049, 3027026, 3028019, 3028997, 3029980, 3030990, 3031952, 3032964,
  3033942
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check192 : checkRow 50331648 10034 5793 3019815 row192 = true := by
  decide +kernel

private def row193 : Row :=
  ⟨3049425, [
  3035072, 3035632, 3036210, 3036760, 3037333, 3037901, 3038450, 3039017, 3039594, 3040158, 3040733, 3041282, 3041828, 3042421,
  3043003, 3043598, 3044168, 3044738, 3045297, 3045875, 3046408, 3046985, 3047575, 3048158, 3048720, 3049289
], [
  3034921, 3035906, 3036877, 3037865, 3038824, 3039812, 3040816, 3041759, 3042767, 3043786, 3044775, 3045761, 3046720, 3047735,
  3048720
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check193 : checkRow 50593792 10060 5808 3034622 row193 = true := by
  decide +kernel

private def row194 : Row :=
  ⟨3064128, [
  3049862, 3050435, 3050997, 3051547, 3052105, 3052695, 3053244, 3053803, 3054359, 3054920, 3055498, 3056047, 3056613, 3057200,
  3057780, 3058340, 3058876, 3059456, 3060018, 3060572, 3061126, 3061710, 3062272, 3062856, 3063422, 3064014
], [
  3049722, 3050684, 3051657, 3052660, 3053614, 3054583, 3055571, 3056540, 3057538, 3058509, 3059478, 3060457, 3061433, 3062411,
  3063410
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check194 : checkRow 50855936 10086 5823 3049425 row194 = true := by
  decide +kernel

private def row195 : Row :=
  ⟨3078902, [
  3064590, 3065155, 3065700, 3066268, 3066844, 3067395, 3067978, 3068540, 3069112, 3069687, 3070222, 3070821, 3071402, 3071979,
  3072552, 3073118, 3073667, 3074242, 3074793, 3075374, 3075962, 3076520, 3077088, 3077675, 3078263, 3078846
], [
  3064429, 3065391, 3066373, 3067335, 3068332, 3069316, 3070286, 3071313, 3072304, 3073297, 3074257, 3075241, 3076232, 3077233,
  3078235
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check195 : checkRow 51118080 10112 5838 3064128 row195 = true := by
  decide +kernel

private def row196 : Row :=
  ⟨3093673, [
  3079443, 3080026, 3080592, 3081152, 3081746, 3082288, 3082846, 3083390, 3083937, 3084533, 3085095, 3085674, 3086272, 3086841,
  3087430, 3087970, 3088555, 3089131, 3089744, 3090320, 3090870, 3091464, 3092035, 3092604, 3093150
], [
  3079273, 3080261, 3081256, 3082230, 3083209, 3084146, 3085145, 3086162, 3087163, 3088142, 3089138, 3090174, 3091146, 3092160,
  3093118
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check196 : checkRow 51380224 10138 5853 3078902 row196 = true := by
  decide +kernel

private def row197 : Row :=
  ⟨3108470, [
  3093719, 3094296, 3094852, 3095408, 3095976, 3096540, 3097118, 3097697, 3098259, 3098823, 3099420, 3100008, 3100578, 3101156,
  3101725, 3102312, 3102907, 3103478, 3104076, 3104658, 3105252, 3105806, 3106359, 3106944, 3107521, 3108083
], [
  3094103, 3095088, 3096049, 3097036, 3098024, 3099029, 3100047, 3101035, 3102039, 3103057, 3104072, 3105095, 3106067, 3107065,
  3108040
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check197 : checkRow 51642368 10163 5868 3093673 row197 = true := by
  decide +kernel

private def row198 : Row :=
  ⟨3123186, [
  3108648, 3109230, 3109808, 3110384, 3110945, 3111541, 3112101, 3112675, 3113245, 3113824, 3114380, 3114964, 3115528, 3116105,
  3116701, 3117268, 3117869, 3118436, 3119009, 3119602, 3120137, 3120713, 3121286, 3121856, 3122439, 3122980
], [
  3109024, 3110027, 3111017, 3112014, 3113001, 3114007, 3114994, 3115973, 3116981, 3118015, 3118994, 3119969, 3120966, 3121954,
  3122926
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check198 : checkRow 51904512 10189 5883 3108470 row198 = true := by
  decide +kernel

private def row199 : Row :=
  ⟨3137912, [
  3123550, 3124145, 3124734, 3125285, 3125857, 3126443, 3127022, 3127573, 3128148, 3128735, 3129311, 3129854, 3130418, 3130979,
  3131572, 3132154, 3132712, 3133300, 3133881, 3134485, 3135042, 3135645, 3136211, 3136788, 3137376
], [
  3123941, 3124938, 3125914, 3126925, 3127912, 3128906, 3129872, 3130843, 3131854, 3132843, 3133858, 3134878, 3135889, 3136872,
  3137840
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check199 : checkRow 52166656 10215 5898 3123186 row199 = true := by
  decide +kernel

private def row200 : Row :=
  ⟨3152659, [
  3137912, 3138499, 3139078, 3139662, 3140222, 3140786, 3141370, 3141952, 3142525, 3143087, 3143662, 3144240, 3144828, 3145408,
  3145976, 3146525, 3147118, 3147703, 3148293, 3148862, 3149465, 3150069, 3150616, 3151200, 3151756, 3152333
], [
  3138870, 3139855, 3140841, 3141854, 3142834, 3143817, 3144836, 3145815, 3146820, 3147806, 3148830, 3149865, 3150853, 3151834
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check200 : checkRow 52428800 10240 5913 3137912 row200 = true := by
  decide +kernel

private def row201 : Row :=
  ⟨3167411, [
  3152906, 3153482, 3154072, 3154644, 3155220, 3155794, 3156367, 3156956, 3157534, 3158116, 3158701, 3159280, 3159858, 3160444,
  3161011, 3161583, 3162150, 3162762, 3163333, 3163915, 3164478, 3165069, 3165644, 3166223, 3166799, 3167377
], [
  3152819, 3153823, 3154832, 3155825, 3156821, 3157866, 3158846, 3159851, 3160864, 3161842, 3162866, 3163869, 3164858, 3165879,
  3166855
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check201 : checkRow 52690944 10266 5927 3152659 row201 = true := by
  decide +kernel

private def row202 : Row :=
  ⟨3182144, [
  3167942, 3168509, 3169094, 3169714, 3170269, 3170836, 3171406, 3171989, 3172593, 3173166, 3173727, 3174321, 3174900, 3175495,
  3176067, 3176640, 3177199, 3177801, 3178379, 3178984, 3179564, 3180166, 3180723, 3181254, 3181840
], [
  3167857, 3168856, 3169879, 3170863, 3171860, 3172875, 3173866, 3174880, 3175895, 3176877, 3177895, 3178924, 3179940, 3180914,
  3181905
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check202 : checkRow 52953088 10292 5942 3167411 row202 = true := by
  decide +kernel

private def row203 : Row :=
  ⟨3196877, [
  3182438, 3183046, 3183589, 3184182, 3184777, 3185368, 3185932, 3186538, 3187131, 3187719, 3188307, 3188860, 3189459, 3190051,
  3190615, 3191163, 3191719, 3192312, 3192906, 3193470, 3194076, 3194645, 3195215, 3195793, 3196357
], [
  3182949, 3183911, 3184937, 3185942, 3186981, 3188001, 3188992, 3190016, 3190994, 3191975, 3192987, 3193997, 3194982, 3195982
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check203 : checkRow 53215232 10317 5957 3182144 row203 = true := by
  decide +kernel

private def row204 : Row :=
  ⟨3211562, [
  3196934, 3197493, 3198083, 3198670, 3199249, 3199818, 3200385, 3200974, 3201545, 3202116, 3202688, 3203266, 3203850, 3204421,
  3204986, 3205559, 3206156, 3206744, 3207352, 3207963, 3208522, 3209098, 3209675, 3210251, 3210861, 3211429
], [
  3196972, 3197970, 3198975, 3199969, 3200975, 3201968, 3202958, 3203955, 3204947, 3205962, 3206993, 3208039, 3209018, 3210007,
  3211039
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check204 : checkRow 53477376 10342 5971 3196877 row204 = true := by
  decide +kernel

private def row205 : Row :=
  ⟨3226289, [
  3212039, 3212604, 3213178, 3213745, 3214350, 3214919, 3215523, 3216086, 3216642, 3217219, 3217791, 3218383, 3218961, 3219537,
  3220151, 3220761, 3221350, 3221926, 3222499, 3223075, 3223669, 3224272, 3224855, 3225456, 3226023
], [
  3212072, 3213055, 3214064, 3215054, 3216080, 3217057, 3218061, 3219060, 3220101, 3221126, 3222133, 3223129, 3224181, 3225206,
  3226203
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check205 : checkRow 53739520 10368 5986 3211562 row205 = true := by
  decide +kernel

private def row206 : Row :=
  ⟨3240945, [
  3226602, 3227177, 3227757, 3228344, 3228916, 3229512, 3230095, 3230671, 3231280, 3231874, 3232428, 3233029, 3233624, 3234196,
  3234788, 3235372, 3235919, 3236514, 3237092, 3237650, 3238232, 3238804, 3239388, 3239970, 3240543
], [
  3227198, 3228196, 3229227, 3230225, 3231263, 3232261, 3233280, 3234287, 3235311, 3236280, 3237304, 3238270, 3239283, 3240287
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check206 : checkRow 54001664 10393 6001 3226289 row206 = true := by
  decide +kernel

private def row207 : Row :=
  ⟨3255602, [
  3241149, 3241725, 3242323, 3242906, 3243463, 3244080, 3244663, 3245268, 3245839, 3246409, 3247005, 3247557, 3248119, 3248721,
  3249296, 3249866, 3250471, 3251056, 3251623, 3252214, 3252798, 3253370, 3253954, 3254534, 3255139
], [
  3241328, 3242330, 3243322, 3244357, 3245397, 3246381, 3247390, 3248373, 3249366, 3250393, 3251404, 3252409, 3253415, 3254412,
  3255471
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check207 : checkRow 54263808 10418 6015 3240945 row207 = true := by
  decide +kernel

private def row208 : Row :=
  ⟨3270346, [
  3255730, 3256351, 3256920, 3257508, 3258081, 3258660, 3259263, 3259868, 3260438, 3261052, 3261646, 3262243, 3262828, 3263418,
  3264000, 3264603, 3265157, 3265741, 3266329, 3266907, 3267497, 3268071, 3268645, 3269214, 3269852
], [
  3256495, 3257508, 3258498, 3259551, 3260554, 3261608, 3262636, 3263663, 3264668, 3265647, 3266654, 3267686, 3268670, 3269707
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check208 : checkRow 54525952 10443 6030 3255602 row208 = true := by
  decide +kernel

private def row209 : Row :=
  ⟨3285031, [
  3270430, 3271004, 3271601, 3272178, 3272761, 3273351, 3273898, 3274517, 3275076, 3275638, 3276207, 3276798, 3277397, 3277963,
  3278538, 3279163, 3279780, 3280366, 3280940, 3281550, 3282144, 3282729, 3283327, 3283914, 3284512
], [
  3270712, 3271737, 3272746, 3273750, 3274775, 3275737, 3276746, 3277771, 3278764, 3279852, 3280848, 3281882, 3282898, 3283938,
  3284965
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check209 : checkRow 54788096 10468 6044 3270346 row209 = true := by
  decide +kernel

private def row210 : Row :=
  ⟨3299749, [
  3285100, 3285716, 3286312, 3286925, 3287517, 3288112, 3288695, 3289252, 3289856, 3290431, 3291030, 3291604, 3292200, 3292782,
  3293365, 3293966, 3294548, 3295164, 3295742, 3296341, 3296909, 3297494, 3298074, 3298646, 3299227
], [
  3286014, 3287054, 3288091, 3289070, 3290101, 3291124, 3292131, 3293138, 3294165, 3295216, 3296237, 3297225, 3298231, 3299238
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check210 : checkRow 55050240 10493 6059 3285031 row210 = true := by
  decide +kernel

private def row211 : Row :=
  ⟨3314407, [
  3299853, 3300446, 3301024, 3301602, 3302211, 3302781, 3303382, 3303986, 3304577, 3305151, 3305754, 3306337, 3306936, 3307537,
  3308128, 3308704, 3309303, 3309887, 3310469, 3311049, 3311625, 3312204, 3312806, 3313371, 3313967
], [
  3300287, 3301297, 3302326, 3303337, 3304366, 3305394, 3306433, 3307455, 3308462, 3309492, 3310505, 3311509, 3312531, 3313518
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check211 : checkRow 55312384 10518 6073 3299749 row211 = true := by
  decide +kernel

private def row212 : Row :=
  ⟨3329184, [
  3314578, 3315150, 3315739, 3316337, 3316933, 3317537, 3318124, 3318725, 3319316, 3319915, 3320527, 3321109, 3321720, 3322312,
  3322889, 3323503, 3324114, 3324711, 3325316, 3325933, 3326488, 3327070, 3327657, 3328260, 3328861
], [
  3314574, 3315583, 3316624, 3317647, 3318684, 3319695, 3320749, 3321789, 3322807, 3323861, 3324909, 3325951, 3326941, 3327964,
  3328996
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check212 : checkRow 55574528 10543 6087 3314407 row212 = true := by
  decide +kernel

private def row213 : Row :=
  ⟨3343885, [
  3329463, 3330049, 3330639, 3331208, 3331809, 3332395, 3332987, 3333569, 3334163, 3334737, 3335334, 3335915, 3336501, 3337120,
  3337719, 3338325, 3338915, 3339506, 3340094, 3340674, 3341269, 3341866, 3342484, 3343088, 3343678
], [
  3330036, 3331048, 3332061, 3333085, 3334099, 3335109, 3336121, 3337172, 3338231, 3339243, 3340256, 3341286, 3342324, 3343388
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check213 : checkRow 55836672 10568 6102 3329184 row213 = true := by
  decide +kernel

private def row214 : Row :=
  ⟨3358629, [
  3344298, 3344902, 3345492, 3346109, 3346687, 3347297, 3347892, 3348514, 3349122, 3349716, 3350290, 3350886, 3351488, 3352070,
  3352631, 3353244, 3353835, 3354438, 3355029, 3355637, 3356221, 3356789, 3357387, 3357994, 3358589
], [
  3344429, 3345466, 3346512, 3347537, 3348602, 3349659, 3350652, 3351684, 3352686, 3353736, 3354771, 3355794, 3356793, 3357836
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check214 : checkRow 56098816 10593 6116 3343885 row214 = true := by
  decide +kernel

private def row215 : Row :=
  ⟨3373243, [
  3359174, 3359753, 3360335, 3360945, 3361535, 3362103, 3362686, 3363272, 3363853, 3364442, 3365039, 3365652, 3366245, 3366834,
  3367409, 3368029, 3368622, 3369217, 3369825, 3370420, 3371018, 3371594, 3372235, 3372845
], [
  3358863, 3359885, 3360900, 3361910, 3362918, 3363935, 3364959, 3366011, 3367019, 3368053, 3369093, 3370143, 3371155, 3372226
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check215 : checkRow 56360960 10618 6130 3358629 row215 = true := by
  decide +kernel

private def row216 : Row :=
  ⟨3387982, [
  3373406, 3373992, 3374600, 3375210, 3375813, 3376420, 3377036, 3377663, 3378270, 3378881, 3379466, 3380082, 3380654, 3381263,
  3381873, 3382469, 3383079, 3383693, 3384289, 3384881, 3385476, 3386052, 3386629, 3387209, 3387801
], [
  3373243, 3374270, 3375327, 3376369, 3377449, 3378506, 3379536, 3380559, 3381626, 3382668, 3383713, 3384743, 3385776, 3386787,
  3387781
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check216 : checkRow 56623104 10642 6144 3373243 row216 = true := by
  decide +kernel

private def row217 : Row :=
  ⟨3402704, [
  3388410, 3389035, 3389625, 3390221, 3390813, 3391451, 3392020, 3392615, 3393181, 3393770, 3394384, 3394999, 3395583, 3396180,
  3396771, 3397359, 3397956, 3398569, 3399197, 3399781, 3400347, 3400993, 3401589, 3402188
], [
  3388847, 3389880, 3390926, 3391972, 3392970, 3394004, 3395053, 3396078, 3397095, 3398126, 3399209, 3400215, 3401278, 3402307
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check217 : checkRow 56885248 10667 6159 3387982 row217 = true := by
  decide +kernel

private def row218 : Row :=
  ⟨3417453, [
  3402787, 3403375, 3403979, 3404576, 3405169, 3405759, 3406350, 3406941, 3407558, 3408148, 3408785, 3409371, 3409959, 3410575,
  3411213, 3411806, 3412420, 3413017, 3413630, 3414254, 3414828, 3415446, 3416015, 3416653, 3417237
], [
  3403343, 3404389, 3405415, 3406437, 3407484, 3408542, 3409575, 3410628, 3411690, 3412742, 3413791, 3414830, 3415873, 3416912
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check218 : checkRow 57147392 10691 6173 3402704 row218 = true := by
  decide +kernel

private def row219 : Row :=
  ⟨3432079, [
  3417822, 3418407, 3419024, 3419598, 3420200, 3420779, 3421373, 3421979, 3422584, 3423194, 3423780, 3424403, 3425002, 3425603,
  3426206, 3426817, 3427403, 3428007, 3428588, 3429179, 3429788, 3430372, 3430981, 3431601
], [
  3417937, 3418978, 3420002, 3421009, 3422053, 3423112, 3424148, 3425196, 3426242, 3427296, 3428303, 3429321, 3430364, 3431413
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check219 : checkRow 57409536 10716 6187 3417453 row219 = true := by
  decide +kernel

private def row220 : Row :=
  ⟨3446670, [
  3432205, 3432779, 3433364, 3433961, 3434573, 3435157, 3435766, 3436358, 3436950, 3437547, 3438146, 3438761, 3439367, 3439953,
  3440553, 3441150, 3441744, 3442329, 3442952, 3443546, 3444173, 3444772, 3445355, 3445959, 3446567
], [
  3432453, 3433473, 3434510, 3435551, 3436584, 3437610, 3438665, 3439693, 3440750, 3441758, 3442804, 3443868, 3444906, 3445937
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check220 : checkRow 57671680 10740 6201 3432079 row220 = true := by
  decide +kernel

private def row221 : Row :=
  ⟨3461303, [
  3447173, 3447757, 3448388, 3448976, 3449558, 3450143, 3450742, 3451331, 3451941, 3452551, 3453168, 3453774, 3454400, 3455000,
  3455592, 3456219, 3456792, 3457388, 3458000, 3458604, 3459237, 3459806, 3460409, 3461005
], [
  3446976, 3448027, 3449068, 3450081, 3451120, 3452175, 3453223, 3454285, 3455334, 3456370, 3457401, 3458448, 3459511, 3460519
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check221 : checkRow 57933824 10765 6215 3446670 row221 = true := by
  decide +kernel

private def row222 : Row :=
  ⟨3475972, [
  3461615, 3462221, 3462819, 3463420, 3464020, 3464639, 3465260, 3465864, 3466460, 3467058, 3467628, 3468230, 3468846, 3469448,
  3470057, 3470697, 3471290, 3471895, 3472516, 3473097, 3473707, 3474298, 3474902, 3475491
], [
  3461584, 3462622, 3463652, 3464725, 3465783, 3466821, 3467831, 3468879, 3469936, 3471019, 3472047, 3473095, 3474135, 3475169
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check222 : checkRow 58195968 10789 6229 3461303 row222 = true := by
  decide +kernel

private def row223 : Row :=
  ⟨3490654, [
  3476102, 3476705, 3477292, 3477898, 3478518, 3479143, 3479757, 3480341, 3480946, 3481567, 3482193, 3482789, 3483389, 3484006,
  3484606, 3485227, 3485839, 3486473, 3487057, 3487634, 3488219, 3488856, 3489444, 3490034
], [
  3476215, 3477238, 3478307, 3479403, 3480419, 3481477, 3482536, 3483598, 3484640, 3485704, 3486758, 3487790, 3488840, 3489858
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check223 : checkRow 58458112 10813 6243 3475972 row223 = true := by
  decide +kernel

private def row224 : Row :=
  ⟨3505349, [
  3490656, 3491277, 3491881, 3492504, 3493098, 3493697, 3494331, 3494940, 3495560, 3496191, 3496819, 3497414, 3498001, 3498607,
  3499236, 3499832, 3500445, 3501047, 3501636, 3502268, 3502879, 3503468, 3504043, 3504631, 3505252
], [
  3490929, 3491988, 3493054, 3494114, 3495169, 3496262, 3497319, 3498356, 3499413, 3500466, 3501503, 3502570, 3503594, 3504607
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check224 : checkRow 58720256 10837 6257 3490654 row224 = true := by
  decide +kernel

private def row225 : Row :=
  ⟨3519916, [
  3505850, 3506448, 3507049, 3507659, 3508283, 3508927, 3509513, 3510083, 3510701, 3511311, 3511932, 3512518, 3513127, 3513727,
  3514314, 3514923, 3515533, 3516162, 3516767, 3517359, 3517955, 3518574, 3519155, 3519762
], [
  3505655, 3506701, 3507758, 3508856, 3509867, 3510907, 3511977, 3513001, 3514041, 3515095, 3516166, 3517213, 3518251, 3519283
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check225 : checkRow 58982400 10862 6271 3505349 row225 = true := by
  decide +kernel

private def row226 : Row :=
  ⟨3534536, [
  3520360, 3520946, 3521568, 3522192, 3522808, 3523409, 3524017, 3524614, 3525255, 3525850, 3526452, 3527049, 3527649, 3528245,
  3528822, 3529452, 3530082, 3530694, 3531298, 3531913, 3532507, 3533115, 3533725, 3534342
], [
  3520326, 3521358, 3522451, 3523485, 3524533, 3525617, 3526645, 3527687, 3528700, 3529806, 3530842, 3531909, 3532934, 3534011
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check226 : checkRow 59244544 10886 6285 3519916 row226 = true := by
  decide +kernel

private def row227 : Row :=
  ⟨3549187, [
  3534966, 3535570, 3536202, 3536803, 3537408, 3538010, 3538607, 3539223, 3539840, 3540468, 3541092, 3541706, 3542290, 3542887,
  3543495, 3544113, 3544732, 3545315, 3545937, 3546550, 3547150, 3547741, 3548370, 3548982
], [
  3535073, 3536151, 3537208, 3538231, 3539296, 3540364, 3541453, 3542488, 3543525, 3544593, 3545643, 3546707, 3547721, 3548785
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check227 : checkRow 59506688 10910 6299 3534536 row227 = true := by
  decide +kernel

private def row228 : Row :=
  ⟨3563837, [
  3549598, 3550229, 3550836, 3551449, 3552064, 3552684, 3553305, 3553931, 3554542, 3555132, 3555746, 3556361, 3556955, 3557578,
  3558181, 3558782, 3559377, 3560000, 3560584, 3561197, 3561810, 3562446, 3563055, 3563674
], [
  3549880, 3550952, 3551999, 3553070, 3554167, 3555187, 3556251, 3557312, 3558348, 3559397, 3560452, 3561494, 3562587, 3563645
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check228 : checkRow 59768832 10934 6313 3549187 row228 = true := by
  decide +kernel

private def row229 : Row :=
  ⟨3578436, [
  3564266, 3564887, 3565490, 3566113, 3566720, 3567325, 3567935, 3568523, 3569138, 3569754, 3570363, 3570985, 3571612, 3572220,
  3572812, 3573414, 3574042, 3574678, 3575300, 3575926, 3576535, 3577130, 3577727, 3578327
], [
  3564692, 3565750, 3566804, 3567865, 3568895, 3569960, 3571026, 3572105, 3573148, 3574211, 3575302, 3576374, 3577410
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check229 : checkRow 60030976 10958 6327 3563837 row229 = true := by
  decide +kernel

private def row230 : Row :=
  ⟨3593095, [
  3578954, 3579578, 3580208, 3580836, 3581442, 3582033, 3582677, 3583284, 3583899, 3584521, 3585150, 3585761, 3586392, 3586975,
  3587565, 3588198, 3588804, 3589432, 3590054, 3590646, 3591242, 3591863, 3592479, 3593088
], [
  3578455, 3579536, 3580626, 3581673, 3582763, 3583806, 3584914, 3585980, 3587011, 3588062, 3589140, 3590208, 3591237, 3592298
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check230 : checkRow 60293120 10982 6340 3578436 row230 = true := by
  decide +kernel

private def row231 : Row :=
  ⟨3607791, [
  3593694, 3594309, 3594922, 3595521, 3596150, 3596785, 3597430, 3598057, 3598672, 3599265, 3599893, 3600513, 3601106, 3601693,
  3602327, 3602942, 3603560, 3604202, 3604829, 3605447, 3606061, 3606666, 3607297
], [
  3593358, 3594419, 3595484, 3596551, 3597662, 3598726, 3599792, 3600863, 3601916, 3602974, 3604064, 3605146, 3606204, 3607274
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check231 : checkRow 60555264 11006 6354 3593095 row231 = true := by
  decide +kernel

private def row232 : Row :=
  ⟨3622464, [
  3607913, 3608544, 3609179, 3609805, 3610438, 3611019, 3611632, 3612235, 3612872, 3613481, 3614103, 3614709, 3615319, 3615949,
  3616564, 3617179, 3617800, 3618430, 3619041, 3619682, 3620282, 3620895, 3621502, 3622113
], [
  3608364, 3609457, 3610532, 3611579, 3612643, 3613712, 3614772, 3615841, 3616904, 3618006, 3619056, 3620135, 3621194, 3622260
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check232 : checkRow 60817408 11029 6368 3607791 row232 = true := by
  decide +kernel

private def row233 : Row :=
  ⟨3636940, [
  3622730, 3623345, 3623921, 3624562, 3625180, 3625780, 3626405, 3626993, 3627595, 3628190, 3628815, 3629440, 3630056, 3630674,
  3631300, 3631902, 3632533, 3633152, 3633753, 3634366, 3634952, 3635582, 3636183, 3636781
], [
  3623313, 3624358, 3625411, 3626488, 3627507, 3628584, 3629639, 3630720, 3631779, 3632856, 3633925, 3634952, 3636011
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check233 : checkRow 61079552 11053 6382 3622464 row233 = true := by
  decide +kernel

private def row234 : Row :=
  ⟨3651509, [
  3637388, 3638004, 3638631, 3639267, 3639869, 3640482, 3641088, 3641717, 3642312, 3642968, 3643595, 3644215, 3644841, 3645456,
  3646072, 3646658, 3647308, 3647904, 3648526, 3649136, 3649753, 3650357, 3650986
], [
  3637066, 3638138, 3639224, 3640287, 3641331, 3642407, 3643503, 3644572, 3645664, 3646693, 3647776, 3648841, 3649909, 3650975
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check234 : checkRow 61341696 11077 6395 3636940 row234 = true := by
  decide +kernel

private def row235 : Row :=
  ⟨3666133, [
  3651581, 3652216, 3652836, 3653436, 3654047, 3654672, 3655311, 3655922, 3656529, 3657146, 3657754, 3658373, 3659011, 3659629,
  3660261, 3660862, 3661477, 3662079, 3662697, 3663326, 3663962, 3664587, 3665204, 3665836
], [
  3652036, 3653100, 3654154, 3655248, 3656314, 3657382, 3658445, 3659534, 3660605, 3661665, 3662725, 3663814, 3664881, 3665980
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check235 : checkRow 61603840 11100 6409 3651509 row235 = true := by
  decide +kernel

private def row236 : Row :=
  ⟨3680788, [
  3666455, 3667077, 3667694, 3668294, 3668895, 3669545, 3670172, 3670800, 3671414, 3672049, 3672643, 3673284, 3673906, 3674511,
  3675150, 3675764, 3676357, 3676985, 3677629, 3678255, 3678886, 3679513, 3680155, 3680769
], [
  3667064, 3668104, 3669178, 3670278, 3671347, 3672411, 3673495, 3674571, 3675659, 3676710, 3677809, 3678894, 3679989
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check236 : checkRow 61865984 11124 6423 3666133 row236 = true := by
  decide +kernel

private def row237 : Row :=
  ⟨3695396, [
  3681425, 3682038, 3682639, 3683257, 3683869, 3684502, 3685104, 3685709, 3686336, 3686961, 3687578, 3688184, 3688804, 3689432,
  3690052, 3690690, 3691327, 3691953, 3692600, 3693225, 3693861, 3694456, 3695077
], [
  3681091, 3682165, 3683223, 3684275, 3685353, 3686425, 3687491, 3688557, 3689633, 3690733, 3691828, 3692949, 3694029, 3695075
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check237 : checkRow 62128128 11148 6436 3680788 row237 = true := by
  decide +kernel

private def row238 : Row :=
  ⟨3709902, [
  3695669, 3696312, 3696948, 3697562, 3698189, 3698804, 3699428, 3700045, 3700652, 3701276, 3701907, 3702533, 3703177, 3703779,
  3704385, 3704983, 3705582, 3706203, 3706826, 3707458, 3708088, 3708689, 3709312
], [
  3696142, 3697225, 3698306, 3699385, 3700462, 3701513, 3702608, 3703692, 3704749, 3705771, 3706860, 3707949, 3709009
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check238 : checkRow 62390272 11171 6450 3695396 row238 = true := by
  decide +kernel

private def row239 : Row :=
  ⟨3724578, [
  3709926, 3710548, 3711177, 3711803, 3712433, 3713062, 3713695, 3714335, 3714940, 3715565, 3716193, 3716838, 3717477, 3718117,
  3718707, 3719364, 3719966, 3720578, 3721207, 3721842, 3722447, 3723072, 3723702, 3724347
], [
  3710074, 3711168, 3712243, 3713346, 3714425, 3715511, 3716619, 3717711, 3718775, 3719868, 3720934, 3722023, 3723089, 3724210
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check239 : checkRow 62652416 11194 6463 3709902 row239 = true := by
  decide +kernel

private def row240 : Row :=
  ⟨3739129, [
  3724984, 3725606, 3726216, 3726849, 3727468, 3728089, 3728719, 3729324, 3729957, 3730581, 3731203, 3731810, 3732405, 3733062,
  3733716, 3734339, 3734949, 3735566, 3736192, 3736815, 3737424, 3738037, 3738677
], [
  3725281, 3726368, 3727437, 3728532, 3729588, 3730677, 3731744, 3732807, 3733924, 3734997, 3736076, 3737155, 3738224
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check240 : checkRow 62914560 11218 6477 3724578 row240 = true := by
  decide +kernel

private def row241 : Row :=
  ⟨3753756, [
  3739310, 3739936, 3740577, 3741202, 3741834, 3742463, 3743090, 3743728, 3744365, 3744969, 3745613, 3746226, 3746853, 3747446,
  3748070, 3748688, 3749328, 3749953, 3750600, 3751246, 3751859, 3752488, 3753110
], [
  3739315, 3740418, 3741518, 3742587, 3743688, 3744759, 3745855, 3746937, 3747989, 3749066, 3750169, 3751277, 3752371, 3753455
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check241 : checkRow 63176704 11241 6490 3739129 row241 = true := by
  decide +kernel

private def row242 : Row :=
  ⟨3768344, [
  3753756, 3754399, 3755031, 3755665, 3756291, 3756909, 3757531, 3758126, 3758766, 3759413, 3760054, 3760676, 3761316, 3761944,
  3762559, 3763198, 3763806, 3764422, 3765052, 3765681, 3766311, 3766934, 3767584, 3768193
], [
  3754563, 3755656, 3756740, 3757800, 3758888, 3759999, 3761088, 3762174, 3763266, 3764333, 3765424, 3766504, 3767618
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check242 : checkRow 63438848 11264 6504 3753756 row242 = true := by
  decide +kernel

private def row243 : Row :=
  ⟨3783040, [
  3768811, 3769432, 3770071, 3770700, 3771328, 3771977, 3772611, 3773246, 3773897, 3774546, 3775160, 3775795, 3776437, 3777047,
  3777675, 3778335, 3778983, 3779593, 3780233, 3780881, 3781506, 3782126, 3782754
], [
  3768671, 3769750, 3770857, 3771959, 3773049, 3774191, 3775268, 3776366, 3777447, 3778571, 3779647, 3780764, 3781852, 3782941
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check243 : checkRow 63700992 11288 6517 3768344 row243 = true := by
  decide +kernel

private def row244 : Row :=
  ⟨3797618, [
  3783398, 3784003, 3784619, 3785259, 3785873, 3786498, 3787132, 3787768, 3788392, 3789004, 3789663, 3790297, 3790942, 3791568,
  3792191, 3792831, 3793472, 3794094, 3794691, 3795329, 3795967, 3796609, 3797244
], [
  3784020, 3785118, 3786179, 3787272, 3788359, 3789465, 3790571, 3791661, 3792755, 3793859, 3794895, 3796015, 3797121
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check244 : checkRow 63963136 11311 6531 3783040 row244 = true := by
  decide +kernel

private def row245 : Row :=
  ⟨3812178, [
  3797861, 3798465, 3799088, 3799744, 3800368, 3801026, 3801675, 3802302, 3802913, 3803549, 3804186, 3804818, 3805431, 3806079,
  3806715, 3807337, 3807990, 3808622, 3809255, 3809873, 3810503, 3811131, 3811746
], [
  3798186, 3799258, 3800373, 3801504, 3802582, 3803672, 3804772, 3805860, 3806959, 3808067, 3809152, 3810242, 3811334
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check245 : checkRow 64225280 11334 6544 3797618 row245 = true := by
  decide +kernel

private def row246 : Row :=
  ⟨3826648, [
  3812368, 3813003, 3813647, 3814280, 3814913, 3815528, 3816167, 3816781, 3817380, 3818015, 3818626, 3819258, 3819869, 3820494,
  3821137, 3821772, 3822413, 3823037, 3823670, 3824307, 3824928, 3825578, 3826159
], [
  3812407, 3813514, 3814618, 3815695, 3816776, 3817835, 3818918, 3819985, 3821086, 3822175, 3823288, 3824375, 3825477, 3826532
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check246 : checkRow 64487424 11357 6557 3812178 row246 = true := by
  decide +kernel

private def row247 : Row :=
  ⟨3841195, [
  3826807, 3827431, 3828042, 3828666, 3829319, 3829933, 3830571, 3831204, 3831856, 3832447, 3833078, 3833712, 3834360, 3835015,
  3835650, 3836266, 3836907, 3837538, 3838158, 3838785, 3839446, 3840072, 3840706
], [
  3827606, 3828689, 3829788, 3830888, 3832008, 3833056, 3834163, 3835281, 3836367, 3837472, 3838551, 3839665, 3840765
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check247 : checkRow 64749568 11380 6571 3826648 row247 = true := by
  decide +kernel

private def row248 : Row :=
  ⟨3855730, [
  3841342, 3841990, 3842664, 3843289, 3843906, 3844544, 3845170, 3845816, 3846425, 3847049, 3847681, 3848292, 3848924, 3849575,
  3850201, 3850818, 3851451, 3852085, 3852695, 3853355, 3854004, 3854598, 3855222
], [
  3841877, 3843014, 3844088, 3845176, 3846277, 3847349, 3848435, 3849546, 3850612, 3851717, 3852784, 3853920, 3854980
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check248 : checkRow 65011712 11403 6584 3841195 row248 = true := by
  decide +kernel

private def row249 : Row :=
  ⟨3870366, [
  3855877, 3856540, 3857178, 3857806, 3858446, 3859082, 3859724, 3860373, 3860970, 3861595, 3862213, 3862824, 3863511, 3864159,
  3864809, 3865451, 3866087, 3866777, 3867421, 3868055, 3868699, 3869318, 3869957
], [
  3856103, 3857223, 3858323, 3859427, 3860527, 3861594, 3862662, 3863814, 3864935, 3866038, 3867200, 3868313, 3869390
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check249 : checkRow 65273856 11426 6597 3855730 row249 = true := by
  decide +kernel

private def row250 : Row :=
  ⟨3884835, [
  3870571, 3871200, 3871842, 3872472, 3873112, 3873723, 3874355, 3874991, 3875615, 3876261, 3876892, 3877497, 3878146, 3878783,
  3879441, 3880084, 3880693, 3881333, 3881976, 3882604, 3883235, 3883847, 3884495
], [
  3870481, 3871572, 3872680, 3873755, 3874853, 3875964, 3877041, 3878129, 3879230, 3880338, 3881440, 3882545, 3883634, 3884724
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check250 : checkRow 65536000 11449 6610 3870366 row250 = true := by
  decide +kernel

private def row251 : Row :=
  ⟨3899509, [
  3885133, 3885779, 3886422, 3887063, 3887711, 3888359, 3889001, 3889603, 3890240, 3890886, 3891551, 3892195, 3892810, 3893450,
  3894091, 3894741, 3895400, 3896042, 3896703, 3897325, 3897968, 3898610, 3899276
], [
  3885859, 3886953, 3888083, 3889202, 3890256, 3891383, 3892499, 3893602, 3894712, 3895851, 3896958, 3898074, 3899203
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check251 : checkRow 65798144 11472 6624 3884835 row251 = true := by
  decide +kernel

private def row252 : Row :=
  ⟨3914148, [
  3899927, 3900552, 3901194, 3901818, 3902457, 3903108, 3903727, 3904351, 3904983, 3905650, 3906305, 3906964, 3907599, 3908243,
  3908877, 3909535, 3910182, 3910800, 3911422, 3912068, 3912707, 3913395, 3914044
], [
  3900305, 3901432, 3902512, 3903617, 3904687, 3905847, 3906970, 3908074, 3909188, 3910317, 3911392, 3912499, 3913667
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check252 : checkRow 66060288 11495 6637 3899509 row252 = true := by
  decide +kernel

private def row253 : Row :=
  ⟨3928698, [
  3914687, 3915336, 3915965, 3916605, 3917261, 3917926, 3918571, 3919211, 3919824, 3920463, 3921105, 3921740, 3922376, 3923013,
  3923642, 3924311, 3924955, 3925592, 3926227, 3926853, 3927499, 3928135
], [
  3914784, 3915874, 3916993, 3918145, 3919246, 3920342, 3921435, 3922547, 3923635, 3924783, 3925887, 3926983, 3928086
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check253 : checkRow 66322432 11518 6650 3914148 row253 = true := by
  decide +kernel

private def row254 : Row :=
  ⟨3943236, [
  3928764, 3929419, 3930084, 3930731, 3931360, 3932004, 3932643, 3933309, 3933931, 3934611, 3935237, 3935884, 3936500, 3937138,
  3937782, 3938421, 3939064, 3939707, 3940338, 3940972, 3941614, 3942236, 3942870
], [
  3929177, 3930341, 3931440, 3932537, 3933667, 3934808, 3935912, 3937001, 3938102, 3939211, 3940323, 3941415, 3942510
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check254 : checkRow 66584576 11540 6663 3928698 row254 = true := by
  decide +kernel

private def row255 : Row :=
  ⟨3957809, [
  3943506, 3944173, 3944836, 3945469, 3946128, 3946727, 3947373, 3948019, 3948665, 3949290, 3949935, 3950565, 3951208, 3951862,
  3952507, 3953154, 3953772, 3954430, 3955059, 3955707, 3956348, 3956989, 3957652
], [
  3943641, 3944769, 3945898, 3946963, 3948091, 3949187, 3950288, 3951411, 3952531, 3953618, 3954765, 3955856, 3956956
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check255 : checkRow 66846720 11563 6676 3943236 row255 = true := by
  decide +kernel

private def row256 : Row :=
  ⟨3972379, [
  3958299, 3958911, 3959551, 3960164, 3960815, 3961471, 3962128, 3962762, 3963444, 3964067, 3964705, 3965343, 3966016, 3966644,
  3967291, 3967965, 3968603, 3969285, 3969921, 3970570, 3971177, 3971842
], [
  3958104, 3959185, 3960270, 3961394, 3962521, 3963672, 3964758, 3965898, 3966990, 3968141, 3969291, 3970418, 3971494
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check256 : checkRow 67108864 11586 6689 3957809 row256 = true := by
  decide +kernel

private def row257 : Row :=
  ⟨3986942, [
  3972476, 3973122, 3973776, 3974434, 3975070, 3975726, 3976368, 3977025, 3977689, 3978325, 3978974, 3979621, 3980269, 3980902,
  3981541, 3982199, 3982835, 3983481, 3984147, 3984810, 3985432, 3986080, 3986683
], [
  3972603, 3973738, 3974879, 3975974, 3977120, 3978235, 3979353, 3980472, 3981584, 3982707, 3983841, 3984989, 3986075
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check257 : checkRow 67371008 11608 6702 3972379 row257 = true := by
  decide +kernel

private def row258 : Row :=
  ⟨4001502, [
  3987346, 3987993, 3988636, 3989300, 3989931, 3990576, 3991220, 3991890, 3992538, 3993207, 3993835, 3994490, 3995083, 3995744,
  3996378, 3997039, 3997675, 3998320, 3998964, 3999634, 4000263, 4000907
], [
  3987160, 3988280, 3989422, 3990524, 3991650, 3992782, 3993907, 3994993, 3996116, 3997230, 3998343, 3999481, 4000586
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check258 : checkRow 67633152 11631 6715 3986942 row258 = true := by
  decide +kernel

private def row259 : Row :=
  ⟨4016043, [
  4001552, 4002220, 4002880, 4003526, 4004174, 4004835, 4005488, 4006105, 4006765, 4007408, 4008053, 4008686, 4009334, 4009984,
  4010636, 4011272, 4011925, 4012584, 4013196, 4013851, 4014510, 4015145, 4015790
], [
  4001709, 4002863, 4003983, 4005117, 4006217, 4007340, 4008447, 4009563, 4010696, 4011811, 4012910, 4014032, 4015160
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check259 : checkRow 67895296 11653 6728 4001502 row259 = true := by
  decide +kernel

private def row260 : Row :=
  ⟨4030567, [
  4016432, 4017079, 4017699, 4018368, 4019022, 4019682, 4020340, 4020984, 4021625, 4022293, 4022915, 4023561, 4024221, 4024861,
  4025502, 4026144, 4026793, 4027434, 4028061, 4028695, 4029361, 4030009
], [
  4016271, 4017381, 4018514, 4019648, 4020772, 4021902, 4023019, 4024142, 4025240, 4026357, 4027487, 4028581, 4029716
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check260 : checkRow 68157440 11676 6741 4016043 row260 = true := by
  decide +kernel

private def row261 : Row :=
  ⟨4045061, [
  4030667, 4031311, 4031945, 4032591, 4033267, 4033918, 4034568, 4035230, 4035865, 4036518, 4037128, 4037788, 4038426, 4039084,
  4039747, 4040404, 4041033, 4041682, 4042317, 4042969, 4043613, 4044293, 4044917
], [
  4030843, 4031947, 4033084, 4034223, 4035359, 4036474, 4037560, 4038683, 4039839, 4040953, 4042052, 4043174, 4044330
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check261 : checkRow 68419584 11698 6754 4030567 row261 = true := by
  decide +kernel

private def row262 : Row :=
  ⟨4059529, [
  4045546, 4046213, 4046888, 4047526, 4048176, 4048805, 4049448, 4050119, 4050750, 4051420, 4052040, 4052669, 4053309, 4053979,
  4054620, 4055284, 4055939, 4056610, 4057257, 4057892, 4058532, 4059164
], [
  4045422, 4046548, 4047693, 4048793, 4049925, 4051041, 4052153, 4053247, 4054389, 4055537, 4056668, 4057779, 4058908
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check262 : checkRow 68681728 11721 6767 4045061 row262 = true := by
  decide +kernel

private def row263 : Row :=
  ⟨4074043, [
  4059817, 4060467, 4061117, 4061794, 4062455, 4063118, 4063780, 4064396, 4065035, 4065699, 4066344, 4067007, 4067652, 4068307,
  4068934, 4069595, 4070272, 4070895, 4071526, 4072186, 4072840, 4073475
], [
  4060011, 4061134, 4062287, 4063458, 4064537, 4065671, 4066800, 4067916, 4069047, 4070204, 4071293, 4072427, 4073542
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check263 : checkRow 68943872 11743 6780 4059529 row263 = true := by
  decide +kernel

private def row264 : Row :=
  ⟨4088625, [
  4074141, 4074784, 4075426, 4076063, 4076697, 4077320, 4077974, 4078649, 4079299, 4079950, 4080604, 4081275, 4081924, 4082604,
  4083255, 4083907, 4084592, 4085265, 4085916, 4086536, 4087223, 4087883, 4088542
], [
  4074663, 4075775, 4076884, 4077987, 4079133, 4080270, 4081421, 4082567, 4083695, 4084863, 4086008, 4087129, 4088275
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check264 : checkRow 69206016 11765 6793 4074043 row264 = true := by
  decide +kernel

private def row265 : Row :=
  ⟨4103202, [
  4089201, 4089847, 4090501, 4091147, 4091798, 4092459, 4093121, 4093786, 4094467, 4095136, 4095750, 4096400, 4097055, 4097698,
  4098356, 4099025, 4099691, 4100342, 4101000, 4101673, 4102317, 4102970
], [
  4089414, 4090542, 4091676, 4092813, 4093968, 4095135, 4096214, 4097358, 4098490, 4099637, 4100783, 4101935, 4103052
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check265 : checkRow 69468160 11788 6806 4088625 row265 = true := by
  decide +kernel

private def row266 : Row :=
  ⟨4117621, [
  4103610, 4104263, 4104956, 4105609, 4106265, 4106917, 4107560, 4108188, 4108880, 4109532, 4110180, 4110818, 4111473, 4112124,
  4112752, 4113424, 4114065, 4114714, 4115388, 4116017, 4116658, 4117300
], [
  4104170, 4105340, 4106464, 4107593, 4108729, 4109873, 4110969, 4112115, 4113235, 4114356, 4115502, 4116603
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check266 : checkRow 69730304 11810 6819 4103202 row266 = true := by
  decide +kernel

private def row267 : Row :=
  ⟨4132158, [
  4117957, 4118594, 4119267, 4119917, 4120577, 4121233, 4121895, 4122512, 4123177, 4123843, 4124492, 4125139, 4125793, 4126457,
  4127098, 4127788, 4128449, 4129108, 4129723, 4130389, 4131057, 4131721
], [
  4117704, 4118847, 4119978, 4121121, 4122237, 4123382, 4124512, 4125635, 4126766, 4127938, 4129085, 4130170, 4131324
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check267 : checkRow 69992448 11832 6831 4117621 row267 = true := by
  decide +kernel

private def row268 : Row :=
  ⟨4146727, [
  4132381, 4133040, 4133687, 4134360, 4135026, 4135682, 4136334, 4136983, 4137645, 4138307, 4138957, 4139605, 4140270, 4140944,
  4141616, 4142286, 4142948, 4143581, 4144257, 4144917, 4145605, 4146258
], [
  4132497, 4133608, 4134787, 4135913, 4137037, 4138182, 4139304, 4140462, 4141626, 4142783, 4143877, 4145054, 4146219
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check268 : checkRow 70254592 11854 6844 4132158 row268 = true := by
  decide +kernel

private def row269 : Row :=
  ⟨4161148, [
  4146891, 4147557, 4148202, 4148890, 4149517, 4150207, 4150848, 4151529, 4152186, 4152826, 4153447, 4154070, 4154746, 4155391,
  4156061, 4156699, 4157353, 4158015, 4158709, 4159347, 4160036, 4160646
], [
  4147332, 4148488, 4149609, 4150772, 4151937, 4153029, 4154115, 4155257, 4156403, 4157529, 4158707, 4159850, 4160944
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check269 : checkRow 70516736 11876 6857 4146727 row269 = true := by
  decide +kernel

private def row270 : Row :=
  ⟨4175642, [
  4161287, 4161934, 4162590, 4163244, 4163902, 4164558, 4165210, 4165894, 4166543, 4167185, 4167861, 4168502, 4169156, 4169833,
  4170496, 4171150, 4171817, 4172474, 4173136, 4173777, 4174468, 4175117
], [
  4162062, 4163194, 4164339, 4165465, 4166622, 4167759, 4168895, 4170041, 4171185, 4172332, 4173466, 4174628
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check270 : checkRow 70778880 11898 6870 4161148 row270 = true := by
  decide +kernel

private def row271 : Row :=
  ⟨4190151, [
  4175744, 4176395, 4177063, 4177722, 4178406, 4179067, 4179710, 4180383, 4181066, 4181737, 4182369, 4183025, 4183656, 4184337,
  4184981, 4185650, 4186325, 4187000, 4187636, 4188301, 4188982, 4189627
], [
  4175729, 4176876, 4178023, 4179178, 4180318, 4181498, 4182596, 4183722, 4184878, 4186037, 4187176, 4188321, 4189463
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check271 : checkRow 71041024 11920 6882 4175642 row271 = true := by
  decide +kernel

private def row272 : Row :=
  ⟨4204720, [
  4190282, 4190949, 4191598, 4192238, 4192919, 4193565, 4194238, 4194900, 4195545, 4196229, 4196909, 4197601, 4198265, 4198950,
  4199608, 4200281, 4200912, 4201577, 4202245, 4202921, 4203565, 4204238
], [
  4190606, 4191746, 4192886, 4194036, 4195165, 4196330, 4197522, 4198696, 4199837, 4200963, 4202138, 4203266, 4204428
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check272 : checkRow 71303168 11942 6895 4190151 row272 = true := by
  decide +kernel

private def row273 : Row :=
  ⟨4219149, [
  4204902, 4205557, 4206232, 4206908, 4207583, 4208239, 4208875, 4209555, 4210219, 4210863, 4211540, 4212192, 4212819, 4213470,
  4214133, 4214817, 4215479, 4216099, 4216721, 4217377, 4218049, 4218728
], [
  4205563, 4206733, 4207894, 4209023, 4210171, 4211314, 4212443, 4213560, 4214723, 4215853, 4216936, 4218090
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check273 : checkRow 71565312 11964 6908 4204720 row273 = true := by
  decide +kernel

private def row274 : Row :=
  ⟨4233650, [
  4219385, 4220053, 4220731, 4221375, 4222057, 4222707, 4223392, 4224055, 4224732, 4225374, 4226037, 4226675, 4227357, 4228008,
  4228658, 4229321, 4229981, 4230660, 4231332, 4231993, 4232672, 4233333
], [
  4219259, 4220415, 4221557, 4222701, 4223873, 4225037, 4226157, 4227305, 4228415, 4229584, 4230724, 4231906, 4233045
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check274 : checkRow 71827456 11986 6920 4219149 row274 = true := by
  decide +kernel

private def row275 : Row :=
  ⟨4248269, [
  4234027, 4234686, 4235352, 4236029, 4236686, 4237355, 4238019, 4238695, 4239374, 4240059, 4240751, 4241422, 4242072, 4242732,
  4243403, 4244070, 4244746, 4245437, 4246093, 4246767, 4247431, 4248092
], [
  4234228, 4235379, 4236525, 4237673, 4238852, 4240038, 4241221, 4242354, 4243516, 4244676, 4245855, 4246999, 4248150
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check275 : checkRow 72089600 12008 6933 4233650 row275 = true := by
  decide +kernel

private def row276 : Row :=
  ⟨4262696, [
  4248758, 4249400, 4250069, 4250730, 4251421, 4252080, 4252727, 4253393, 4254044, 4254710, 4255360, 4256034, 4256685, 4257342,
  4258012, 4258715, 4259353, 4260072, 4260717, 4261374, 4262006, 4262671
], [
  4249284, 4250433, 4251600, 4252737, 4253885, 4255024, 4256173, 4257313, 4258501, 4259670, 4260814, 4261923
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check276 : checkRow 72351744 12030 6946 4248269 row276 = true := by
  decide +kernel

private def row277 : Row :=
  ⟨4277186, [
  4263343, 4264003, 4264657, 4265316, 4265967, 4266639, 4267329, 4267999, 4268677, 4269331, 4269998, 4270659, 4271278, 4271954,
  4272612, 4273304, 4273998, 4274661, 4275333, 4276020, 4276677
], [
  4263081, 4264208, 4265365, 4266504, 4267667, 4268866, 4269999, 4271113, 4272261, 4273448, 4274609, 4275794, 4276935
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check277 : checkRow 72613888 12052 6958 4262696 row277 = true := by
  decide +kernel

private def row278 : Row :=
  ⟨4291691, [
  4277327, 4278018, 4278689, 4279358, 4280007, 4280689, 4281368, 4282024, 4282684, 4283373, 4284057, 4284711, 4285390, 4286047,
  4286741, 4287403, 4288052, 4288726, 4289384, 4290063, 4290708, 4291375
], [
  4278097, 4279256, 4280415, 4281569, 4282715, 4283901, 4285040, 4286223, 4287389, 4288539, 4289683, 4290825
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check278 : checkRow 72876032 12073 6971 4277186 row278 = true := by
  decide +kernel

private def row279 : Row :=
  ⟨4306139, [
  4292039, 4292694, 4293341, 4293999, 4294671, 4295332, 4295994, 4296659, 4297329, 4298002, 4298672, 4299343, 4300002, 4300687,
  4301354, 4302026, 4302694, 4303372, 4304032, 4304713, 4305389, 4306043
], [
  4291974, 4293121, 4294242, 4295398, 4296561, 4297705, 4298890, 4300026, 4301206, 4302362, 4303529, 4304688, 4305849
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check279 : checkRow 73138176 12095 6983 4291691 row279 = true := by
  decide +kernel

private def row280 : Row :=
  ⟨4320618, [
  4306701, 4307351, 4308020, 4308687, 4309335, 4310012, 4310681, 4311345, 4312008, 4312681, 4313369, 4314045, 4314728, 4315408,
  4316086, 4316779, 4317438, 4318077, 4318756, 4319439, 4320101
], [
  4306975, 4308117, 4309269, 4310429, 4311581, 4312745, 4313930, 4315112, 4316284, 4317446, 4318583, 4319749
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check280 : checkRow 73400320 12117 6996 4306139 row280 = true := by
  decide +kernel

private def row281 : Row :=
  ⟨4335111, [
  4320784, 4321469, 4322125, 4322825, 4323491, 4324162, 4324817, 4325477, 4326167, 4326806, 4327488, 4328144, 4328823, 4329495,
  4330172, 4330822, 4331520, 4332179, 4332851, 4333539, 4334215, 4334901
], [
  4320930, 4322096, 4323281, 4324444, 4325571, 4326729, 4327902, 4329048, 4330220, 4331381, 4332539, 4333725, 4334900
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check281 : checkRow 73662464 12138 7008 4320618 row281 = true := by
  decide +kernel

private def row282 : Row :=
  ⟨4349470, [
  4335570, 4336204, 4336905, 4337580, 4338226, 4338919, 4339573, 4340233, 4340894, 4341572, 4342232, 4342882, 4343509, 4344168,
  4344850, 4345545, 4346192, 4346897, 4347546, 4348216, 4348882
], [
  4336037, 4337224, 4338356, 4339521, 4340676, 4341823, 4342955, 4344067, 4345258, 4346410, 4347581, 4348743
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check282 : checkRow 73924608 12160 7021 4335111 row282 = true := by
  decide +kernel

private def row283 : Row :=
  ⟨4363944, [
  4349554, 4350217, 4350924, 4351600, 4352256, 4352905, 4353578, 4354242, 4354915, 4355575, 4356242, 4356927, 4357600, 4358267,
  4358950, 4359641, 4360309, 4360993, 4361667, 4362322, 4362988, 4363693
], [
  4349890, 4351100, 4352236, 4353387, 4354548, 4355696, 4356871, 4358035, 4359199, 4360375, 4361560, 4362701, 4363903
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check283 : checkRow 74186752 12181 7033 4349470 row283 = true := by
  decide +kernel

private def row284 : Row :=
  ⟨4378336, [
  4364353, 4365022, 4365703, 4366324, 4367016, 4367693, 4368342, 4369051, 4369714, 4370341, 4371034, 4371715, 4372421, 4373108,
  4373759, 4374422, 4375103, 4375778, 4376422, 4377115, 4377783
], [
  4365043, 4366172, 4367346, 4368507, 4369689, 4370823, 4372014, 4373217, 4374338, 4375520, 4376653, 4377838
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check284 : checkRow 74448896 12203 7046 4363944 row284 = true := by
  decide +kernel

private def row285 : Row :=
  ⟨4392840, [
  4378442, 4379138, 4379816, 4380470, 4381175, 4381848, 4382530, 4383214, 4383892, 4384560, 4385248, 4385896, 4386556, 4387205,
  4387889, 4388611, 4389298, 4389952, 4390658, 4391321, 4391999, 4392660
], [
  4379013, 4380173, 4381375, 4382537, 4383712, 4384880, 4386032, 4387166, 4388370, 4389571, 4390745, 4391901
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check285 : checkRow 74711040 12224 7058 4378336 row285 = true := by
  decide +kernel

private def row286 : Row :=
  ⟨4407319, [
  4393316, 4394000, 4394688, 4395326, 4395970, 4396653, 4397337, 4398019, 4398709, 4399394, 4400071, 4400756, 4401433, 4402083,
  4402766, 4403467, 4404139, 4404816, 4405504, 4406196, 4406886
], [
  4393054, 4394227, 4395372, 4396521, 4397695, 4398883, 4400064, 4401240, 4402385, 4403589, 4404752, 4405938, 4407142
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check286 : checkRow 74973184 12246 7070 4392840 row286 = true := by
  decide +kernel

private def row287 : Row :=
  ⟨4421818, [
  4407566, 4408239, 4408922, 4409602, 4410262, 4410945, 4411637, 4412313, 4413000, 4413662, 4414346, 4415020, 4415691, 4416390,
  4417084, 4417753, 4418444, 4419129, 4419802, 4420473, 4421144
], [
  4408311, 4409495, 4410662, 4411850, 4413018, 4414195, 4415348, 4416560, 4417732, 4418937, 4420108, 4421264
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check287 : checkRow 75235328 12267 7083 4407319 row287 = true := by
  decide +kernel

private def row288 : Row :=
  ⟨4436262, [
  4421818, 4422521, 4423210, 4423864, 4424522, 4425221, 4425866, 4426546, 4427227, 4427887, 4428570, 4429259, 4429938, 4430623,
  4431321, 4431961, 4432649, 4433338, 4434020, 4434680, 4435350, 4436069
], [
  4422451, 4423626, 4424769, 4425929, 4427128, 4428263, 4429459, 4430641, 4431801, 4432998, 4434170, 4435310
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check288 : checkRow 75497472 12288 7095 4421818 row288 = true := by
  decide +kernel

private def row289 : Row :=
  ⟨4450822, [
  4436719, 4437409, 4438109, 4438790, 4439473, 4440136, 4440849, 4441515, 4442192, 4442895, 4443569, 4444249, 4444935, 4445616,
  4446271, 4446958, 4447655, 4448341, 4449045, 4449727, 4450414
], [
  4436525, 4437687, 4438890, 4440047, 4441264, 4442440, 4443631, 4444813, 4445959, 4447155, 4448346, 4449544, 4450741
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check289 : checkRow 75759616 12310 7107 4436262 row289 = true := by
  decide +kernel

private def row290 : Row :=
  ⟨4465181, [
  4451097, 4451750
], [
  4451898
]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem check290 : checkRow 76021760 12331 7120 4450822 row290 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private def rows : List Row := [
  row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13,
  row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27,
  row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39, row40, row41,
  row42, row43, row44, row45, row46, row47, row48, row49, row50, row51, row52, row53, row54, row55,
  row56, row57, row58, row59, row60, row61, row62, row63, row64, row65, row66, row67, row68, row69,
  row70, row71, row72, row73, row74, row75, row76, row77, row78, row79, row80, row81, row82, row83,
  row84, row85, row86, row87, row88, row89, row90, row91, row92, row93, row94, row95, row96, row97,
  row98, row99, row100, row101, row102, row103, row104, row105, row106, row107, row108, row109, row110, row111,
  row112, row113, row114, row115, row116, row117, row118, row119, row120, row121, row122, row123, row124, row125,
  row126, row127, row128, row129, row130, row131, row132, row133, row134, row135, row136, row137, row138, row139,
  row140, row141, row142, row143, row144, row145, row146, row147, row148, row149, row150, row151, row152, row153,
  row154, row155, row156, row157, row158, row159, row160, row161, row162, row163, row164, row165, row166, row167,
  row168, row169, row170, row171, row172, row173, row174, row175, row176, row177, row178, row179, row180, row181,
  row182, row183, row184, row185, row186, row187, row188, row189, row190, row191, row192, row193, row194, row195,
  row196, row197, row198, row199, row200, row201, row202, row203, row204, row205, row206, row207, row208, row209,
  row210, row211, row212, row213, row214, row215, row216, row217, row218, row219, row220, row221, row222, row223,
  row224, row225, row226, row227, row228, row229, row230, row231, row232, row233, row234, row235, row236, row237,
  row238, row239, row240, row241, row242, row243, row244, row245, row246, row247, row248, row249, row250, row251,
  row252, row253, row254, row255, row256, row257, row258, row259, row260, row261, row262, row263, row264, row265,
  row266, row267, row268, row269, row270, row271, row272, row273, row274, row275, row276, row277, row278, row279,
  row280, row281, row282, row283, row284, row285, row286, row287, row288, row289, row290
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem certified : Certificate 0 1 1 0 rows := by
  exact ⟨
    check0, check1, check2, check3, check4, check5, check6, check7, check8, check9, check10, check11,
    check12, check13, check14, check15, check16, check17, check18, check19, check20, check21, check22, check23,
    check24, check25, check26, check27, check28, check29, check30, check31, check32, check33, check34, check35,
    check36, check37, check38, check39, check40, check41, check42, check43, check44, check45, check46, check47,
    check48, check49, check50, check51, check52, check53, check54, check55, check56, check57, check58, check59,
    check60, check61, check62, check63, check64, check65, check66, check67, check68, check69, check70, check71,
    check72, check73, check74, check75, check76, check77, check78, check79, check80, check81, check82, check83,
    check84, check85, check86, check87, check88, check89, check90, check91, check92, check93, check94, check95,
    check96, check97, check98, check99, check100, check101, check102, check103, check104, check105, check106, check107,
    check108, check109, check110, check111, check112, check113, check114, check115, check116, check117, check118, check119,
    check120, check121, check122, check123, check124, check125, check126, check127, check128, check129, check130, check131,
    check132, check133, check134, check135, check136, check137, check138, check139, check140, check141, check142, check143,
    check144, check145, check146, check147, check148, check149, check150, check151, check152, check153, check154, check155,
    check156, check157, check158, check159, check160, check161, check162, check163, check164, check165, check166, check167,
    check168, check169, check170, check171, check172, check173, check174, check175, check176, check177, check178, check179,
    check180, check181, check182, check183, check184, check185, check186, check187, check188, check189, check190, check191,
    check192, check193, check194, check195, check196, check197, check198, check199, check200, check201, check202, check203,
    check204, check205, check206, check207, check208, check209, check210, check211, check212, check213, check214, check215,
    check216, check217, check218, check219, check220, check221, check222, check223, check224, check225, check226, check227,
    check228, check229, check230, check231, check232, check233, check234, check235, check236, check237, check238, check239,
    check240, check241, check242, check243, check244, check245, check246, check247, check248, check249, check250, check251,
    check252, check253, check254, check255, check256, check257, check258, check259, check260, check261, check262, check263,
    check264, check265, check266, check267, check268, check269, check270, check271, check272, check273, check274, check275,
    check276, check277, check278, check279, check280, check281, check282, check283, check284, check285, check286, check287,
    check288, check289, check290,
    True.intro⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem length_a : (aValues rows).length = 12332 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem length_b : (bValues rows).length = 7120 := by decide +kernel

private theorem checked_values :
    aValues rows = (List.range' 1 12332).map (Nat.primeCounting' ∘ endpoint 1) ∧
      bValues rows = (List.range' 1 7120).map (Nat.primeCounting' ∘ endpoint 3) := by
  have h := certificate_spec rows 0 1 1 0 (by decide) certified
  rw [length_a, length_b] at h
  exact h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem last_a : Nat.primeCounting' (endpoint 1 12332) = 4451750 := by
  have h := congrArg (fun xs : List ℕ => xs[12331]?) checked_values.1
  change (aValues rows)[12331]? = _ at h
  have hv : (aValues rows)[12331]? = some 4451750 := by decide +kernel
  have hi : (List.range' 1 12332)[12331]? = some 12332 := List.getElem?_range' (by decide)
  rw [hv, List.getElem?_map, hi, Option.map_some, Function.comp_apply] at h
  exact (Option.some.inj h).symm

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem last_b : Nat.primeCounting' (endpoint 3 7120) = 4451898 := by
  have h := congrArg (fun xs : List ℕ => xs[7119]?) checked_values.2
  change (bValues rows)[7119]? = _ at h
  have hv : (bValues rows)[7119]? = some 4451898 := by decide +kernel
  have hi : (List.range' 1 7120)[7119]? = some 7120 := List.getElem?_range' (by decide)
  rw [hv, List.getElem?_map, hi, Option.map_some, Function.comp_apply] at h
  exact (Option.some.inj h).symm

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem no_hits : noSum 4451211 19453 (aValues rows) (bValues rows).reverse = true := by
  decide +kernel

private theorem no_representation (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    Nat.primeCounting' (endpoint 1 k) + Nat.primeCounting' (endpoint 3 m) ≠ 4451211 := by
  intro h
  have hkl : k < 12332 := by
    by_contra! hp
    have hmono := Nat.monotone_primeCounting' (endpoint_mono 1 hp)
    rw [last_a] at hmono
    omega
  have hml : m < 7120 := by
    by_contra! hp
    have hmono := Nat.monotone_primeCounting' (endpoint_mono 3 hp)
    rw [last_b] at hmono
    omega
  have hA : Nat.primeCounting' (endpoint 1 k) ∈ aValues rows := by
    rw [checked_values.1]
    exact List.mem_map.mpr ⟨k, List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩, rfl⟩
  have hB : Nat.primeCounting' (endpoint 3 m) ∈ bValues rows := by
    rw [checked_values.2]
    exact List.mem_map.mpr ⟨m, List.mem_range'.mpr ⟨m - 1, by omega, by omega⟩, rfl⟩
  have sa : (aValues rows).Pairwise (· ≤ ·) := checked_values.1 ▸ values_sorted 1 1 12332
  have sb : (bValues rows).Pairwise (· ≤ ·) := checked_values.2 ▸ values_sorted 1 3 7120
  have sr : (bValues rows).reverse.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr sb
  exact noSum_sound sa sr no_hits _ hA _ (List.mem_reverse.mpr hB) h

theorem counterexample : OMA.S_oeis_a263107.a 4451211 = 0 := by
  unfold OMA.S_oeis_a263107.a
  have he : {t : ℕ × ℕ | OMA.S_oeis_a263107.P 4451211 t.1 t.2} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨k, m⟩
    rintro ⟨hk, hm, h⟩
    apply no_representation k m hk hm
    simpa only [endpoint, one_mul, Nat.primeCounting_eq_primeCounting'_succ] using h
  rw [he, Set.ncard_empty]

end OMA.P_oeis_a263107

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263107.main) := by
  intro h
  have hp := h 4451211 (by decide)
  rw [OMA.P_oeis_a263107.counterexample] at hp
  omega
