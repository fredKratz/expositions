import OMAStatements.S_oeis_a083144

/-!
Original proof of OEIS A083144:
For every `n ≥ 1`, there exists an `n`-digit base-10 palindrome divisible by `nthPrime n`.

Method:
1. Represent `n`-digit palindromes via symmetric digit functions `f : Fin n → ℕ` with `f 0 ≠ 0`.
2. Pack `k` disjoint odd-length palindromic sub-blocks of length `L = 2 * B - 1` into the left
   half `{1, ..., n / 2 - 1}` and mirror them to the right half. Because each sub-block is itself
   a palindrome, its residue modulo `p` scales cleanly by `W j = 10^(n - j - L) + 10^j`.
3. For any prime `p ≥ 13`, `99 ≠ 0 (mod p)`, so at least one of every two adjacent offsets
   `j, j + 1` has `W j ≠ 0 (mod p)`.
4. Each sub-block of top-`B`-digit palindromes `< p` gives `min (10 ^ B) (p / 10 ^ (B - 1))`
   distinct residues mod `p`. Iterated Cauchy–Davenport covers all of `ZMod p` (including `0`).
5. A pure-`ℕ` central binomial bound `4^m ≤ (2m + 1) * (2m)^n` closes all `p ≥ 25000`;
   disjoint dyadic prime counts cover `500 ≤ p < 25000`; 4-digit-pair witnesses cover `n ≤ 95`.
-/

-- Shortening note: steps 1–3 are now implemented with palindromic digit lists instead of symmetric
-- digit functions `f : Fin n → ℕ`: blocks are nested as `q ++ l ++ q` (`wrap`, `good_step`), the
-- weight of a block is `1 + 10 ^ e`, and of the two exponents `e`, `e + 2` one has nonzero weight
-- (since `99 ≠ 0 (mod p)`); the outer digit pair is fixed to `1`, so the covering bound used by
-- `hasPalMul_of_blocks` is `p ≤ 1 + k * (M - 1)` (no separate outer-digit residue set).
-- Removed: `ofDigits_ofFn_eq_sum`, `hasPalMul_of_symm`. Added: `PalL`, `hasPalMul_of_list`, `wrap`.

namespace OMA.P_oeis_a083144

open Finset
open scoped Pointwise BigOperators

private def HasPalMul (n p : ℕ) : Prop :=
  ∃ m : ℕ, (Nat.digits 10 m).length = n ∧ (Nat.digits 10 m).Palindrome ∧ p ∣ m

/-- `l` is a palindromic list of `m` decimal digits (leading zeros allowed). -/
private def PalL (m : ℕ) (l : List ℕ) : Prop :=
  l.length = m ∧ l.reverse = l ∧ ∀ x ∈ l, x < 10

private lemma hasPalMul_of_list {n p : ℕ} {l : List ℕ} (h : PalL n l)
    (hl : ∀ h : l ≠ [], l.getLast h ≠ 0) (hd : p ∣ Nat.ofDigits 10 l) : HasPalMul n p := by
  rw [← Nat.digits_ofDigits 10 (by decide) l h.2.2 hl] at h
  exact ⟨_, h.1, .of_reverse_eq h.2.1, hd⟩

/-- Wrapping a palindromic list `l` of length `m` in a palindromic block `q` of length `L`. -/
private lemma wrap {L m : ℕ} {q l : List ℕ} (hq : PalL L q) (hl : PalL m l) :
    PalL (m + 2 * L) (q ++ l ++ q) ∧ Nat.ofDigits 10 (q ++ l ++ q) =
      Nat.ofDigits 10 q * (1 + 10 ^ (L + m)) + 10 ^ L * Nat.ofDigits 10 l := by
  obtain ⟨h1, h2, h3⟩ := hq
  obtain ⟨h4, h5, h6⟩ := hl
  refine ⟨⟨by simp [h1, h4]; omega, by simp [h2, h5], ?_⟩, ?_⟩
  · simp only [List.mem_append]; rintro x ((h | h) | h); exacts [h3 x h, h6 x h, h3 x h]
  · simp only [Nat.ofDigits_append, List.length_append, h1, h4]; ring

/-! ### Part 1: Odd-length palindromic sub-blocks -/
-- Shortening note: removed `palDigit`, `palDigit_lt`, `palDigit_symm`, `palVal`, `sum_digits_div_pow`,
-- `palVal_div_pow`, `palVal_lt`, `palVal_inj`; added `blk`, `blk_spec` (blocks built from
-- `Nat.digitsAppend`).

private def blk (B x : ℕ) : List ℕ :=
  (Nat.digitsAppend 10 B x).tail.reverse ++ Nat.digitsAppend 10 B x

private lemma blk_spec {B x : ℕ} (hx : x < 10 ^ B) : PalL (2 * B - 1) (blk B x) ∧
    ∃ r < 10 ^ (B - 1), Nat.ofDigits 10 (blk B x) = r + 10 ^ (B - 1) * x := by
  have hl := Nat.length_digitsAppend (by decide : 1 < 10) B hx
  have hd := fun i => Nat.lt_of_mem_digitsAppend (by decide : 1 < 10) B i (n := x)
  have hd' : ∀ i ∈ (Nat.digitsAppend 10 B x).tail.reverse, i < 10 :=
    fun i h => hd i (List.mem_of_mem_tail (List.mem_reverse.mp h))
  refine ⟨⟨by simp [blk, hl]; omega, ?_, ?_⟩, _,
    by simpa [hl] using Nat.ofDigits_lt_base_pow_length (by decide) hd', ?_⟩
  · unfold blk; generalize Nat.digitsAppend 10 B x = w; cases w <;> simp
  · simp only [blk, List.mem_append]; rintro i (h | h); exacts [hd' i h, hd i h]
  · rw [blk, Nat.ofDigits_append, List.length_reverse, List.length_tail, hl, Nat.digitsAppend,
      Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

/-! ### Part 2: Disjoint palindromic sub-blocks and Cauchy–Davenport -/
-- Shortening note: removed `block_weight_ne_zero`, `sum_fin_pal_mirror`, `card_sum_blocks`,
-- `mem_sum_fin_zmod`, `exists_zero_of_card_blocks`, `hasPalMul_from_blocks`; added `Good`, `Good.mono`,
-- `good_step`; rewrote `hasPalMul_of_blocks` (statement: `hcover` is now `p ≤ 1 + …` instead of
-- `p ≤ 9 + …`; proof rewritten).

/-- At least `c` residues mod `p` are values of palindromic `m`-digit lists. -/
private def Good (p m c : ℕ) : Prop :=
  ∃ S : Finset (ZMod p), c ≤ S.card ∧ ∀ z ∈ S, ∃ l, PalL m l ∧ ((Nat.ofDigits 10 l : ℕ) : ZMod p) = z

private lemma Good.mono {p m c d : ℕ} (h : Good p m c) (hd : d ≤ c) : Good p m d :=
  let ⟨S, hS, h⟩ := h; ⟨S, hd.trans hS, h⟩

private lemma good_step {p m c L : ℕ} (hp : p.Prime) (hc : Good p m c) (hc1 : 1 ≤ c)
    (Q : Finset (List ℕ)) (hQ : ∀ q ∈ Q, PalL L q) (hne : Q.Nonempty) (h10 : (10 : ZMod p) ≠ 0) :
    Good p (m + 2 * L)
      (min p (c + (Q.image fun q => ((Nat.ofDigits 10 q : ℕ) : ZMod p) * (1 + 10 ^ (L + m))).card - 1)) := by
  have := Fact.mk hp
  obtain ⟨S, hS, hSl⟩ := hc
  refine ⟨Q.image (fun q => ((Nat.ofDigits 10 q : ℕ) : ZMod p) * (1 + 10 ^ (L + m))) +
    S.image ((10 : ZMod p) ^ L * ·), ?_, ?_⟩
  · have := ZMod.cauchy_davenport hp
      (hne.image fun q => ((Nat.ofDigits 10 q : ℕ) : ZMod p) * (1 + 10 ^ (L + m)))
      ((Finset.card_pos.mp (by omega) : S.Nonempty).image ((10 : ZMod p) ^ L * ·))
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero L h10))] at this
    omega
  · intro z hz
    obtain ⟨_, ha, _, hb, rfl⟩ := Finset.mem_add.mp hz
    simp only [Finset.mem_image] at ha hb
    obtain ⟨q, hq, rfl⟩ := ha
    obtain ⟨s, hs, rfl⟩ := hb
    obtain ⟨l, hl, rfl⟩ := hSl s hs
    have hw := wrap (hQ q hq) hl
    exact ⟨_, hw.1, by rw [hw.2]; push_cast; ring⟩

private theorem hasPalMul_of_blocks {n p B : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (hB : 1 ≤ B) (hn : 2 ≤ n)
    (hM1 : 1 ≤ min (10 ^ B) (p / 10 ^ (B - 1)))
    (hcover : p ≤ 1 + ((n / 2 - 1) / (2 * B)) * (min (10 ^ B) (p / 10 ^ (B - 1)) - 1)) :
    HasPalMul n p := by
  have : Fact p.Prime := ⟨hp⟩
  have hM : min (10 ^ B) (p / 10 ^ (B - 1)) ≤ 10 ^ B ∧ min (10 ^ B) (p / 10 ^ (B - 1)) ≤ p / 10 ^ (B - 1) :=
    ⟨min_le_left _ _, min_le_right _ _⟩
  generalize min (10 ^ B) (p / 10 ^ (B - 1)) = M at hM1 hcover hM
  have h10 : (10 : ZMod p) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 10 p).mp (by exact_mod_cast h))
    omega
  have h99 : ∀ e, (1 + 10 ^ e : ZMod p) ≠ 0 ∨ (1 + 10 ^ (e + 2) : ZMod p) ≠ 0 := by
    intro e
    by_contra! h
    rcases mul_eq_zero.mp (by linear_combination h.2 - h.1 : (99 : ZMod p) * 10 ^ e = 0) with h | h
    · rcases hp.dvd_mul.mp (show p ∣ 9 * 11 from
        (ZMod.natCast_eq_zero_iff 99 p).mp (by exact_mod_cast h)) with h | h <;>
        have := Nat.le_of_dvd (by decide) h <;> omega
    · exact pow_ne_zero e h10 h
  have pad : ∀ m c, Good p m c → 1 ≤ c → c ≤ p → Good p (m + 2) c := fun m c h h1 h2 =>
    (good_step (L := 1) hp h h1 {[0]} (by simp; exact ⟨rfl, rfl, by simp⟩) (by simp) h10).mono (by simp; omega)
  have hP : 0 < 10 ^ (B - 1) := by positivity
  have hstep : ∀ m c, Good p m c → 1 ≤ c → (1 + 10 ^ (2 * B - 1 + m) : ZMod p) ≠ 0 →
      Good p (m + 2 * (2 * B - 1)) (min p (c + M - 1)) := by
    intro m c hc hc1 hW
    refine (good_step hp hc hc1 ((Finset.range M).image (blk B)) ?_ ?_ h10).mono ?_
    · simp only [Finset.mem_image, Finset.mem_range]
      rintro _ ⟨x, hx, rfl⟩; exact (blk_spec (B := B) (by omega)).1
    · exact (Finset.nonempty_range_iff.mpr (by omega)).image _
    rw [Finset.image_image, Finset.card_image_of_injOn, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_range, Set.mem_Iio, Function.comp] at hx hy hxy
    obtain ⟨r, hr, hrx⟩ := (blk_spec (B := B) (x := x) (by omega)).2
    obtain ⟨s, hs, hsy⟩ := (blk_spec (B := B) (x := y) (by omega)).2
    have hlt : ∀ r x, r < 10 ^ (B - 1) → x < M → r + 10 ^ (B - 1) * x < p := fun r x hr hx => by
      have := Nat.mul_le_mul_left (10 ^ (B - 1)) (show x + 1 ≤ p / 10 ^ (B - 1) by omega)
      have := Nat.mul_div_le p (10 ^ (B - 1))
      rw [Nat.mul_succ] at *; omega
    have := mul_right_cancel₀ hW hxy
    rw [hrx, hsy, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt r x hr hx),
      Nat.mod_eq_of_lt (hlt s y hs hy)] at this
    have e := congrArg (· / 10 ^ (B - 1)) this
    simp only [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hs] at e
    simpa using e
  have key : ∀ k m, k * (4 * B) ≤ m → Good p m (min p (1 + k * (M - 1))) := by
    intro k
    induction k with
    | zero =>
      intro m _
      refine ⟨{0}, by simp, fun z hz => ⟨List.replicate m 0, ⟨by simp, by simp, by simp⟩, ?_⟩⟩
      rw [Finset.mem_singleton.mp hz]; simp
    | succ k ih =>
      intro m hm
      rw [Nat.succ_mul] at hm
      have hk := ih (m - 4 * B) (by omega)
      have := add_one_mul k (M - 1)
      rcases h99 (2 * B - 1 + (m - 4 * B)) with hW | hW
      · rw [show m = m - 4 * B + 2 * (2 * B - 1) + 2 by omega]
        exact (pad _ _ (hstep _ _ hk (by omega) hW) (by omega) (by omega)).mono (by omega)
      · rw [show m = m - 4 * B + 2 + 2 * (2 * B - 1) by omega]
        exact (hstep _ _ (pad _ _ hk (by omega) (by omega)) (by omega)
          (by rwa [← add_assoc])).mono (by omega)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hk := Nat.div_mul_le_self (n / 2 - 1) (2 * B)
  obtain ⟨S, hS, hSl⟩ := key ((n / 2 - 1) / (2 * B)) (n - 2)
    (by rw [show 4 * B = 2 * (2 * B) by ring, ← mul_assoc, mul_comm _ 2, mul_assoc]; omega)
  have hcard : S.card = Fintype.card (ZMod p) := by
    have := S.card_le_univ; rw [ZMod.card] at *; omega
  obtain ⟨l, hl, hlv⟩ := hSl (-(1 + 10 ^ (n - 1)) * 10⁻¹)
    (by rw [Finset.eq_univ_of_card S hcard]; exact Finset.mem_univ _)
  have hw := wrap (L := 1) (q := [1]) ⟨rfl, rfl, by simp⟩ hl
  rw [show n - 2 + 2 * 1 = n by omega] at hw
  refine hasPalMul_of_list hw.1 (by simp) ((ZMod.natCast_eq_zero_iff _ _).mp ?_)
  rw [hw.2, Nat.ofDigits_singleton, show 1 + (n - 2) = n - 1 by omega]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, hlv]
  linear_combination (-(1 + 10 ^ (n - 1)) : ZMod p) * mul_inv_cancel₀ h10
/-! ### Part 3: Pure-ℕ Chebyshev bound `2 * (p - 1) < 7 * (d + 1) * (n + 1)` -/
-- Shortening note: rewrote the proofs of `pow10_ge_quad` (no `nlinarith`) and `hasPalMul_large` (its
-- covering goals now read `p ≤ 1 + k * (M - 1)`, matching the new `hasPalMul_of_blocks`; no `nlinarith`).

private lemma central_binom_chebyshev (m : ℕ) (hm : 1 ≤ m) :
    4 ^ m ≤ (2 * m + 1) * (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
  have h4 : 4 ^ m = 2 ^ (2 * m) := by rw [pow_mul]; norm_num
  have hsum : 2 ^ (2 * m) = ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j :=
    (Nat.sum_range_choose (2 * m)).symm
  have hmid : ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j ≤ (2 * m + 1) * (2 * m).choose m := by
    calc ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j
        ≤ ∑ _j ∈ Finset.range (2 * m + 1), (2 * m).choose ((2 * m) / 2) :=
          Finset.sum_le_sum fun j _ => Nat.choose_le_middle j (2 * m)
      _ = (2 * m + 1) * (2 * m).choose m := by simp
  have hpos : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hfac : (2 * m).choose m ≤ (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := by
    have hprod := Nat.prod_factorization_pow_eq_self hpos
    rw [← hprod, Finsupp.prod]
    have hle1 : ∏ q ∈ ((2 * m).choose m).factorization.support,
        q ^ (((2 * m).choose m).factorization q) ≤
        ∏ _q ∈ ((2 * m).choose m).factorization.support, (2 * m) :=
      Finset.prod_le_prod' fun q _ => Nat.pow_factorization_choose_le (by omega)
    rw [Finset.prod_const] at hle1
    have hsub : ((2 * m).choose m).factorization.support ⊆ (Finset.range (2 * m + 1)).filter Nat.Prime := by
      intro q hq
      rw [Nat.support_factorization] at hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ (2 * m).choose m := Nat.dvd_of_mem_primeFactors hq
      have hqle : q ≤ 2 * m := by
        by_contra hgt
        have hzero := Nat.factorization_choose_eq_zero_of_lt (n := 2 * m) (k := m) (p := q) (by omega)
        have hne : ((2 * m).choose m).factorization q ≠ 0 :=
          Nat.ne_of_gt ((Nat.Prime.dvd_iff_one_le_factorization hqp hpos).mp hqd)
        exact hne hzero
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp⟩
    have hcard : ((2 * m).choose m).factorization.support.card ≤ Nat.count Nat.Prime (2 * m + 1) := by
      rw [Nat.count_eq_card_filter_range]; exact Finset.card_le_card hsub
    exact hle1.trans (Nat.pow_le_pow_right (by omega) hcard)
  calc 4 ^ m = 2 ^ (2 * m) := h4
    _ = ∑ j ∈ Finset.range (2 * m + 1), (2 * m).choose j := hsum
    _ ≤ (2 * m + 1) * (2 * m).choose m := hmid
    _ ≤ (2 * m + 1) * (2 * m) ^ (Nat.count Nat.Prime (2 * m + 1)) := Nat.mul_le_mul_left _ hfac

private lemma prime_index_chebyshev {n p d : ℕ} (hn : 1 ≤ n)
    (hp_eq : p = OMA.S_oeis_a083144.nthPrime n) (hp_ge : 3 ≤ p) (hpd : p < 10 ^ (d + 1)) :
    2 * (p - 1) < 7 * (d + 1) * (n + 1) := by
  have hp_prime : p.Prime := hp_eq ▸ Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hodd : p % 2 = 1 := by rcases hp_prime.eq_two_or_odd with rfl | h <;> [omega; exact h]
  let m := p / 2
  have hm1 : 1 ≤ m := by omega
  have h2m1 : 2 * m + 1 = p := by omega
  have hcnt : Nat.count Nat.Prime (2 * m + 1) ≤ n := by
    rw [h2m1, hp_eq, OMA.S_oeis_a083144.nthPrime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hch' : 4 ^ m ≤ (2 * m + 1) * (2 * m) ^ n :=
    (central_binom_chebyshev m hm1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hcnt))
  have hsq : (4 ^ m) ^ 2 ≤ ((2 * m + 1) * (2 * m) ^ n) ^ 2 := Nat.pow_le_pow_left hch' 2
  have hbase : (2 * m + 1) ^ 2 < 2 ^ (7 * (d + 1)) := by
    have h1 : (2 * m + 1) ^ 2 ≤ (10 ^ (d + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (10 ^ (d + 1)) ^ 2 = 100 ^ (d + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h3 : 100 ^ (d + 1) < 128 ^ (d + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
    have h4 : 128 ^ (d + 1) = 2 ^ (7 * (d + 1)) := by rw [pow_mul]; norm_num
    omega
  have hbase2 : (2 * m) ^ 2 ≤ 2 ^ (7 * (d + 1)) :=
    (Nat.pow_le_pow_left (by omega : 2 * m ≤ 2 * m + 1) 2).trans hbase.le
  have hlhs : (4 ^ m) ^ 2 = 2 ^ (4 * m) := by
    rw [← pow_mul, show 4 = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have hrhs : ((2 * m + 1) * (2 * m) ^ n) ^ 2 < 2 ^ (7 * (d + 1) * (n + 1)) := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
    calc (2 * m + 1) ^ 2 * ((2 * m) ^ 2) ^ n
        < 2 ^ (7 * (d + 1)) * (2 ^ (7 * (d + 1))) ^ n :=
          Nat.mul_lt_mul_of_lt_of_le' hbase (Nat.pow_le_pow_left hbase2 n) (by positivity)
      _ = 2 ^ (7 * (d + 1) * (n + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hpow_lt : 2 ^ (4 * m) < 2 ^ (7 * (d + 1) * (n + 1)) := by
    rw [← hlhs]; exact lt_of_le_of_lt hsq hrhs
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
  omega

private lemma pow10_ge_quad : ∀ B : ℕ, 4 ≤ B → 56 * B ^ 2 + 1 ≤ 10 ^ (B - 1) := by
  intro B hB
  induction B, hB using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 10 ^ (k + 1 - 1) = 10 * 10 ^ (k - 1) := by
      rw [show k + 1 - 1 = k - 1 + 1 by omega, pow_succ']
    have := Nat.le_self_pow two_ne_zero k
    have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega

private theorem hasPalMul_large {n : ℕ} (hn : 1 ≤ n) (hp_big : 25000 ≤ OMA.S_oeis_a083144.nthPrime n) :
    HasPalMul n (OMA.S_oeis_a083144.nthPrime n) := by
  let p := OMA.S_oeis_a083144.nthPrime n
  have hp_prime : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  let d := Nat.log 10 p
  have hd_lo : 10 ^ d ≤ p := Nat.pow_log_le_self 10 (by omega)
  have hd_hi : p < 10 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hd4 : 4 ≤ d := by
    by_contra hlt
    have : 10 ^ (d + 1) ≤ 10 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hch : 2 * p < 7 * (d + 1) * (n + 1) + 2 := by
    have := prime_index_chebyshev hn rfl (by omega) hd_hi; omega
  let B := d / 2 + 1
  have hB3 : 3 ≤ B := by dsimp [B]; omega
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    have hp1 : p = 2 := by simp [p, OMA.S_oeis_a083144.nthPrime, hn1]
    omega
  let M := min (10 ^ B) (p / 10 ^ (B - 1))
  let k := (n / 2 - 1) / (2 * B)
  have hk_bound : n + 1 ≤ 4 * B * k + 4 * B + 3 := by
    have hdiv : n / 2 - 1 < k * (2 * B) + 2 * B := Nat.lt_div_mul_add (a := n / 2 - 1) (b := 2 * B) (by omega)
    have hmul : 4 * B * k = 2 * (k * (2 * B)) := by ring
    omega
  have hM_ge : 1 ≤ M := by
    have h1 : 1 ≤ 10 ^ B := Nat.one_le_pow B 10 (by decide)
    have h2 : 10 ^ (B - 1) ≤ p := (Nat.pow_le_pow_right (by decide) (by dsimp [B]; omega)).trans hd_lo
    exact le_min h1 ((Nat.le_div_iff_mul_le (by positivity)).mpr (by omega))
  apply hasPalMul_of_blocks hp_prime (by omega) (by omega) hn2 hM_ge
  change p ≤ 1 + k * (M - 1)
  by_cases hd_eq : d = 4
  · have hB_eq : B = 3 := by dsimp [B]; omega
    have hch4 : 2 * p < 35 * (n + 1) + 2 := by rw [hd_eq] at hch; omega
    have hk4 : n + 1 ≤ 12 * k + 15 := by rw [hB_eq] at hk_bound; omega
    have h420 : 2 * p < 420 * k + 527 := by omega
    have hM250 : 250 ≤ M := by
      dsimp [M]; rw [hB_eq]
      exact le_min (by decide) ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega))
    have hmul : 420 * k * 249 ≤ 420 * (k * (M - 1)) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    omega
  · have hd_le : d + 1 ≤ 2 * B := by dsimp [B]; omega
    have hchB : 2 * p < 14 * B * (n + 1) + 2 := by
      have : 7 * (d + 1) * (n + 1) ≤ 14 * B * (n + 1) := by
        have := Nat.mul_le_mul_left 7 hd_le
        have := Nat.mul_le_mul_right (n + 1) this
        linarith
      omega
    have h56 : 2 * p < 56 * B ^ 2 * k + 56 * B ^ 2 + 42 * B + 2 := by
      have := Nat.mul_le_mul_left (14 * B) hk_bound
      linarith
    by_cases hd5_eq : d = 5
    · have hB_eq : B = 3 := by dsimp [B]; omega
      have hp100k : 10 ^ 5 ≤ p := hd5_eq ▸ hd_lo
      have hM1000 : 1000 ≤ M := by
        dsimp [M]; rw [hB_eq]
        exact le_min (by decide) ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega))
      have h504 : 2 * p < 504 * k + 632 := by rw [hB_eq] at h56; omega
      have hmul : 504 * k * 999 ≤ 504 * (k * (M - 1)) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      omega
    · have hB4 : 4 ≤ B := by dsimp [B]; omega
      have hp_loB : 10 ^ (2 * B - 2) ≤ p :=
        (Nat.pow_le_pow_right (by decide) (by dsimp [B]; omega)).trans hd_lo
      have hM_lo : 10 ^ (B - 1) ≤ M := by
        dsimp [M]
        apply le_min (Nat.pow_le_pow_right (by decide) (by omega))
        refine (Nat.le_div_iff_mul_le (show 0 < 10 ^ (B - 1) by positivity)).mpr ?_
        calc 10 ^ (B - 1) * 10 ^ (B - 1) = 10 ^ (2 * B - 2) := by rw [← pow_add]; congr 1; omega
          _ ≤ p := hp_loB
      have hquad := pow10_ge_quad B hB4
      have h1000 : 1000 ≤ 10 ^ (B - 1) :=
        show 10 ^ 3 ≤ 10 ^ (B - 1) from Nat.pow_le_pow_right (by decide) (by omega)
      have hp_bigB : 56 * B ^ 2 + 42 * B + 2 ≤ p := by
        have h1 : 10 ^ (B - 1) * 10 ^ (B - 1) = 10 ^ (2 * B - 2) := by rw [← pow_add]; congr 1; omega
        have := Nat.mul_le_mul_right (10 ^ (B - 1)) h1000
        have := Nat.le_self_pow two_ne_zero B
        omega
      have := Nat.mul_le_mul_right k (show 56 * B ^ 2 ≤ M - 1 by omega)
      have := Nat.mul_comm (M - 1) k
      omega

/-! ### Part 4: Disjoint dyadic prime counts up to `10240` -/
-- Shortening note: rewrote the definition of `isPGo` (the same Boolean test, written with `Nat.blt`,
-- `||` and `&&` instead of `if`); rewrote the proofs of `isPGo_true_iff`, `isPFast_iff` (no
-- `nlinarith`; `decide` replaced by `decide +kernel`) and of `cnt_0_512`, `cnt_512_1024`,
-- `cnt_1024_2048`, `cnt_2048_3072`, `cnt_3072_4096`, `cnt_4096_6144`, `cnt_6144_8192`,
-- `cnt_8192_10240` (`decide` replaced by `decide +kernel`).

private def smallPrimes101 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private def isPGo (q : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => q.blt (p * p) || (Nat.blt 0 (q % p) && isPGo q ps)

private def isPFast (q : ℕ) : Bool :=
  if q < 2 then false
  else if q % 2 == 0 then q == 2
  else if q % 3 == 0 then q == 3
  else if q % 5 == 0 then q == 5
  else isPGo q smallPrimes101

private lemma isPGo_true_iff (q : ℕ) : ∀ (L : List ℕ), L.Pairwise (· < ·) →
    (isPGo q L = true ↔ ∀ p ∈ L, p * p ≤ q → q % p ≠ 0) := by
  intro L; induction L with
  | nil => intro _; simp [isPGo]
  | cons a t ih =>
    intro hpw
    rcases List.pairwise_cons.mp hpw with ⟨hlt, hpw_t⟩
    simp only [isPGo, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, ih hpw_t, List.forall_mem_cons]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨fun _ => by omega, fun p hp _ => by
          have := Nat.mul_lt_mul'' (hlt p hp) (hlt p hp); omega⟩
      · exact ⟨fun _ => by omega, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h : q < a * a
      · exact .inl h
      · exact .inr ⟨by have := h1 (by omega); omega, h2⟩

private lemma isPFast_iff {q : ℕ} (hq : q < 10609) : isPFast q = true ↔ q.Prime := by
  have hpw : smallPrimes101.Pairwise (· < ·) := by decide +kernel
  have hall_p : ∀ p ∈ smallPrimes101, p.Prime := by
    decide +kernel
  have hcover : ∀ p < 103, p.Prime → p = 2 ∨ p = 3 ∨ p = 5 ∨ p ∈ smallPrimes101 := by decide +kernel
  unfold isPFast
  by_cases hlt2 : q < 2
  · simp only [hlt2, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · simp only [hlt2, ↓reduceIte]
    by_cases hm2 : q % 2 = 0
    · simp only [hm2, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      constructor
      · rintro rfl; decide
      · intro hp; rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm2) with h | h <;> [omega; exact h.symm]
    · simp only [beq_false_of_ne hm2, Bool.false_eq_true, ↓reduceIte]
      by_cases hm3 : q % 3 = 0
      · simp only [hm3, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
        constructor
        · rintro rfl; decide
        · intro hp; rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm3) with h | h <;> [omega; exact h.symm]
      · simp only [beq_false_of_ne hm3, Bool.false_eq_true, ↓reduceIte]
        by_cases hm5 : q % 5 = 0
        · simp only [hm5, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
          constructor
          · rintro rfl; decide
          · intro hp; rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm5) with h | h <;> [omega; exact h.symm]
        · simp only [beq_false_of_ne hm5, Bool.false_eq_true, ↓reduceIte, isPGo_true_iff q smallPrimes101 hpw]
          constructor
          · intro hall
            by_contra hnot
            let d := q.minFac
            have hdp : d.Prime := Nat.minFac_prime (by omega)
            have hdd : d ∣ q := Nat.minFac_dvd q
            have hdsq : d * d ≤ q := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
            have hdlt : d < 103 := by
              by_contra h; have := Nat.mul_le_mul (not_lt.mp h) (not_lt.mp h); omega
            rcases hcover d hdlt hdp with hd2 | hd3 | hd5 | hmem
            · rw [hd2] at hdd; exact hm2 (Nat.mod_eq_zero_of_dvd hdd)
            · rw [hd3] at hdd; exact hm3 (Nat.mod_eq_zero_of_dvd hdd)
            · rw [hd5] at hdd; exact hm5 (Nat.mod_eq_zero_of_dvd hdd)
            · exact hall d hmem hdsq (Nat.mod_eq_zero_of_dvd hdd)
          · intro hp p hpm hpsq hmod
            have hd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
            have hpp : p.Prime := hall_p p hpm
            rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
            · exact hpp.ne_one rfl
            · have := Nat.mul_le_mul_left p hpp.two_le; omega

private def cntPow2 : ℕ → ℕ → ℕ
  | 0, lo => if isPFast lo then 1 else 0
  | d + 1, lo => cntPow2 d lo + cntPow2 d (lo + 2 ^ d)

private lemma cntPow2_eq : ∀ (d lo : ℕ), lo + 2 ^ d ≤ 10609 →
    cntPow2 d lo = ((Finset.Ico lo (lo + 2 ^ d)).filter Nat.Prime).card := by
  intro d; induction d with
  | zero =>
    intro lo hle
    simp only [cntPow2, pow_zero, Nat.Ico_succ_singleton]
    by_cases hp : lo.Prime
    · have ht : isPFast lo = true := (isPFast_iff (by omega)).mpr hp
      simp [ht, hp, Finset.filter_singleton]
    · have hf : isPFast lo = false := Bool.eq_false_iff.mpr fun ht => hp ((isPFast_iff (by omega)).mp ht)
      simp [hf, hp, Finset.filter_singleton]
  | succ d ih =>
    intro lo hle
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hle1 : lo + 2 ^ d ≤ 10609 := le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) (hpow ▸ hle)
    have hle2 : lo + 2 ^ d + 2 ^ d ≤ 10609 := by rw [add_assoc, ← hpow]; exact hle
    simp only [cntPow2]
    rw [ih lo hle1, ih (lo + 2 ^ d) hle2]
    have hunion : Finset.Ico lo (lo + 2 ^ (d + 1)) =
        Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint ((Finset.Ico lo (lo + 2 ^ d)).filter Nat.Prime)
        ((Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2; omega
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

private lemma count_add_Ico (a b : ℕ) :
    Nat.count Nat.Prime (a + b) = Nat.count Nat.Prime a + ((Finset.Ico a (a + b)).filter Nat.Prime).card := by
  simp only [Nat.count_eq_card_filter_range]
  have hunion : Finset.range (a + b) = Finset.range a ∪ Finset.Ico a (a + b) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint ((Finset.range a).filter Nat.Prime) ((Finset.Ico a (a + b)).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

private lemma cnt_0_512 : cntPow2 9 0 = 97 := by decide +kernel
private lemma cnt_512_1024 : cntPow2 9 512 = 75 := by decide +kernel
private lemma cnt_1024_2048 : cntPow2 10 1024 = 137 := by decide +kernel
private lemma cnt_2048_3072 : cntPow2 10 2048 = 130 := by decide +kernel
private lemma cnt_3072_4096 : cntPow2 10 3072 = 125 := by decide +kernel
private lemma cnt_4096_6144 : cntPow2 11 4096 = 237 := by decide +kernel
private lemma cnt_6144_8192 : cntPow2 11 6144 = 227 := by decide +kernel
private lemma cnt_8192_10240 : cntPow2 11 8192 = 226 := by decide +kernel

private lemma pi_512 : Nat.count Nat.Prime 512 = 97 := by
  have h0 := cntPow2_eq 9 0 (by decide)
  rw [cnt_0_512, zero_add] at h0
  rw [Nat.count_eq_card_filter_range, show Finset.range 512 = Finset.Ico 0 (2 ^ 9) by ext x; simp]
  exact h0.symm
private lemma pi_1024 : Nat.count Nat.Prime 1024 = 172 := by
  have h := count_add_Ico 512 (2 ^ 9)
  rw [← cntPow2_eq 9 512 (by decide), cnt_512_1024, pi_512] at h; exact h
private lemma pi_2048 : Nat.count Nat.Prime 2048 = 309 := by
  have h := count_add_Ico 1024 (2 ^ 10)
  rw [← cntPow2_eq 10 1024 (by decide), cnt_1024_2048, pi_1024] at h; exact h
private lemma pi_3072 : Nat.count Nat.Prime 3072 = 439 := by
  have h := count_add_Ico 2048 (2 ^ 10)
  rw [← cntPow2_eq 10 2048 (by decide), cnt_2048_3072, pi_2048] at h; exact h
private lemma pi_4096 : Nat.count Nat.Prime 4096 = 564 := by
  have h := count_add_Ico 3072 (2 ^ 10)
  rw [← cntPow2_eq 10 3072 (by decide), cnt_3072_4096, pi_3072] at h; exact h
private lemma pi_6144 : Nat.count Nat.Prime 6144 = 801 := by
  have h := count_add_Ico 4096 (2 ^ 11)
  rw [← cntPow2_eq 11 4096 (by decide), cnt_4096_6144, pi_4096] at h; exact h
private lemma pi_8192 : Nat.count Nat.Prime 8192 = 1028 := by
  have h := count_add_Ico 6144 (2 ^ 11)
  rw [← cntPow2_eq 11 6144 (by decide), cnt_6144_8192, pi_6144] at h; exact h
private lemma pi_10240 : Nat.count Nat.Prime 10240 = 1254 := by
  have h := count_add_Ico 8192 (2 ^ 11)
  rw [← cntPow2_eq 11 8192 (by decide), cnt_8192_10240, pi_8192] at h; exact h

private lemma index_ge_of_prime_ge {n K C : ℕ} (hn : 1 ≤ n)
    (hge : K ≤ OMA.S_oeis_a083144.nthPrime n) (hcnt : Nat.count Nat.Prime K = C) :
    C + 1 ≤ n := by
  have hmono := Nat.count_monotone Nat.Prime hge
  rw [hcnt, OMA.S_oeis_a083144.nthPrime, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hmono
  omega

private theorem hasPalMul_mid {n : ℕ} (hn : 96 ≤ n)
    (hp_lo : 500 ≤ OMA.S_oeis_a083144.nthPrime n)
    (hp_hi : OMA.S_oeis_a083144.nthPrime n < 25000) :
    HasPalMul n (OMA.S_oeis_a083144.nthPrime n) := by
  let p := OMA.S_oeis_a083144.nthPrime n
  have hp_prime : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  by_cases h1 : p < 1024
  · apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
    have hk : 11 ≤ (n / 2 - 1) / (2 * 2) := by omega
    by_cases h1k : p < 1000
    · rw [min_eq_right (by omega : p / 10 ^ 1 ≤ 10 ^ 2)]
      have hmul := Nat.mul_le_mul_right (p / 10 ^ 1 - 1) hk; omega
    · rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]
      have hmul := Nat.mul_le_mul_right (10 ^ 2 - 1) hk; omega
  · by_cases h2 : p < 2048
    · have := index_ge_of_prime_ge (by omega) (by omega : 1024 ≤ p) pi_1024
      apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
      rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]; omega
    · by_cases h3 : p < 3072
      · have := index_ge_of_prime_ge (by omega) (by omega : 2048 ≤ p) pi_2048
        apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
        rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]; omega
      · by_cases h4 : p < 4096
        · have := index_ge_of_prime_ge (by omega) (by omega : 3072 ≤ p) pi_3072
          apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
          rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]; omega
        · by_cases h5 : p < 6144
          · have := index_ge_of_prime_ge (by omega) (by omega : 4096 ≤ p) pi_4096
            apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
            rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]; omega
          · by_cases h6 : p < 8192
            · have := index_ge_of_prime_ge (by omega) (by omega : 6144 ≤ p) pi_6144
              apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
              rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]; omega
            · by_cases h7 : p < 10240
              · have := index_ge_of_prime_ge (by omega) (by omega : 8192 ≤ p) pi_8192
                apply hasPalMul_of_blocks (B := 2) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
                rw [min_eq_left (by omega : 10 ^ 2 ≤ p / 10 ^ 1)]; omega
              · have := index_ge_of_prime_ge (by omega) (by omega : 10240 ≤ p) pi_10240
                apply hasPalMul_of_blocks (B := 3) hp_prime (by omega) (by decide) (by omega) (le_min (by decide) (by omega))
                have hk : 104 ≤ (n / 2 - 1) / (2 * 3) := by omega
                rw [min_eq_right (by omega : p / 10 ^ 2 ≤ 10 ^ 3)]
                have hmul := Nat.mul_le_mul_right (p / 10 ^ 2 - 1) hk; omega

/-! ### Part 5: Explicit small cases `1 ≤ n ≤ 95` (`p < 500`) -/
-- Shortening note: added `dig4`; rewrote `hasPalMul_four_pair` (statement now takes the four-digit
-- witness `w` with low digits `dig4 w`; proof uses `hasPalMul_of_list`), `checkWitnesses88` (checks the
-- same residue in the `dig4` form), `checkWitnesses88_ok` (`decide +kernel`) and `hasPalMul_small`;
-- rewrote the proofs of `primes95_eq_filter`, `primes95_len` (`decide` replaced by `decide +kernel`),
-- `nthPrime_eq_primes95` and `hasPalMul_all` (sortedness / `Nodup` of `primes95` now derived from
-- `primes95_eq_filter` instead of `decide`).

private def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (b * powMod b e m) % m

private lemma powMod_eq (b e m : ℕ) (_hm : 0 < m) : powMod b e m = b ^ e % m := by
  induction e with
  | zero => simp [powMod]
  | succ k ih =>
    simp only [powMod, ih, pow_succ']
    exact (Nat.mul_mod_mod b (b ^ k) m).trans rfl

private def primes95 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
   197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]

private def witnesses88 : List ℕ :=
  [1015, 1048, 1031, 1002, 1101, 1066, 1026, 1036, 1017, 1206, 1078, 1016, 1062, 1000, 1159, 1070,
   1100, 1132, 1001, 1005, 1007, 1074, 1300, 1142, 1260, 9500, 1040, 1019, 1082, 1243, 1007, 1033,
   1134, 1180, 1043, 1220, 1080, 1260, 1067, 1026, 1095, 1259, 1130, 1070, 1466, 1168, 1790, 1188,
   1222, 1799, 1112, 1120, 6049, 1263, 3207, 1209, 1341, 3007, 1417, 1259, 1181, 1246, 1387, 1290,
   1398, 1026, 1053, 1036, 1060, 1006, 1750, 1073, 1971, 1017, 1999, 1254, 1406, 1294, 1368, 1290,
   1650, 1238, 1359, 1189, 1184, 1026, 1020, 1493]

set_option maxRecDepth 2000 in
private lemma primes95_eq_filter : primes95 = (List.range 500).filter isPFast := by decide +kernel

private lemma primes95_len : primes95.length = 95 := by decide +kernel

private lemma nthPrime_eq_primes95 {n : ℕ} (hn1 : 1 ≤ n) (hn95 : n ≤ 95) :
    OMA.S_oeis_a083144.nthPrime n = primes95[n - 1]'(by rw [primes95_len]; omega) := by
  have hlen : primes95.length = 95 := primes95_len
  have hsort : primes95.Pairwise (· < ·) := primes95_eq_filter ▸ List.pairwise_lt_range.filter _
  let q := primes95[n - 1]'(by omega)
  have hq_mem : q ∈ (List.range 500).filter isPFast := by rw [← primes95_eq_filter]; exact List.getElem_mem _
  have hq_lt : q < 500 := List.mem_range.mp (List.mem_filter.mp hq_mem).1
  have hq_prime : q.Prime := (isPFast_iff (by omega)).mp (List.mem_filter.mp hq_mem).2
  have hcnt : Nat.count Nat.Prime q = n - 1 := by
    rw [Nat.count_eq_card_filter_range]
    have hEq : (Finset.range q).filter Nat.Prime = (primes95.take (n - 1)).toFinset := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hxq, hxp⟩
        have hx_mem : x ∈ primes95 := by
          rw [primes95_eq_filter]
          exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), (isPFast_iff (by omega)).mpr hxp⟩
        rcases List.mem_iff_getElem.mp hx_mem with ⟨i, hi, rfl⟩
        have hilt : i < n - 1 := by
          by_contra hge
          rcases lt_or_eq_of_le (show n - 1 ≤ i by omega) with hlt | rfl
          · have := (List.pairwise_iff_getElem.mp hsort) (n - 1) i (by omega) hi hlt; omega
          · omega
        exact List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩
      · intro hx
        rcases List.mem_take_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        have hilt : i < n - 1 := by omega
        have hlt_q : primes95[i]'(by omega) < q :=
          (List.pairwise_iff_getElem.mp hsort) i (n - 1) (by omega) (by omega) hilt
        have hm : primes95[i]'(by omega) ∈ (List.range 500).filter isPFast := by
          rw [← primes95_eq_filter]; exact List.getElem_mem _
        exact ⟨hlt_q, (isPFast_iff (by omega)).mp (List.mem_filter.mp hm).2⟩
    have hnodup : (primes95.take (n - 1)).Nodup := (hsort.imp ne_of_lt).take
    rw [hEq, List.toFinset_card_of_nodup hnodup, List.length_take]; omega
  rw [OMA.S_oeis_a083144.nthPrime]
  conv_lhs => rw [← hcnt]
  exact Nat.nth_count hq_prime

/-- The big-endian digits of a four-digit number. -/
private def dig4 (w : ℕ) : List ℕ := [w / 1000, w / 100 % 10, w / 10 % 10, w % 10]

private lemma hasPalMul_four_pair {n p w : ℕ} (hn : 8 ≤ n) (hw : 1000 ≤ w ∧ w < 10000) (hp : 0 < p)
    (hmod : (Nat.ofDigits 10 (dig4 w) + powMod 10 (n - 4) p * w) % p = 0) :
    HasPalMul n p := by
  have hr : Nat.ofDigits 10 [w % 10, w / 10 % 10, w / 100 % 10, w / 1000] = w := by
    simp [Nat.ofDigits]; omega
  refine hasPalMul_of_list
    (l := dig4 w ++ (List.replicate (n - 8) 0 ++ [w % 10, w / 10 % 10, w / 100 % 10, w / 1000]))
    ⟨by simp [dig4]; omega, by simp [dig4], ?_⟩ (by simp [dig4]; omega) (Nat.modEq_zero_iff_dvd.mp ?_)
  · intro x hx; simp [dig4, List.mem_replicate] at hx; omega
  · rw [Nat.ofDigits_append, Nat.ofDigits_append, hr, Nat.ofDigits_replicate_zero, zero_add,
      List.length_replicate, ← mul_assoc, ← pow_add, show (dig4 w).length + (n - 8) = n - 4 by
        simp [dig4]; omega]
    have := ((Nat.mod_modEq (10 ^ (n - 4)) p).mul_right w).add_left (Nat.ofDigits 10 (dig4 w))
    rw [← powMod_eq 10 _ p hp] at this
    exact this.symm.trans hmod

private def checkWitnesses88 : Bool :=
  (List.range 88).all fun idx =>
    let n := idx + 8
    let p := primes95.getD (idx + 7) 1
    let w := witnesses88.getD idx 0
    decide (1000 ≤ w ∧ w < 10000) &&
    decide ((Nat.ofDigits 10 (dig4 w) + powMod 10 (n - 4) p * w) % p = 0)

private lemma checkWitnesses88_ok : checkWitnesses88 = true := by decide +kernel

private theorem hasPalMul_small {n : ℕ} (hn1 : 1 ≤ n) (hn95 : n ≤ 95) :
    HasPalMul n (OMA.S_oeis_a083144.nthPrime n) := by
  have hp_eq := nthPrime_eq_primes95 hn1 hn95
  by_cases hn8 : n < 8
  · rw [hp_eq]; clear hp_eq; interval_cases n
    · exact ⟨2, by decide +kernel, by decide +kernel, by decide +kernel +revert⟩
    · exact ⟨33, by decide +kernel, by decide +kernel, by decide +kernel +revert⟩
    · exact ⟨505, by decide +kernel, by decide +kernel, by decide +kernel +revert⟩
    · exact ⟨1001, by decide +kernel, by decide +kernel, by decide +kernel +revert⟩
    · exact ⟨10901, by decide +kernel, by decide +kernel, by decide +kernel +revert⟩
    · exact ⟨101101, by decide +kernel, by decide +kernel, by decide +kernel +revert⟩
    · exact ⟨1009001, by decide +kernel, by decide +kernel, by decide +kernel +revert⟩
  · have hcheck := checkWitnesses88_ok
    unfold checkWitnesses88 at hcheck
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    let idx := n - 8
    have hidx : idx < 88 := by omega
    obtain ⟨hw, hmod⟩ := hcheck idx hidx
    have hn_eq : idx + 8 = n := by omega
    have hget : primes95.getD (idx + 7) 1 = OMA.S_oeis_a083144.nthPrime n := by
      rw [hp_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [primes95_len]; omega)]
      simp only [Option.getD_some]; congr 1; omega
    rw [hn_eq, hget] at hmod
    exact hasPalMul_four_pair (by omega) hw
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)).pos hmod

private theorem hasPalMul_all (n : ℕ) (hn : 0 < n) :
    HasPalMul n (OMA.S_oeis_a083144.nthPrime n) := by
  by_cases hsmall : n ≤ 95
  · exact hasPalMul_small hn hsmall
  · have hp500 : 500 ≤ OMA.S_oeis_a083144.nthPrime n := by
      by_contra hlt
      have hp_prime : (OMA.S_oeis_a083144.nthPrime n).Prime :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
      have hcnt : Nat.count Nat.Prime (OMA.S_oeis_a083144.nthPrime n + 1) ≤ Nat.count Nat.Prime 500 :=
        Nat.count_monotone Nat.Prime (by omega)
      rw [Nat.count_succ, if_pos hp_prime, OMA.S_oeis_a083144.nthPrime,
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hcnt
      have h500 : Nat.count Nat.Prime 500 = 95 := by
        rw [Nat.count_eq_card_filter_range]
        have hEq : (Finset.range 500).filter Nat.Prime = primes95.toFinset := by
          ext x; simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, primes95_eq_filter,
            List.mem_filter, List.mem_range]
          constructor
          · rintro ⟨hx, hp⟩; exact ⟨hx, (isPFast_iff (by omega)).mpr hp⟩
          · rintro ⟨hx, hf⟩; exact ⟨hx, (isPFast_iff (by omega)).mp hf⟩
        rw [hEq, List.toFinset_card_of_nodup ((primes95_eq_filter ▸ List.pairwise_lt_range.filter _ :
          primes95.Pairwise (· < ·)).imp ne_of_lt), primes95_len]
      omega
    by_cases hmid : OMA.S_oeis_a083144.nthPrime n < 25000
    · exact hasPalMul_mid (by omega) hp500 hmid
    · exact hasPalMul_large hn (by omega)

end OMA.P_oeis_a083144

theorem OMA.solution : type_of% @OMA.S_oeis_a083144.main := by
  intro n hn
  obtain ⟨m, hlen, hpal, k, hm⟩ := OMA.P_oeis_a083144.hasPalMul_all n hn
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.digits_zero, List.length_nil] at hlen; omega
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp at hm; omega
    · exact hpos
  let S : Set ℕ := {k' : ℕ | 0 < k' ∧ (Nat.digits 10 (k' * OMA.S_oeis_a083144.nthPrime n)).length = n ∧
    (Nat.digits 10 (k' * OMA.S_oeis_a083144.nthPrime n)).Palindrome}
  have hmem : k ∈ S := ⟨hk_pos, by rwa [mul_comm, ← hm], by rwa [mul_comm, ← hm]⟩
  exact (Nat.sInf_mem ⟨k, hmem⟩).1
