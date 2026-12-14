import OMAStatements.S_oeis_a235146
import Mathlib

/-!
Counterexample to Antti Karttunen's 2014 directional conjecture in OEIS A235146.
The first positive integer of preperiod 9 is 133819379. Its binary reversal
108969215 is smaller. The forward orbit reaches 547421875, a fixed point,
at step 9. An inverse search certifies that every smaller input has preperiod
at most 8, using the prime-factor recurrence described in OEIS A235145.
Reversing a binary word preserves divisibility by three. In a nontrivial
inverse step its odd cofactor is therefore at least five, so the next
prime factor has at least two fewer binary digits.

Source: https://oeis.org/A235146
Prime-factor recurrence: https://oeis.org/A235145
Credit:
-/


namespace A235146Bridge
open OMA.S_oeis_a235146

def Base (p : ℕ) : Prop :=
  p = 2 ∨ (revbits p).Prime ∧ revbits p ≠ 2 ∧ revbits (revbits p) = p

def Good : ℕ → ℕ → Prop
  | 0, p => Base p
  | h+1, p => Base p ∨ ∀ q ∈ (revbits p).primeFactors, Good h q

instance (p : ℕ) : Decidable (Base p) := by unfold Base; infer_instance

instance goodDecidable : (h p : ℕ) → Decidable (Good h p)
  | 0, p => inferInstanceAs (Decidable (Base p))
  | h+1, p => by
    letI (q : ℕ) : Decidable (Good h q) := goodDecidable h q
    change Decidable (Base p ∨ ∀ q ∈ (revbits p).primeFactors, Good h q)
    infer_instance

theorem reversal_involutive {n : ℕ} (hn : Odd n) : revbits (revbits n) = n := by
  have hn' := Nat.odd_iff.mp hn
  have he : Nat.digits 2 n = 1 :: Nat.digits 2 (n/2) := by
    rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < n), hn']
  have rebuild : Nat.digits 2 (revbits n) = (Nat.digits 2 n).reverse := by
    unfold revbits
    apply Nat.digits_ofDigits 2 (by decide)
    · intro a ha
      exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp ha)
    · rw [he]
      simp
  unfold revbits
  change Nat.ofDigits 2 (Nat.digits 2 (revbits n)).reverse = n
  rw [rebuild, List.reverse_reverse, Nat.ofDigits_digits]

theorem base_of_rev_prime {p : ℕ} (hp : p.Prime) (hr : (revbits p).Prime) : Base p := by
  by_cases he : p = 2
  · exact Or.inl he
  have hrev := reversal_involutive (hp.odd_of_ne_two he)
  refine Or.inr ⟨hr, ?_, hrev⟩
  intro h
  rw [h] at hrev
  have h2 : revbits 2 = 1 := by decide +kernel
  rw [h2] at hrev
  exact hp.one_lt.ne hrev

theorem map_prime {p : ℕ} (hp : p.Prime) :
    A235027 p = if p = 2 then 2 else revbits p := by
  simp [A235027, hp.ne_zero, hp.primeFactors, hp.factorization_self]

theorem map_mul (a b : ℕ) : A235027 (a*b) = A235027 a * A235027 b := by
  by_cases ha : a = 0
  · simp [ha, A235027]
  by_cases hb : b = 0
  · simp [hb, A235027]
  simp only [A235027, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
  rw [← Nat.prod_factorization_eq_prod_primeFactors, ← Nat.prod_factorization_eq_prod_primeFactors,
    ← Nat.prod_factorization_eq_prod_primeFactors, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (by simp) (by intros; apply pow_add)

def hom : ℕ →* ℕ where
  toFun := A235027
  map_one' := by simp [A235027]
  map_mul' := map_mul

def iterHom : ℕ → (ℕ →* ℕ)
  | 0 => MonoidHom.id ℕ
  | h+1 => hom.comp (iterHom h)

theorem iterHom_apply (h k : ℕ) : iterHom h k = A235027^[h] k := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change A235027 (iterHom h k) = _
    rw [ih, Function.iterate_succ_apply']

/-- A common period of two for all prime factors gives the same period
for their product, including arbitrary prime powers. -/
theorem combine (h k : ℕ)
    (hk : ∀ p ∈ k.primeFactors, A235027^[h+2] p = A235027^[h] p) :
    A235027^[h+2] k = A235027^[h] k := by
  by_cases h0 : k = 0
  · subst k
    have hz (j : ℕ) : A235027^[j] 0 = 0 :=
      Function.IsFixedPt.iterate (f := A235027) (x := 0) (by rfl) j
    simp only [hz]
  rw [← iterHom_apply, ← iterHom_apply]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization h0]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization h0]
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [map_pow, map_pow, iterHom_apply, iterHom_apply, hk p hp]

theorem base_period {p : ℕ} (hp : p.Prime) (hb : Base p) : A235027^[2] p = p := by
  change A235027 (A235027 p) = p
  rcases hb with rfl | ⟨hr, hn, hi⟩
  · rw [map_prime Nat.prime_two]
    simp [map_prime Nat.prime_two]
  · by_cases h : p = 2
    · subst p
      simp [map_prime Nat.prime_two]
    · rw [map_prime hp, if_neg h, map_prime hr, if_neg hn, hi]

theorem period_of_good (h : ℕ) : ∀ k : ℕ, (∀ p ∈ k.primeFactors, Good h p) →
    A235027^[h+2] k = A235027^[h] k := by
  induction h with
  | zero =>
    intro k hk
    apply combine
    intro p hp
    exact base_period (Nat.prime_of_mem_primeFactors hp) (hk p hp)
  | succ h ih =>
    intro k hk
    apply combine
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    rcases hk p hp with hb | hg
    · rw [Function.iterate_add_apply]
      rw [base_period hprime hb]
    · by_cases he : p = 2
      · rw [Function.iterate_add_apply, base_period hprime (Or.inl he)]
      · have hh := ih (revbits p) hg
        rw [show h+1+2 = (h+2)+1 by omega, Function.iterate_succ_apply A235027 (h+2),
          Function.iterate_succ_apply A235027 h, map_prime hprime, if_neg he]
        exact hh

theorem preperiod_le (h k : ℕ) (hk : ∀ p ∈ k.primeFactors, Good h p) :
    A235145 k ≤ h := by
  apply Nat.sInf_le
  exact ⟨2, by decide, period_of_good h k hk⟩

theorem revbits_odd {n : ℕ} (hn : n ≠ 0) : Odd (revbits n) := by
  let L := Nat.digits 2 n
  have hL : L ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  have hlast : L.getLast hL = 1 := by
    have hnz := Nat.getLast_digit_ne_zero 2 hn
    have hlt := Nat.digits_lt_base (by decide : 1 < 2) (L.getLast_mem (h := hL))
    change L.getLast hL ≠ 0 at hnz
    omega
  have he : L.reverse = 1 :: L.dropLast.reverse := by
    calc
      L.reverse = (L.dropLast ++ [L.getLast hL]).reverse :=
        congrArg List.reverse (List.dropLast_append_getLast hL).symm
      _ = 1 :: L.dropLast.reverse := by simp [hlast]
  change Odd (Nat.ofDigits 2 L.reverse)
  rw [he, Nat.ofDigits_cons]
  exact ⟨Nat.ofDigits 2 L.dropLast.reverse, by omega⟩

theorem revbits_lt_twice {n : ℕ} (hn : n ≠ 0) : revbits n < 2 * n := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 2) (l := (Nat.digits 2 n).reverse)
      (by decide) (fun _ hx => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx))
  rw [List.length_reverse] at h
  exact h.trans_le (Nat.base_pow_length_digits_le' 0 n hn)

theorem bad_child {h p : ℕ} (hp : p.Prime) (hb : ¬ Good (h+1) p) :
    ∃ q ∈ (revbits p).primeFactors, q.Prime ∧ Odd q ∧ q < p ∧ ¬ Good h q := by
  have hnbase : ¬ Base p := fun h => hb (Or.inl h)
  have hnprime : ¬ (revbits p).Prime := hnbase ∘ base_of_rev_prime hp
  have trouble : ¬ ∀ q ∈ (revbits p).primeFactors, Good h q := fun h => hb (Or.inr h)
  push Not at trouble
  obtain ⟨q, hq, hbad⟩ := trouble
  have hprim := Nat.prime_of_mem_primeFactors hq
  obtain ⟨t, ht⟩ := Nat.dvd_of_mem_primeFactors hq
  have hod := revbits_odd hp.ne_zero
  have ht2 : 2 ≤ t := by
    by_contra! h
    interval_cases t <;> simp_all
  have hlt : q < p := by
    have hle := Nat.mul_le_mul_left q ht2
    have hrev := revbits_lt_twice hp.ne_zero
    omega
  refine ⟨q, hq, hprim, hprim.odd_of_ne_two ?_, hlt, hbad⟩
  rintro rfl
  obtain ⟨j,hj⟩ := hod
  omega

theorem bad_factor {h k : ℕ} (hk : h < A235145 k) :
    ∃ p ∈ k.primeFactors, p.Prime ∧ p ≤ k ∧ ¬ Good h p := by
  by_contra! hn
  apply (not_le_of_gt hk)
  apply preperiod_le
  intro p hp
  exact hn p hp (Nat.prime_of_mem_primeFactors hp)
    (Nat.le_of_mem_primeFactors hp)

theorem revbits_bound {n k : ℕ} (h : n < 2^k) : revbits n < 2^k := by
  have hl := (Nat.digits_length_le_iff (by decide : 1 < 2) n).2 h
  have hlt := Nat.ofDigits_lt_base_pow_length (b := 2) (l := (Nat.digits 2 n).reverse)
    (by decide) (fun _ hx => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx))
  rw [List.length_reverse] at hlt
  exact hlt.trans_le (Nat.pow_le_pow_right (by decide) hl)

end A235146Bridge

namespace A235146Fast
open OMA.S_oeis_a235146

/-- Low w bits in reverse order, including any leading zero padding. -/
def fixed : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, n => n % 2 * 2^w + fixed w (n/2)

-- Entry i is the eight-bit reversal of i, stored in bits 8i through 8i+7.
def byteTable : ℕ := 0xff7fbf3fdf5f9f1fef6faf2fcf4f8f0ff777b737d7579717e767a727c7478707fb7bbb3bdb5b9b1beb6bab2bcb4b8b0bf373b333d3539313e363a323c3438303fd7dbd3ddd5d9d1ded6dad2dcd4d8d0df575b535d5559515e565a525c5458505f979b939d9599919e969a929c9498909f171b131d1519111e161a121c1418101fe7ebe3ede5e9e1eee6eae2ece4e8e0ef676b636d6569616e666a626c6468606fa7aba3ada5a9a1aea6aaa2aca4a8a0af272b232d2529212e262a222c2428202fc7cbc3cdc5c9c1cec6cac2ccc4c8c0cf474b434d4549414e464a424c4448404f878b838d8589818e868a828c8488808f070b030d0509010e060a020c0408000

def byte (n : ℕ) : ℕ := (byteTable >>> (8 * (n % 256))) % 256

def word (n : ℕ) : ℕ :=
  byte n * 16777216 + byte (n / 256) * 65536 +
    byte (n / 65536) * 256 + byte (n / 16777216)

def reverse (n : ℕ) : ℕ := word n >>> (31 - n.log2)

private theorem fixed_mod (w n : ℕ) : fixed w (n % 2^w) = fixed w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    simp only [fixed, pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, ih]

private theorem byte_eq (n : ℕ) : byte n = fixed 8 n := by
  have table_ok : ∀ i : Fin 256, byte i.val = fixed 8 i.val := by decide +kernel
  have he := table_ok ⟨n % 256, Nat.mod_lt _ (by decide)⟩
  simpa only [byte, Nat.mod_mod, show (256 : ℕ) = 2^8 by decide, fixed_mod] using he

private theorem fixed_add (a b n : ℕ) :
    fixed (a+b) n = fixed a n * 2^b + fixed b (n / 2^a) := by
  induction a generalizing n with
  | zero => simp [fixed]
  | succ a ih =>
    rw [Nat.succ_add, fixed, ih, fixed, Nat.div_div_eq_div_mul, pow_add]
    rw [pow_succ' 2 a]
    ring

private theorem word_eq (n : ℕ) : word n = fixed 32 n := by
  unfold word
  simp only [byte_eq]
  rw [show 32 = 8 + 24 by decide, fixed_add 8 24,
      show 24 = 8 + 16 by decide, fixed_add 8 16,
      show 16 = 8 + 8 by decide, fixed_add 8 8]
  norm_num [Nat.div_div_eq_div_mul]
  omega

private theorem fixed_digits (l : List ℕ) (hl : ∀ a ∈ l, a < 2) :
    fixed l.length (Nat.ofDigits 2 l) = Nat.ofDigits 2 l.reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := hl a (by simp)
    have htail : ∀ b ∈ l, b < 2 := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    rw [List.length_cons, fixed, Nat.ofDigits_cons, List.reverse_cons,
      Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_reverse]
    rw [show (a + 2 * Nat.ofDigits 2 l) % 2 = a by omega,
        show (a + 2 * Nat.ofDigits 2 l) / 2 = Nat.ofDigits 2 l by omega, ih htail]
    ring

private theorem fixed_zero (w : ℕ) : fixed w 0 = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [fixed, ih]

theorem reverse_eq {n : ℕ} (h : n < 2^27) : reverse n = revbits n := by
  by_cases h0 : n = 0
  · subst n; decide +kernel
  let L := (Nat.digits 2 n).length
  have hL : L ≤ 27 := (Nat.digits_length_le_iff (by decide : 1 < 2) n).2 h
  have he : fixed L n = revbits n := by
    have t := fixed_digits (Nat.digits 2 n) (fun _ ha => Nat.digits_lt_base (by decide) ha)
    simpa only [L, revbits, Nat.ofDigits_digits] using t
  have hp : n / 2^L = 0 := Nat.div_eq_of_lt (Nat.lt_base_pow_length_digits (b := 2) (m := n) (by decide))
  have hshift : 32 - L = 31 - n.log2 := by
    dsimp [L]
    rw [Nat.length_digits 2 n (by decide) h0, Nat.log2_eq_log_two]
    omega
  unfold reverse
  rw [word_eq, show 32 = L + (32-L) by omega, fixed_add, hp, fixed_zero, add_zero,
      hshift, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity), he]

end A235146Fast

open OMA.S_oeis_a235146
open Function

namespace A235146Counterexample

private theorem map_mul (m n : ℕ) : A235027 (m*n) = A235027 m * A235027 n := by
  by_cases hm : m=0
  · simp [hm, A235027]
  by_cases hn : n=0
  · simp [hn, A235027]
  simp only [A235027, if_neg hm, if_neg hn, if_neg (mul_ne_zero hm hn)]
  change (m*n).factorization.prod _ = m.factorization.prod _ * n.factorization.prod _
  rw [Nat.factorization_mul hm hn, Finsupp.prod_add_index' (by simp) (by intros; exact pow_add ..)]

private theorem prime_map {p : ℕ} (h : p.Prime) (hn : p≠2) : A235027 p = revbits p := by
  simp [A235027, h.ne_zero, h.primeFactors, h.factorization, hn]

private theorem prime_5 : A235027 5 = 5 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_7 : A235027 7 = 7 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_11 : A235027 11 = 13 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_13 : A235027 13 = 11 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_19 : A235027 19 = 25 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_89 : A235027 89 = 77 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_379 : A235027 379 = 445 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_4231 : A235027 4231 = 7201 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_25253 : A235027 25253 = 21155 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_80239 : A235027 80239 = 126265 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_671467 : A235027 671467 = 882629 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_3823411 : A235027 3823411 = 3357335 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_21793843 : A235027 21793843 = 26763877 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem prime_133819379 : A235027 133819379 = 108969215 := by
  rw [prime_map (by norm_num) (by decide)]
  decide

private theorem step_0 : A235027 133819379 = 108969215 := by
  exact prime_133819379

private theorem step_1 : A235027 108969215 = 133819385 := by
  change A235027 (5*21793843) = _
  simp only [map_mul, prime_5, prime_21793843]

private theorem step_2 : A235027 133819385 = 117506725 := by
  change A235027 (5*7*3823411) = _
  simp only [map_mul, prime_5, prime_7, prime_3823411]

private theorem step_3 : A235027 117506725 = 154460075 := by
  change A235027 (5*5*7*671467) = _
  simp only [map_mul, prime_5, prime_7, prime_671467]

private theorem step_4 : A235027 154460075 = 287252875 := by
  change A235027 (5*5*7*11*80239) = _
  simp only [map_mul, prime_5, prime_7, prime_11, prime_80239]

private theorem step_5 : A235027 287252875 = 203616875 := by
  change A235027 (5*5*5*7*13*25253) = _
  simp only [map_mul, prime_5, prime_7, prime_13, prime_25253]

private theorem step_6 : A235027 203616875 = 409556875 := by
  change A235027 (5*5*5*5*7*11*4231) = _
  simp only [map_mul, prime_5, prime_7, prime_11, prime_4231]

private theorem step_7 : A235027 409556875 = 535390625 := by
  change A235027 (5*5*5*5*7*13*19*379) = _
  simp only [map_mul, prime_5, prime_7, prime_13, prime_19, prime_379]

private theorem step_8 : A235027 535390625 = 547421875 := by
  change A235027 (5*5*5*5*5*5*5*7*11*89) = _
  simp only [map_mul, prime_5, prime_7, prime_11, prime_89]

private theorem step_9 : A235027 547421875 = 547421875 := by
  change A235027 (5*5*5*5*5*5*5*7*7*11*13) = _
  simp only [map_mul, prime_5, prime_7, prime_11, prime_13]

private theorem repeated_eq_fixed {α : Type*} (f : α → α) (x y : α) (M j m : ℕ)
    (hm : 0 < m) (hM : f^[M] x = y) (hy : f y = y)
    (hrepeat : f^[j+m] x = f^[j] x) : f^[j] x = y := by
  have hp : f^[m] (f^[j] x) = f^[j] x := by
    rw [← iterate_add_apply, Nat.add_comm]; exact hrepeat
  have H : f^[j+m*M] x = f^[j] x := by
    rw [Nat.add_comm, iterate_add_apply, iterate_mul, iterate_fixed hp]
  rw [← H]
  have le : M ≤ j+m*M := by nlinarith
  rw [show j+m*M = (j+m*M-M)+M by omega, iterate_add_apply, hM, iterate_fixed hy]

theorem preperiod : A235145 133819379 = 9 := by
  have v0 : A235027^[0] 133819379 = 133819379 := rfl
  have v1 : A235027^[1] 133819379 = 108969215 := by
    rw [show 1 = 0+1 by rfl, iterate_succ_apply', v0, step_0]
  have v2 : A235027^[2] 133819379 = 133819385 := by
    rw [show 2 = 1+1 by rfl, iterate_succ_apply', v1, step_1]
  have v3 : A235027^[3] 133819379 = 117506725 := by
    rw [show 3 = 2+1 by rfl, iterate_succ_apply', v2, step_2]
  have v4 : A235027^[4] 133819379 = 154460075 := by
    rw [show 4 = 3+1 by rfl, iterate_succ_apply', v3, step_3]
  have v5 : A235027^[5] 133819379 = 287252875 := by
    rw [show 5 = 4+1 by rfl, iterate_succ_apply', v4, step_4]
  have v6 : A235027^[6] 133819379 = 203616875 := by
    rw [show 6 = 5+1 by rfl, iterate_succ_apply', v5, step_5]
  have v7 : A235027^[7] 133819379 = 409556875 := by
    rw [show 7 = 6+1 by rfl, iterate_succ_apply', v6, step_6]
  have v8 : A235027^[8] 133819379 = 535390625 := by
    rw [show 8 = 7+1 by rfl, iterate_succ_apply', v7, step_7]
  have v9 : A235027^[9] 133819379 = 547421875 := by
    rw [show 9 = 8+1 by rfl, iterate_succ_apply', v8, step_8]
  let S := {j : ℕ | ∃ m : ℕ, 1 ≤ m ∧ A235027^[j+m] 133819379 = A235027^[j] 133819379}
  change sInf S = 9
  have member : 9 ∈ S := by
    refine ⟨1,by decide,?_⟩
    rw [iterate_succ_apply',v9,step_9]
  apply le_antisymm (Nat.sInf_le member)
  obtain ⟨m,hm,hr⟩ := Nat.sInf_mem (s := S) ⟨9,member⟩
  let j := sInf S
  change 9 ≤ j
  have H := repeated_eq_fixed A235027 133819379 547421875 9 j m hm v9 step_9 hr
  by_contra! h
  interval_cases j <;> omega

theorem reversal : revbits 133819379 = 108969215 := by decide

theorem prime : Nat.Prime 133819379 := by norm_num

theorem reversed_composite : ¬ Nat.Prime (revbits 133819379) := by
  rw [reversal]; norm_num

theorem run_reversal : A056539 133819379 = 108969215 := by decide

theorem comparison : A056539 133819379 < 133819379 := by decide

theorem disproof_of_minimality
    (h : ∀ k : ℕ, k < 133819379 → A235145 k ≠ 9) :
    ¬ (type_of% @OMA.S_oeis_a235146.main) := by
  intro claim
  have least : IsLeast {k : ℕ | A235145 k=9} 133819379 := by
    refine ⟨preperiod,?_⟩
    intro k hk
    by_contra! small
    exact h k small hk
  exact (Nat.not_lt_of_ge comparison.le) (claim 9 (by decide) 133819379 least).2.2

end A235146Counterexample

/-!
Every prime failing the sufficient preperiod bound generates an inverse
chain. Filtering these chains gives a finite criterion for the disproof.
-/

namespace A235146Chain

open OMA.S_oeis_a235146 A235146Bridge

inductive UpChain : ℕ → ℕ → Prop
  | base {p : ℕ} (hp : p.Prime) (hlo : 19 ≤ p) : UpChain 0 p
  | step {d p q c : ℕ} (hp : p.Prime)
      (hrev : revbits (q*c) = p) (heq : revbits p = q*c)
      (hc : 3 ≤ c) (hod : c % 2 = 1) (prev : UpChain d q) :
      UpChain (d+1) p

theorem of_bad {h p : ℕ} (hp : p.Prime) (hn : ¬ Good h p) : UpChain h p := by
  induction h generalizing p with
  | zero =>
    apply UpChain.base hp
    by_contra! low
    have small : ∀ i : Fin 19, i.val.Prime → Base i.val := by decide
    exact hn (small ⟨p,low⟩ hp)
  | succ h ih =>
    obtain ⟨q,hq,hprime,_,_,hbad⟩ := bad_child hp hn
    obtain ⟨c,hc⟩ := Nat.dvd_of_mem_primeFactors hq
    have hbase : ¬ Base p := fun h => hn (Or.inl h)
    have hpodd : Odd p := hp.odd_of_ne_two (fun e => hbase (Or.inl e))
    have hcodd : Odd c := by
      have hodd := revbits_odd hp.ne_zero
      rw [hc] at hodd
      exact (Nat.odd_mul.mp hodd).2
    have hc1 : c ≠ 1 := by
      intro e
      rw [e,mul_one] at hc
      exact hbase (base_of_rev_prime hp (by simpa only [hc] using hprime))
    refine UpChain.step hp ?_ hc (by have := Nat.odd_iff.mp hcodd; omega)
      (Nat.odd_iff.mp hcodd) (ih hprime hbad)
    rw [← hc]
    exact reversal_involutive hpodd

theorem disproof_of_prime_check
    (check : ∀ p < 133819379, p.Prime → UpChain 8 p → Good 8 p) :
    ¬ (type_of% @OMA.S_oeis_a235146.main) := by
  apply A235146Counterexample.disproof_of_minimality
  intro k hk hvalue
  have bounded : A235145 k ≤ 8 := by
    apply preperiod_le
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpbound := (Nat.le_of_mem_primeFactors hp).trans_lt hk
    by_contra hbad
    exact hbad (check p hpbound hprime (of_bad hprime hbad))
  omega

end A235146Chain

namespace A235146ReverseThree
open OMA.S_oeis_a235146

private theorem reversed_binary_mod_three (l : List ℕ) :
    ((Nat.ofDigits 2 l.reverse : ℕ) : ZMod 3) * 2 =
      2^l.length * ((Nat.ofDigits 2 l : ℕ) : ZMod 3) := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons a l ih =>
    simp only [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_nil, mul_zero, add_zero,
      List.length_reverse, Nat.ofDigits_cons, List.length_cons, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    have hfour : (4 : ZMod 3) = 1 := by decide
    calc
      _ = ((Nat.ofDigits 2 l.reverse : ℕ) : ZMod 3) * 2 + 2^l.length*2*(a : ZMod 3) := by ring
      _ = 2^l.length*((Nat.ofDigits 2 l : ℕ) : ZMod 3) * 1 + 2^l.length*2*(a : ZMod 3) := by rw [ih, mul_one]
      _ = 2^l.length*((Nat.ofDigits 2 l : ℕ) : ZMod 3) * 4 + 2^l.length*2*(a : ZMod 3) := by rw [hfour]
      _ = _ := by ring

/-- Reversal preserves binary alternation up to sign modulo three. -/
theorem three_dvd_revbits_iff (n : ℕ) : 3 ∣ revbits n ↔ 3 ∣ n := by
  have he := reversed_binary_mod_three (Nat.digits 2 n)
  simp only [Nat.ofDigits_digits] at he
  change (revbits n : ZMod 3) * 2 = 2^(Nat.digits 2 n).length * (n : ZMod 3) at he
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  have h₂ : (2 : ZMod 3) ≠ 0 := by decide
  constructor
  · intro h
    rw [h, zero_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ h₂)
  · intro h
    rw [h, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_right h₂

theorem cofactor_ge_five {p q c : ℕ} (hp : p.Prime) (he : revbits p = q*c)
    (hc : 3 ≤ c) (ho : c % 2 = 1) (hq : q.Prime) : 5 ≤ c := by
  by_contra! h
  have hc3 : c = 3 := by omega
  have hd : 3 ∣ revbits p := by rw [he, hc3]; exact dvd_mul_left 3 q
  have hdp := (three_dvd_revbits_iff p).1 hd
  have hp3 : p = 3 := by rcases (Nat.dvd_prime hp).1 hdp with h | h <;> omega
  have hr3 : revbits 3 = 3 := by decide
  have hq2 := hq.two_le
  rw [hp3, hr3, hc3] at he
  omega

end A235146ReverseThree

namespace A235146Enumeration

def smallPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def wheel : ℕ := 2305567963945518424753102147331756070

def possible (p : ℕ) : Bool :=
  if p ≤ 97 then smallPrimes.contains p else p.gcd wheel == 1

theorem possible_of_prime {p : ℕ} (hp : p.Prime) : possible p = true := by
  unfold possible
  split_ifs with h
  · have small : ∀ i : Fin 98, i.val.Prime → smallPrimes.contains i.val = true := by decide +kernel
    exact small ⟨p, by omega⟩ hp
  · apply beq_iff_eq.mpr
    change p.Coprime wheel
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hfact : wheel ∣ (97 : ℕ).factorial := by decide +kernel
    have := hp.dvd_factorial.mp (hd.trans hfact)
    omega

/-- A bounded universal test. Its two halves have logarithmic stack depth. -/
def allBlock (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => test start
  | h+1, start => allBlock test h start && allBlock test h (start+2^h)

theorem of_allBlock {test : ℕ → Bool} {h start : ℕ}
    (hall : allBlock test h start = true) {i : ℕ} (lo : start ≤ i) (hi : i < start+2^h) :
    test i = true := by
  induction h generalizing start with
  | zero =>
    simp only [pow_zero] at hi
    have : start = i := by omega
    simpa only [allBlock, this] using hall
  | succ h ih =>
    simp only [allBlock, Bool.and_eq_true] at hall
    obtain ⟨l,r⟩ := hall
    rw [pow_succ] at hi
    by_cases hleft : i < start + 2^h
    · exact ih l lo hleft
    · exact ih r (by omega) (by omega)

/-- Test precisely the initial segment of length n using binary blocks. -/
def allBefore (test : ℕ → Bool) (n : ℕ) : Bool :=
  allBlock (fun i => i ≥ n || test i) n.log2.succ 0

theorem of_allBefore {test : ℕ → Bool} {n i : ℕ}
    (h : allBefore test n = true) (hi : i < n) : test i = true := by
  have b := of_allBlock (h := n.log2.succ) (start := 0) h (i := i) (by omega)
    (by have x : n < 2^(n.log2.succ) := (Nat.log2_lt (by omega : n ≠ 0)).mp (by omega); omega)
  simpa [show ¬ i ≥ n by omega] using b

/-- After removing r nonlinear prime-factor steps from a 27-bit input,
the next composite reversal has at most 27-2r bits because the cofactor is at least five. -/
def cap (r : ℕ) : ℕ := if r = 0 then 133819378 else (2^(29-2*r)-1)/5

def scan (rev : ℕ → ℕ) (leaf : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, q => leaf q
  | r+1, q =>
    let ceiling := 2^(27-2*r)-1
    let count := (ceiling/q - 3)/2
    allBefore (fun i =>
      let p := rev (q*(2*i+5))
      p > cap r || !possible p || scan rev leaf r p) count

end A235146Enumeration

namespace A235146Numeric
open A235146Enumeration

def candidates : List ℕ := [
  35943373, 36380677, 41743259, 46681757, 49646287, 57967267,
  59061173, 59742157, 61894177, 69850243, 70752949, 71556643,
  73120477, 75820247, 77023123, 78827303, 79235813, 79554467,
  81114577, 81615631, 82376167, 83172119, 86723107, 94993831,
  95266267, 96217817, 98097763, 98895031, 100780417, 105035519,
  106089589, 106265713, 106412539, 106890107, 107373089, 108044297,
  108093329, 109174943, 109306543, 110046863, 111290623, 111729181,
  112771037, 112997099, 113597711, 115547363, 116713699, 118849103,
  119883893, 120412013, 120677399, 123005431, 123099173, 123482719,
  124358657, 124425823, 128488667, 128919187, 133672603]

def leaf (p : ℕ) : Bool := candidates.contains p

def seed (i : ℕ) : Bool :=
  let p := 2*i + 19
  p > cap 8 || !possible p || scan A235146Fast.reverse leaf 8 p

end A235146Numeric

namespace A235146Numeric
open A235146Enumeration A235146Fast

def edge (r q i : ℕ) : Bool :=
  let count := ((2^(27-2*r)-1)/q - 3)/2
  i ≥ count || (let p := reverse (q*(2*i+5))
                p > cap r || !possible p || scan reverse leaf r p)

abbrev seedBlock (h a : ℕ) := allBlock seed h a = true
abbrev edgeBlock (r q h a : ℕ) := allBlock (edge r q) h a = true
abbrev passed (r q : ℕ) := scan reverse leaf r q = true

theorem joinBlocks {f : ℕ → Bool} {h a : ℕ}
    (left : allBlock f h a = true) (right : allBlock f h (a+2^h) = true) :
    allBlock f (h+1) a = true := by
  simp only [allBlock, left, right, Bool.and_self]

theorem fromChild {r q i p : ℕ} (eq : reverse (q*(2*i+5)) = p)
    (child : passed r p) : edgeBlock r q 0 i := by
  change scan reverse leaf r p = true at child
  simp [edgeBlock, allBlock, edge, eq, child]

theorem seedFromChild {i : ℕ} (child : passed 8 (2*i+19)) : seedBlock 0 i := by
  change scan reverse leaf 8 (2*i+19) = true at child
  simp [seedBlock, allBlock, seed, child]

theorem fromEdges {r q h : ℕ}
    (eq : (((2^(27-2*r)-1)/q - 3)/2).log2.succ = h)
    (ok : edgeBlock r q h 0) : passed (r+1) q := by
  subst h
  exact ok

theorem seed_of_blocks (all : seedBlock 10 0) (q : ℕ) (hp : q.Prime)
    (ho : q%2=1) (lo : 19 ≤ q) (hi : q ≤ cap 8) : passed 8 q := by
  have small : q ≤ 1638 := hi
  let i := (q-19)/2
  have hq : 2*i + 19 = q := by dsimp [i]; omega
  have result := of_allBlock (h := 10) (start := 0) (test := seed) all
    (i := i) (by omega) (by dsimp [i]; omega)
  simpa [passed, seed, hq, Nat.not_lt.mpr hi, possible_of_prime hp] using result

end A235146Numeric

namespace A235146Numeric

set_option maxHeartbeats 0 in
private theorem grp0 : edgeBlock 7 19 1 0 ∧ edgeBlock 7 19 0 2 ∧ edgeBlock 6 139 0 0 ∧ edgeBlock 5 719 4 0 := by
  have b0 : edgeBlock 7 19 1 0 := by decide +kernel
  have b1 : edgeBlock 7 19 0 2 := by decide +kernel
  have b2 : edgeBlock 6 139 0 0 := by decide +kernel
  have b3 : edgeBlock 5 719 0 0 := by decide +kernel
  have b4 : edgeBlock 4 4793 3 0 := by decide +kernel
  have b5 : edgeBlock 4 4793 3 8 := by decide +kernel
  have b6 : edgeBlock 4 4793 4 0 := joinBlocks b4 b5
  have b7 : edgeBlock 4 4793 4 16 := by decide +kernel
  have b8 : edgeBlock 4 4793 5 0 := joinBlocks b6 b7
  have b9 : edgeBlock 4 4793 5 32 := by decide +kernel
  have b10 : edgeBlock 4 4793 6 0 := joinBlocks b8 b9
  have b11 : passed 5 4793 := fromEdges (by decide +kernel) b10
  have b12 : edgeBlock 5 719 0 1 := fromChild (p := 4793) (by decide +kernel) b11
  have b13 : edgeBlock 5 719 1 0 := joinBlocks b3 b12
  have b14 : edgeBlock 5 719 1 2 := by decide +kernel
  have b15 : edgeBlock 5 719 2 0 := joinBlocks b13 b14
  have b16 : edgeBlock 5 719 2 4 := by decide +kernel
  have b17 : edgeBlock 5 719 3 0 := joinBlocks b15 b16
  have b18 : edgeBlock 5 719 3 8 := by decide +kernel
  have b19 : edgeBlock 5 719 4 0 := joinBlocks b17 b18
  exact ⟨b0, b1, b2, b19⟩

set_option maxHeartbeats 0 in
private theorem grp1 : edgeBlock 6 139 6 0 ∧ edgeBlock 6 139 6 64 := by
  have b20 : edgeBlock 5 719 4 16 := by decide +kernel
  have b21 : edgeBlock 5 719 5 0 := joinBlocks grp0.2.2.2 b20
  have b22 : edgeBlock 5 719 5 32 := by decide +kernel
  have b23 : edgeBlock 5 719 6 0 := joinBlocks b21 b22
  have b24 : edgeBlock 5 719 6 64 := by decide +kernel
  have b25 : edgeBlock 5 719 7 0 := joinBlocks b23 b24
  have b26 : passed 6 719 := fromEdges (by decide +kernel) b25
  have b27 : edgeBlock 6 139 0 1 := fromChild (p := 719) (by decide +kernel) b26
  have b28 : edgeBlock 6 139 1 0 := joinBlocks grp0.2.2.1 b27
  have b29 : edgeBlock 6 139 1 2 := by decide +kernel
  have b30 : edgeBlock 6 139 2 0 := joinBlocks b28 b29
  have b31 : edgeBlock 6 139 2 4 := by decide +kernel
  have b32 : edgeBlock 6 139 3 0 := joinBlocks b30 b31
  have b33 : edgeBlock 6 139 3 8 := by decide +kernel
  have b34 : edgeBlock 6 139 4 0 := joinBlocks b32 b33
  have b35 : edgeBlock 6 139 4 16 := by decide +kernel
  have b36 : edgeBlock 6 139 5 0 := joinBlocks b34 b35
  have b37 : edgeBlock 6 139 5 32 := by decide +kernel
  have b38 : edgeBlock 6 139 6 0 := joinBlocks b36 b37
  have b39 : edgeBlock 6 139 6 64 := by decide +kernel
  exact ⟨b38, b39⟩

set_option maxHeartbeats 0 in
private theorem grp2 : edgeBlock 7 19 2 0 ∧ edgeBlock 7 19 1 4 ∧ edgeBlock 6 389 2 0 ∧ edgeBlock 6 389 2 4 := by
  have b40 : edgeBlock 6 139 7 0 := joinBlocks grp1.1 grp1.2
  have b41 : passed 7 139 := fromEdges (by decide +kernel) b40
  have b42 : edgeBlock 7 19 0 3 := fromChild (p := 139) (by decide +kernel) b41
  have b43 : edgeBlock 7 19 1 2 := joinBlocks grp0.2.1 b42
  have b44 : edgeBlock 7 19 2 0 := joinBlocks grp0.1 b43
  have b45 : edgeBlock 6 239 3 0 := by decide +kernel
  have b46 : edgeBlock 6 239 3 8 := by decide +kernel
  have b47 : edgeBlock 6 239 4 0 := joinBlocks b45 b46
  have b48 : edgeBlock 6 239 4 16 := by decide +kernel
  have b49 : edgeBlock 6 239 5 0 := joinBlocks b47 b48
  have b50 : edgeBlock 6 239 5 32 := by decide +kernel
  have b51 : edgeBlock 6 239 6 0 := joinBlocks b49 b50
  have b52 : edgeBlock 6 239 6 64 := by decide +kernel
  have b53 : edgeBlock 6 239 7 0 := joinBlocks b51 b52
  have b54 : passed 7 239 := fromEdges (by decide +kernel) b53
  have b55 : edgeBlock 7 19 0 4 := fromChild (p := 239) (by decide +kernel) b54
  have b56 : edgeBlock 7 19 0 5 := by decide +kernel
  have b57 : edgeBlock 7 19 1 4 := joinBlocks b55 b56
  have b58 : edgeBlock 6 389 2 0 := by decide +kernel
  have b59 : edgeBlock 6 389 2 4 := by decide +kernel
  exact ⟨b44, b57, b58, b59⟩

set_option maxHeartbeats 0 in
private theorem grp3 : edgeBlock 7 19 4 0 ∧ edgeBlock 7 19 4 16 := by
  have b60 : edgeBlock 6 389 3 0 := joinBlocks grp2.2.2.1 grp2.2.2.2
  have b61 : edgeBlock 6 389 3 8 := by decide +kernel
  have b62 : edgeBlock 6 389 4 0 := joinBlocks b60 b61
  have b63 : edgeBlock 6 389 4 16 := by decide +kernel
  have b64 : edgeBlock 6 389 5 0 := joinBlocks b62 b63
  have b65 : edgeBlock 6 389 5 32 := by decide +kernel
  have b66 : edgeBlock 6 389 6 0 := joinBlocks b64 b65
  have b67 : passed 7 389 := fromEdges (by decide +kernel) b66
  have b68 : edgeBlock 7 19 0 6 := fromChild (p := 389) (by decide +kernel) b67
  have b69 : edgeBlock 7 19 0 7 := by decide +kernel
  have b70 : edgeBlock 7 19 1 6 := joinBlocks b68 b69
  have b71 : edgeBlock 7 19 2 4 := joinBlocks grp2.2.1 b70
  have b72 : edgeBlock 7 19 3 0 := joinBlocks grp2.1 b71
  have b73 : edgeBlock 7 19 1 8 := by decide +kernel
  have b74 : edgeBlock 7 19 1 10 := by decide +kernel
  have b75 : edgeBlock 7 19 2 8 := joinBlocks b73 b74
  have b76 : edgeBlock 7 19 2 12 := by decide +kernel
  have b77 : edgeBlock 7 19 3 8 := joinBlocks b75 b76
  have b78 : edgeBlock 7 19 4 0 := joinBlocks b72 b77
  have b79 : edgeBlock 7 19 4 16 := by decide +kernel
  exact ⟨b78, b79⟩

set_option maxHeartbeats 0 in
private theorem grp4 : seedBlock 1 0 ∧ edgeBlock 6 103 0 0 ∧ edgeBlock 5 557 1 0 ∧ edgeBlock 5 557 0 2 ∧ passed 5 7933 := by
  have b80 : edgeBlock 7 19 5 0 := joinBlocks grp3.1 grp3.2
  have b81 : edgeBlock 7 19 5 32 := by decide +kernel
  have b82 : edgeBlock 7 19 6 0 := joinBlocks b80 b81
  have b83 : edgeBlock 7 19 6 64 := by decide +kernel
  have b84 : edgeBlock 7 19 7 0 := joinBlocks b82 b83
  have b85 : edgeBlock 7 19 7 128 := by decide +kernel
  have b86 : edgeBlock 7 19 8 0 := joinBlocks b84 b85
  have b87 : passed 8 19 := fromEdges (by decide +kernel) b86
  have b88 : seedBlock 0 0 := seedFromChild b87
  have b89 : seedBlock 0 1 := by decide +kernel
  have b90 : seedBlock 1 0 := joinBlocks b88 b89
  have b91 : edgeBlock 6 103 0 0 := by decide +kernel
  have b92 : edgeBlock 5 557 1 0 := by decide +kernel
  have b93 : edgeBlock 5 557 0 2 := by decide +kernel
  have b94 : edgeBlock 4 7933 3 0 := by decide +kernel
  have b95 : edgeBlock 4 7933 3 8 := by decide +kernel
  have b96 : edgeBlock 4 7933 4 0 := joinBlocks b94 b95
  have b97 : edgeBlock 4 7933 4 16 := by decide +kernel
  have b98 : edgeBlock 4 7933 5 0 := joinBlocks b96 b97
  have b99 : passed 5 7933 := fromEdges (by decide +kernel) b98
  exact ⟨b90, b91, b92, b93, b99⟩

set_option maxHeartbeats 0 in
private theorem grp5 : edgeBlock 6 103 2 0 := by
  have b100 : edgeBlock 5 557 0 3 := fromChild (p := 7933) (by decide +kernel) grp4.2.2.2.2
  have b101 : edgeBlock 5 557 1 2 := joinBlocks grp4.2.2.2.1 b100
  have b102 : edgeBlock 5 557 2 0 := joinBlocks grp4.2.2.1 b101
  have b103 : edgeBlock 5 557 1 4 := by decide +kernel
  have b104 : edgeBlock 5 557 1 6 := by decide +kernel
  have b105 : edgeBlock 5 557 2 4 := joinBlocks b103 b104
  have b106 : edgeBlock 5 557 3 0 := joinBlocks b102 b105
  have b107 : edgeBlock 5 557 3 8 := by decide +kernel
  have b108 : edgeBlock 5 557 4 0 := joinBlocks b106 b107
  have b109 : edgeBlock 5 557 4 16 := by decide +kernel
  have b110 : edgeBlock 5 557 5 0 := joinBlocks b108 b109
  have b111 : edgeBlock 5 557 5 32 := by decide +kernel
  have b112 : edgeBlock 5 557 6 0 := joinBlocks b110 b111
  have b113 : edgeBlock 5 557 6 64 := by decide +kernel
  have b114 : edgeBlock 5 557 7 0 := joinBlocks b112 b113
  have b115 : passed 6 557 := fromEdges (by decide +kernel) b114
  have b116 : edgeBlock 6 103 0 1 := fromChild (p := 557) (by decide +kernel) b115
  have b117 : edgeBlock 6 103 1 0 := joinBlocks grp4.2.1 b116
  have b118 : edgeBlock 6 103 1 2 := by decide +kernel
  have b119 : edgeBlock 6 103 2 0 := joinBlocks b117 b118
  exact b119

set_option maxHeartbeats 0 in
private theorem grp6 : edgeBlock 7 23 1 0 ∧ edgeBlock 7 23 0 2 ∧ edgeBlock 6 191 3 0 := by
  have b120 : edgeBlock 6 103 2 4 := by decide +kernel
  have b121 : edgeBlock 6 103 3 0 := joinBlocks grp5 b120
  have b122 : edgeBlock 6 103 3 8 := by decide +kernel
  have b123 : edgeBlock 6 103 4 0 := joinBlocks b121 b122
  have b124 : edgeBlock 6 103 4 16 := by decide +kernel
  have b125 : edgeBlock 6 103 5 0 := joinBlocks b123 b124
  have b126 : edgeBlock 6 103 5 32 := by decide +kernel
  have b127 : edgeBlock 6 103 6 0 := joinBlocks b125 b126
  have b128 : edgeBlock 6 103 6 64 := by decide +kernel
  have b129 : edgeBlock 6 103 7 0 := joinBlocks b127 b128
  have b130 : edgeBlock 6 103 7 128 := by decide +kernel
  have b131 : edgeBlock 6 103 8 0 := joinBlocks b129 b130
  have b132 : passed 7 103 := fromEdges (by decide +kernel) b131
  have b133 : edgeBlock 7 23 0 0 := fromChild (p := 103) (by decide +kernel) b132
  have b134 : edgeBlock 7 23 0 1 := by decide +kernel
  have b135 : edgeBlock 7 23 1 0 := joinBlocks b133 b134
  have b136 : edgeBlock 7 23 0 2 := by decide +kernel
  have b137 : edgeBlock 6 191 2 0 := by decide +kernel
  have b138 : edgeBlock 6 191 2 4 := by decide +kernel
  have b139 : edgeBlock 6 191 3 0 := joinBlocks b137 b138
  exact ⟨b135, b136, b139⟩

set_option maxHeartbeats 0 in
private theorem grp7 : edgeBlock 7 23 6 0 := by
  have b140 : edgeBlock 6 191 3 8 := by decide +kernel
  have b141 : edgeBlock 6 191 4 0 := joinBlocks grp6.2.2 b140
  have b142 : edgeBlock 6 191 4 16 := by decide +kernel
  have b143 : edgeBlock 6 191 5 0 := joinBlocks b141 b142
  have b144 : edgeBlock 6 191 5 32 := by decide +kernel
  have b145 : edgeBlock 6 191 6 0 := joinBlocks b143 b144
  have b146 : edgeBlock 6 191 6 64 := by decide +kernel
  have b147 : edgeBlock 6 191 7 0 := joinBlocks b145 b146
  have b148 : passed 7 191 := fromEdges (by decide +kernel) b147
  have b149 : edgeBlock 7 23 0 3 := fromChild (p := 191) (by decide +kernel) b148
  have b150 : edgeBlock 7 23 1 2 := joinBlocks grp6.2.1 b149
  have b151 : edgeBlock 7 23 2 0 := joinBlocks grp6.1 b150
  have b152 : edgeBlock 7 23 2 4 := by decide +kernel
  have b153 : edgeBlock 7 23 3 0 := joinBlocks b151 b152
  have b154 : edgeBlock 7 23 3 8 := by decide +kernel
  have b155 : edgeBlock 7 23 4 0 := joinBlocks b153 b154
  have b156 : edgeBlock 7 23 4 16 := by decide +kernel
  have b157 : edgeBlock 7 23 5 0 := joinBlocks b155 b156
  have b158 : edgeBlock 7 23 5 32 := by decide +kernel
  have b159 : edgeBlock 7 23 6 0 := joinBlocks b157 b158
  exact b159

set_option maxHeartbeats 0 in
private theorem grp8 : seedBlock 2 0 ∧ seedBlock 0 4 ∧ edgeBlock 7 29 0 0 ∧ edgeBlock 7 29 0 1 := by
  have b160 : edgeBlock 7 23 6 64 := by decide +kernel
  have b161 : edgeBlock 7 23 7 0 := joinBlocks grp7 b160
  have b162 : edgeBlock 7 23 7 128 := by decide +kernel
  have b163 : edgeBlock 7 23 8 0 := joinBlocks b161 b162
  have b164 : passed 8 23 := fromEdges (by decide +kernel) b163
  have b165 : seedBlock 0 2 := seedFromChild b164
  have b166 : seedBlock 0 3 := by decide +kernel
  have b167 : seedBlock 1 2 := joinBlocks b165 b166
  have b168 : seedBlock 2 0 := joinBlocks grp4.1 b167
  have b169 : seedBlock 0 4 := by decide +kernel
  have b170 : edgeBlock 6 137 4 0 := by decide +kernel
  have b171 : edgeBlock 6 137 4 16 := by decide +kernel
  have b172 : edgeBlock 6 137 5 0 := joinBlocks b170 b171
  have b173 : edgeBlock 6 137 5 32 := by decide +kernel
  have b174 : edgeBlock 6 137 6 0 := joinBlocks b172 b173
  have b175 : edgeBlock 6 137 6 64 := by decide +kernel
  have b176 : edgeBlock 6 137 7 0 := joinBlocks b174 b175
  have b177 : passed 7 137 := fromEdges (by decide +kernel) b176
  have b178 : edgeBlock 7 29 0 0 := fromChild (p := 137) (by decide +kernel) b177
  have b179 : edgeBlock 7 29 0 1 := by decide +kernel
  exact ⟨b168, b169, b178, b179⟩

set_option maxHeartbeats 0 in
private theorem grp9 : seedBlock 1 4 := by
  have b180 : edgeBlock 7 29 1 0 := joinBlocks grp8.2.2.1 grp8.2.2.2
  have b181 : edgeBlock 7 29 1 2 := by decide +kernel
  have b182 : edgeBlock 7 29 2 0 := joinBlocks b180 b181
  have b183 : edgeBlock 7 29 1 4 := by decide +kernel
  have b184 : edgeBlock 7 29 1 6 := by decide +kernel
  have b185 : edgeBlock 7 29 2 4 := joinBlocks b183 b184
  have b186 : edgeBlock 7 29 3 0 := joinBlocks b182 b185
  have b187 : edgeBlock 7 29 3 8 := by decide +kernel
  have b188 : edgeBlock 7 29 4 0 := joinBlocks b186 b187
  have b189 : edgeBlock 7 29 4 16 := by decide +kernel
  have b190 : edgeBlock 7 29 5 0 := joinBlocks b188 b189
  have b191 : edgeBlock 7 29 5 32 := by decide +kernel
  have b192 : edgeBlock 7 29 6 0 := joinBlocks b190 b191
  have b193 : edgeBlock 7 29 6 64 := by decide +kernel
  have b194 : edgeBlock 7 29 7 0 := joinBlocks b192 b193
  have b195 : edgeBlock 7 29 7 128 := by decide +kernel
  have b196 : edgeBlock 7 29 8 0 := joinBlocks b194 b195
  have b197 : passed 8 29 := fromEdges (by decide +kernel) b196
  have b198 : seedBlock 0 5 := seedFromChild b197
  have b199 : seedBlock 1 4 := joinBlocks grp8.2.1 b198
  exact b199

set_option maxHeartbeats 0 in
private theorem grp10 : seedBlock 3 0 ∧ seedBlock 0 8 ∧ edgeBlock 5 547 1 0 ∧ edgeBlock 5 547 0 2 ∧ edgeBlock 4 4157 3 0 ∧ edgeBlock 4 4157 3 8 := by
  have b200 : seedBlock 1 6 := by decide +kernel
  have b201 : seedBlock 2 4 := joinBlocks grp9 b200
  have b202 : seedBlock 3 0 := joinBlocks grp8.1 b201
  have b203 : seedBlock 0 8 := by decide +kernel
  have b204 : edgeBlock 5 547 1 0 := by decide +kernel
  have b205 : edgeBlock 5 547 0 2 := by decide +kernel
  have b206 : edgeBlock 3 17989 4 0 := by decide +kernel
  have b207 : edgeBlock 3 17989 4 16 := by decide +kernel
  have b208 : edgeBlock 3 17989 5 0 := joinBlocks b206 b207
  have b209 : edgeBlock 3 17989 5 32 := by decide +kernel
  have b210 : edgeBlock 3 17989 6 0 := joinBlocks b208 b209
  have b211 : passed 4 17989 := fromEdges (by decide +kernel) b210
  have b212 : edgeBlock 4 4157 0 0 := fromChild (p := 17989) (by decide +kernel) b211
  have b213 : edgeBlock 4 4157 0 1 := by decide +kernel
  have b214 : edgeBlock 4 4157 1 0 := joinBlocks b212 b213
  have b215 : edgeBlock 4 4157 1 2 := by decide +kernel
  have b216 : edgeBlock 4 4157 2 0 := joinBlocks b214 b215
  have b217 : edgeBlock 4 4157 2 4 := by decide +kernel
  have b218 : edgeBlock 4 4157 3 0 := joinBlocks b216 b217
  have b219 : edgeBlock 4 4157 3 8 := by decide +kernel
  exact ⟨b202, b203, b204, b205, b218, b219⟩

set_option maxHeartbeats 0 in
private theorem grp11 : passed 6 547 := by
  have b220 : edgeBlock 4 4157 4 0 := joinBlocks grp10.2.2.2.2.1 grp10.2.2.2.2.2
  have b221 : edgeBlock 4 4157 4 16 := by decide +kernel
  have b222 : edgeBlock 4 4157 5 0 := joinBlocks b220 b221
  have b223 : edgeBlock 4 4157 5 32 := by decide +kernel
  have b224 : edgeBlock 4 4157 6 0 := joinBlocks b222 b223
  have b225 : passed 5 4157 := fromEdges (by decide +kernel) b224
  have b226 : edgeBlock 5 547 0 3 := fromChild (p := 4157) (by decide +kernel) b225
  have b227 : edgeBlock 5 547 1 2 := joinBlocks grp10.2.2.2.1 b226
  have b228 : edgeBlock 5 547 2 0 := joinBlocks grp10.2.2.1 b227
  have b229 : edgeBlock 5 547 2 4 := by decide +kernel
  have b230 : edgeBlock 5 547 3 0 := joinBlocks b228 b229
  have b231 : edgeBlock 5 547 3 8 := by decide +kernel
  have b232 : edgeBlock 5 547 4 0 := joinBlocks b230 b231
  have b233 : edgeBlock 5 547 4 16 := by decide +kernel
  have b234 : edgeBlock 5 547 5 0 := joinBlocks b232 b233
  have b235 : edgeBlock 5 547 5 32 := by decide +kernel
  have b236 : edgeBlock 5 547 6 0 := joinBlocks b234 b235
  have b237 : edgeBlock 5 547 6 64 := by decide +kernel
  have b238 : edgeBlock 5 547 7 0 := joinBlocks b236 b237
  have b239 : passed 6 547 := fromEdges (by decide +kernel) b238
  exact b239

set_option maxHeartbeats 0 in
private theorem grp12 : edgeBlock 7 37 0 0 ∧ edgeBlock 7 37 0 1 := by
  have b240 : edgeBlock 6 157 0 0 := fromChild (p := 547) (by decide +kernel) grp11
  have b241 : edgeBlock 6 157 0 1 := by decide +kernel
  have b242 : edgeBlock 6 157 1 0 := joinBlocks b240 b241
  have b243 : edgeBlock 6 157 1 2 := by decide +kernel
  have b244 : edgeBlock 6 157 2 0 := joinBlocks b242 b243
  have b245 : edgeBlock 6 157 1 4 := by decide +kernel
  have b246 : edgeBlock 6 157 1 6 := by decide +kernel
  have b247 : edgeBlock 6 157 2 4 := joinBlocks b245 b246
  have b248 : edgeBlock 6 157 3 0 := joinBlocks b244 b247
  have b249 : edgeBlock 6 157 3 8 := by decide +kernel
  have b250 : edgeBlock 6 157 4 0 := joinBlocks b248 b249
  have b251 : edgeBlock 6 157 4 16 := by decide +kernel
  have b252 : edgeBlock 6 157 5 0 := joinBlocks b250 b251
  have b253 : edgeBlock 6 157 5 32 := by decide +kernel
  have b254 : edgeBlock 6 157 6 0 := joinBlocks b252 b253
  have b255 : edgeBlock 6 157 6 64 := by decide +kernel
  have b256 : edgeBlock 6 157 7 0 := joinBlocks b254 b255
  have b257 : passed 7 157 := fromEdges (by decide +kernel) b256
  have b258 : edgeBlock 7 37 0 0 := fromChild (p := 157) (by decide +kernel) b257
  have b259 : edgeBlock 7 37 0 1 := by decide +kernel
  exact ⟨b258, b259⟩

set_option maxHeartbeats 0 in
private theorem grp13 : seedBlock 1 8 ∧ seedBlock 0 10 ∧ edgeBlock 5 1019 0 0 ∧ edgeBlock 4 6011 4 0 ∧ edgeBlock 4 6011 4 16 := by
  have b260 : edgeBlock 7 37 1 0 := joinBlocks grp12.1 grp12.2
  have b261 : edgeBlock 7 37 1 2 := by decide +kernel
  have b262 : edgeBlock 7 37 2 0 := joinBlocks b260 b261
  have b263 : edgeBlock 7 37 2 4 := by decide +kernel
  have b264 : edgeBlock 7 37 3 0 := joinBlocks b262 b263
  have b265 : edgeBlock 7 37 3 8 := by decide +kernel
  have b266 : edgeBlock 7 37 4 0 := joinBlocks b264 b265
  have b267 : edgeBlock 7 37 4 16 := by decide +kernel
  have b268 : edgeBlock 7 37 5 0 := joinBlocks b266 b267
  have b269 : edgeBlock 7 37 5 32 := by decide +kernel
  have b270 : edgeBlock 7 37 6 0 := joinBlocks b268 b269
  have b271 : edgeBlock 7 37 6 64 := by decide +kernel
  have b272 : edgeBlock 7 37 7 0 := joinBlocks b270 b271
  have b273 : passed 8 37 := fromEdges (by decide +kernel) b272
  have b274 : seedBlock 0 9 := seedFromChild b273
  have b275 : seedBlock 1 8 := joinBlocks grp10.2.1 b274
  have b276 : seedBlock 0 10 := by decide +kernel
  have b277 : edgeBlock 5 1019 0 0 := by decide +kernel
  have b278 : edgeBlock 4 6011 4 0 := by decide +kernel
  have b279 : edgeBlock 4 6011 4 16 := by decide +kernel
  exact ⟨b275, b276, b277, b278, b279⟩

set_option maxHeartbeats 0 in
private theorem grp14 : edgeBlock 6 179 1 0 := by
  have b280 : edgeBlock 4 6011 5 0 := joinBlocks grp13.2.2.2.1 grp13.2.2.2.2
  have b281 : edgeBlock 4 6011 5 32 := by decide +kernel
  have b282 : edgeBlock 4 6011 6 0 := joinBlocks b280 b281
  have b283 : passed 5 6011 := fromEdges (by decide +kernel) b282
  have b284 : edgeBlock 5 1019 0 1 := fromChild (p := 6011) (by decide +kernel) b283
  have b285 : edgeBlock 5 1019 1 0 := joinBlocks grp13.2.2.1 b284
  have b286 : edgeBlock 5 1019 1 2 := by decide +kernel
  have b287 : edgeBlock 5 1019 2 0 := joinBlocks b285 b286
  have b288 : edgeBlock 5 1019 2 4 := by decide +kernel
  have b289 : edgeBlock 5 1019 3 0 := joinBlocks b287 b288
  have b290 : edgeBlock 5 1019 3 8 := by decide +kernel
  have b291 : edgeBlock 5 1019 4 0 := joinBlocks b289 b290
  have b292 : edgeBlock 5 1019 4 16 := by decide +kernel
  have b293 : edgeBlock 5 1019 5 0 := joinBlocks b291 b292
  have b294 : edgeBlock 5 1019 5 32 := by decide +kernel
  have b295 : edgeBlock 5 1019 6 0 := joinBlocks b293 b294
  have b296 : passed 6 1019 := fromEdges (by decide +kernel) b295
  have b297 : edgeBlock 6 179 0 0 := fromChild (p := 1019) (by decide +kernel) b296
  have b298 : edgeBlock 6 179 0 1 := by decide +kernel
  have b299 : edgeBlock 6 179 1 0 := joinBlocks b297 b298
  exact b299

set_option maxHeartbeats 0 in
private theorem grp15 : edgeBlock 7 41 3 0 := by
  have b300 : edgeBlock 6 179 1 2 := by decide +kernel
  have b301 : edgeBlock 6 179 2 0 := joinBlocks grp14 b300
  have b302 : edgeBlock 6 179 2 4 := by decide +kernel
  have b303 : edgeBlock 6 179 3 0 := joinBlocks b301 b302
  have b304 : edgeBlock 6 179 3 8 := by decide +kernel
  have b305 : edgeBlock 6 179 4 0 := joinBlocks b303 b304
  have b306 : edgeBlock 6 179 4 16 := by decide +kernel
  have b307 : edgeBlock 6 179 5 0 := joinBlocks b305 b306
  have b308 : edgeBlock 6 179 5 32 := by decide +kernel
  have b309 : edgeBlock 6 179 6 0 := joinBlocks b307 b308
  have b310 : edgeBlock 6 179 6 64 := by decide +kernel
  have b311 : edgeBlock 6 179 7 0 := joinBlocks b309 b310
  have b312 : passed 7 179 := fromEdges (by decide +kernel) b311
  have b313 : edgeBlock 7 41 0 0 := fromChild (p := 179) (by decide +kernel) b312
  have b314 : edgeBlock 7 41 0 1 := by decide +kernel
  have b315 : edgeBlock 7 41 1 0 := joinBlocks b313 b314
  have b316 : edgeBlock 7 41 1 2 := by decide +kernel
  have b317 : edgeBlock 7 41 2 0 := joinBlocks b315 b316
  have b318 : edgeBlock 7 41 2 4 := by decide +kernel
  have b319 : edgeBlock 7 41 3 0 := joinBlocks b317 b318
  exact b319

set_option maxHeartbeats 0 in
private theorem grp16 : seedBlock 2 8 ∧ edgeBlock 7 43 5 0 ∧ edgeBlock 7 43 5 32 := by
  have b320 : edgeBlock 7 41 3 8 := by decide +kernel
  have b321 : edgeBlock 7 41 4 0 := joinBlocks grp15 b320
  have b322 : edgeBlock 7 41 4 16 := by decide +kernel
  have b323 : edgeBlock 7 41 5 0 := joinBlocks b321 b322
  have b324 : edgeBlock 7 41 5 32 := by decide +kernel
  have b325 : edgeBlock 7 41 6 0 := joinBlocks b323 b324
  have b326 : edgeBlock 7 41 6 64 := by decide +kernel
  have b327 : edgeBlock 7 41 7 0 := joinBlocks b325 b326
  have b328 : passed 8 41 := fromEdges (by decide +kernel) b327
  have b329 : seedBlock 0 11 := seedFromChild b328
  have b330 : seedBlock 1 10 := joinBlocks grp13.2.1 b329
  have b331 : seedBlock 2 8 := joinBlocks grp13.1 b330
  have b332 : edgeBlock 7 43 2 0 := by decide +kernel
  have b333 : edgeBlock 7 43 2 4 := by decide +kernel
  have b334 : edgeBlock 7 43 3 0 := joinBlocks b332 b333
  have b335 : edgeBlock 7 43 3 8 := by decide +kernel
  have b336 : edgeBlock 7 43 4 0 := joinBlocks b334 b335
  have b337 : edgeBlock 7 43 4 16 := by decide +kernel
  have b338 : edgeBlock 7 43 5 0 := joinBlocks b336 b337
  have b339 : edgeBlock 7 43 5 32 := by decide +kernel
  exact ⟨b331, b338, b339⟩

set_option maxHeartbeats 0 in
private theorem grp17 : seedBlock 1 12 ∧ seedBlock 1 14 := by
  have b340 : edgeBlock 7 43 6 0 := joinBlocks grp16.2.1 grp16.2.2
  have b341 : edgeBlock 7 43 6 64 := by decide +kernel
  have b342 : edgeBlock 7 43 7 0 := joinBlocks b340 b341
  have b343 : passed 8 43 := fromEdges (by decide +kernel) b342
  have b344 : seedBlock 0 12 := seedFromChild b343
  have b345 : seedBlock 0 13 := by decide +kernel
  have b346 : seedBlock 1 12 := joinBlocks b344 b345
  have b347 : edgeBlock 7 47 3 0 := by decide +kernel
  have b348 : edgeBlock 7 47 3 8 := by decide +kernel
  have b349 : edgeBlock 7 47 4 0 := joinBlocks b347 b348
  have b350 : edgeBlock 7 47 4 16 := by decide +kernel
  have b351 : edgeBlock 7 47 5 0 := joinBlocks b349 b350
  have b352 : edgeBlock 7 47 5 32 := by decide +kernel
  have b353 : edgeBlock 7 47 6 0 := joinBlocks b351 b352
  have b354 : edgeBlock 7 47 6 64 := by decide +kernel
  have b355 : edgeBlock 7 47 7 0 := joinBlocks b353 b354
  have b356 : passed 8 47 := fromEdges (by decide +kernel) b355
  have b357 : seedBlock 0 14 := seedFromChild b356
  have b358 : seedBlock 0 15 := by decide +kernel
  have b359 : seedBlock 1 14 := joinBlocks b357 b358
  exact ⟨b346, b359⟩

set_option maxHeartbeats 0 in
private theorem grp18 : seedBlock 4 0 ∧ seedBlock 3 16 ∧ seedBlock 1 24 ∧ seedBlock 0 26 := by
  have b360 : seedBlock 2 12 := joinBlocks grp17.1 grp17.2
  have b361 : seedBlock 3 8 := joinBlocks grp16.1 b360
  have b362 : seedBlock 4 0 := joinBlocks grp10.1 b361
  have b363 : seedBlock 2 16 := by decide +kernel
  have b364 : seedBlock 0 20 := by decide +kernel
  have b365 : edgeBlock 7 61 4 0 := by decide +kernel
  have b366 : edgeBlock 7 61 4 16 := by decide +kernel
  have b367 : edgeBlock 7 61 5 0 := joinBlocks b365 b366
  have b368 : edgeBlock 7 61 5 32 := by decide +kernel
  have b369 : edgeBlock 7 61 6 0 := joinBlocks b367 b368
  have b370 : edgeBlock 7 61 6 64 := by decide +kernel
  have b371 : edgeBlock 7 61 7 0 := joinBlocks b369 b370
  have b372 : passed 8 61 := fromEdges (by decide +kernel) b371
  have b373 : seedBlock 0 21 := seedFromChild b372
  have b374 : seedBlock 1 20 := joinBlocks b364 b373
  have b375 : seedBlock 1 22 := by decide +kernel
  have b376 : seedBlock 2 20 := joinBlocks b374 b375
  have b377 : seedBlock 3 16 := joinBlocks b363 b376
  have b378 : seedBlock 1 24 := by decide +kernel
  have b379 : seedBlock 0 26 := by decide +kernel
  exact ⟨b362, b377, b378, b379⟩

set_option maxHeartbeats 0 in
private theorem grp19 : seedBlock 2 24 ∧ seedBlock 1 28 ∧ seedBlock 0 30 ∧ seedBlock 0 31 := by
  have b380 : seedBlock 0 27 := by decide +kernel
  have b381 : seedBlock 1 26 := joinBlocks grp18.2.2.2 b380
  have b382 : seedBlock 2 24 := joinBlocks grp18.2.2.1 b381
  have b383 : seedBlock 1 28 := by decide +kernel
  have b384 : edgeBlock 7 79 0 0 := by decide +kernel
  have b385 : edgeBlock 7 79 0 1 := by decide +kernel
  have b386 : edgeBlock 7 79 1 0 := joinBlocks b384 b385
  have b387 : edgeBlock 7 79 1 2 := by decide +kernel
  have b388 : edgeBlock 7 79 2 0 := joinBlocks b386 b387
  have b389 : edgeBlock 7 79 2 4 := by decide +kernel
  have b390 : edgeBlock 7 79 3 0 := joinBlocks b388 b389
  have b391 : edgeBlock 7 79 3 8 := by decide +kernel
  have b392 : edgeBlock 7 79 4 0 := joinBlocks b390 b391
  have b393 : edgeBlock 7 79 4 16 := by decide +kernel
  have b394 : edgeBlock 7 79 5 0 := joinBlocks b392 b393
  have b395 : edgeBlock 7 79 5 32 := by decide +kernel
  have b396 : edgeBlock 7 79 6 0 := joinBlocks b394 b395
  have b397 : passed 8 79 := fromEdges (by decide +kernel) b396
  have b398 : seedBlock 0 30 := seedFromChild b397
  have b399 : seedBlock 0 31 := by decide +kernel
  exact ⟨b382, b383, b398, b399⟩

set_option maxHeartbeats 0 in
private theorem grp20 : seedBlock 5 0 ∧ seedBlock 1 32 ∧ seedBlock 0 34 ∧ edgeBlock 7 89 4 0 := by
  have b400 : seedBlock 1 30 := joinBlocks grp19.2.2.1 grp19.2.2.2
  have b401 : seedBlock 2 28 := joinBlocks grp19.2.1 b400
  have b402 : seedBlock 3 24 := joinBlocks grp19.1 b401
  have b403 : seedBlock 4 16 := joinBlocks grp18.2.1 b402
  have b404 : seedBlock 5 0 := joinBlocks grp18.1 b403
  have b405 : edgeBlock 7 83 5 0 := by decide +kernel
  have b406 : edgeBlock 7 83 5 32 := by decide +kernel
  have b407 : edgeBlock 7 83 6 0 := joinBlocks b405 b406
  have b408 : passed 8 83 := fromEdges (by decide +kernel) b407
  have b409 : seedBlock 0 32 := seedFromChild b408
  have b410 : seedBlock 0 33 := by decide +kernel
  have b411 : seedBlock 1 32 := joinBlocks b409 b410
  have b412 : seedBlock 0 34 := by decide +kernel
  have b413 : edgeBlock 7 89 1 0 := by decide +kernel
  have b414 : edgeBlock 7 89 1 2 := by decide +kernel
  have b415 : edgeBlock 7 89 2 0 := joinBlocks b413 b414
  have b416 : edgeBlock 7 89 2 4 := by decide +kernel
  have b417 : edgeBlock 7 89 3 0 := joinBlocks b415 b416
  have b418 : edgeBlock 7 89 3 8 := by decide +kernel
  have b419 : edgeBlock 7 89 4 0 := joinBlocks b417 b418
  exact ⟨b404, b411, b412, b419⟩

set_option maxHeartbeats 0 in
private theorem grp21 : seedBlock 4 32 ∧ seedBlock 3 48 ∧ seedBlock 3 56 := by
  have b420 : edgeBlock 7 89 4 16 := by decide +kernel
  have b421 : edgeBlock 7 89 5 0 := joinBlocks grp20.2.2.2 b420
  have b422 : edgeBlock 7 89 5 32 := by decide +kernel
  have b423 : edgeBlock 7 89 6 0 := joinBlocks b421 b422
  have b424 : passed 8 89 := fromEdges (by decide +kernel) b423
  have b425 : seedBlock 0 35 := seedFromChild b424
  have b426 : seedBlock 1 34 := joinBlocks grp20.2.2.1 b425
  have b427 : seedBlock 2 32 := joinBlocks grp20.2.1 b426
  have b428 : seedBlock 2 36 := by decide +kernel
  have b429 : seedBlock 3 32 := joinBlocks b427 b428
  have b430 : seedBlock 1 40 := by decide +kernel
  have b431 : seedBlock 1 42 := by decide +kernel
  have b432 : seedBlock 2 40 := joinBlocks b430 b431
  have b433 : seedBlock 1 44 := by decide +kernel
  have b434 : seedBlock 1 46 := by decide +kernel
  have b435 : seedBlock 2 44 := joinBlocks b433 b434
  have b436 : seedBlock 3 40 := joinBlocks b432 b435
  have b437 : seedBlock 4 32 := joinBlocks b429 b436
  have b438 : seedBlock 3 48 := by decide +kernel
  have b439 : seedBlock 3 56 := by decide +kernel
  exact ⟨b437, b438, b439⟩

set_option maxHeartbeats 0 in
private theorem grp22 : seedBlock 7 0 ∧ seedBlock 6 128 := by
  have b440 : seedBlock 4 48 := joinBlocks grp21.2.1 grp21.2.2
  have b441 : seedBlock 5 32 := joinBlocks grp21.1 b440
  have b442 : seedBlock 6 0 := joinBlocks grp20.1 b441
  have b443 : seedBlock 2 64 := by decide +kernel
  have b444 : seedBlock 2 68 := by decide +kernel
  have b445 : seedBlock 3 64 := joinBlocks b443 b444
  have b446 : seedBlock 3 72 := by decide +kernel
  have b447 : seedBlock 4 64 := joinBlocks b445 b446
  have b448 : seedBlock 3 80 := by decide +kernel
  have b449 : seedBlock 3 88 := by decide +kernel
  have b450 : seedBlock 4 80 := joinBlocks b448 b449
  have b451 : seedBlock 5 64 := joinBlocks b447 b450
  have b452 : seedBlock 4 96 := by decide +kernel
  have b453 : seedBlock 4 112 := by decide +kernel
  have b454 : seedBlock 5 96 := joinBlocks b452 b453
  have b455 : seedBlock 6 64 := joinBlocks b451 b454
  have b456 : seedBlock 7 0 := joinBlocks b442 b455
  have b457 : seedBlock 5 128 := by decide +kernel
  have b458 : seedBlock 5 160 := by decide +kernel
  have b459 : seedBlock 6 128 := joinBlocks b457 b458
  exact ⟨b456, b459⟩

set_option maxHeartbeats 0 in
private theorem grp23 : seedBlock 10 0 := by
  have b460 : seedBlock 6 192 := by decide +kernel
  have b461 : seedBlock 7 128 := joinBlocks grp22.2 b460
  have b462 : seedBlock 8 0 := joinBlocks grp22.1 b461
  have b463 : seedBlock 6 256 := by decide +kernel
  have b464 : seedBlock 6 320 := by decide +kernel
  have b465 : seedBlock 7 256 := joinBlocks b463 b464
  have b466 : seedBlock 7 384 := by decide +kernel
  have b467 : seedBlock 8 256 := joinBlocks b465 b466
  have b468 : seedBlock 9 0 := joinBlocks b462 b467
  have b469 : seedBlock 7 512 := by decide +kernel
  have b470 : seedBlock 7 640 := by decide +kernel
  have b471 : seedBlock 8 512 := joinBlocks b469 b470
  have b472 : seedBlock 8 768 := by decide +kernel
  have b473 : seedBlock 9 512 := joinBlocks b471 b472
  have b474 : seedBlock 10 0 := joinBlocks b468 b473
  exact b474

theorem seed_scan (q : ℕ) (hp : q.Prime) (ho : q%2=1)
    (lo : 19 ≤ q) (hi : q ≤ A235146Enumeration.cap 8) : passed 8 q :=
  seed_of_blocks grp23 q hp ho lo hi

end A235146Numeric

namespace A235146Enumeration

open A235146Chain A235146Bridge OMA.S_oeis_a235146

private theorem cap_lt_pow {r : ℕ} (h : r < 8) :
    cap r < 2^(27-2*r) := by
  interval_cases r <;> decide

private theorem next_cap {r : ℕ} (h : r < 8) :
    cap (r+1) = (2^(27-2*r)-1)/5 := by
  interval_cases r <;> decide

/-- Any inverse chain satisfying the bounds occurs in the enumeration.
At its last step the certified filter therefore accepts its terminal prime. -/
theorem leaf_of_chain (rev : ℕ → ℕ) (leaf : ℕ → Bool)
    (rev_ok : ∀ n < 2^27, rev n = revbits n)
    (base_ok : ∀ q : ℕ, q.Prime → q % 2 = 1 → 19 ≤ q → q ≤ cap 8 →
      scan rev leaf 8 q = true)
    {p : ℕ} (chain : UpChain 8 p) (bound : p ≤ cap 0) : leaf p = true := by
  have go {d p : ℕ} (ch : UpChain d p) (hd : d ≤ 8) (hpbound : p ≤ cap (8-d)) :
      scan rev leaf (8-d) p = true := by
    induction ch with
    | @base p hp hlo =>
      exact base_ok p hp (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hlo hpbound
    | @step d p q c hp hr he hc hod prev ih =>
      have hqprime : q.Prime := by cases prev <;> assumption
      have hc5 := A235146ReverseThree.cofactor_ge_five hp he hc hod hqprime
      let r := 8-(d+1)
      have hrlt : r < 8 := by dsimp [r]; omega
      change p ≤ cap r at hpbound
      have hp_lt : p < 2^(27-2*r) := hpbound.trans_lt (cap_lt_pow hrlt)
      have hprod : q*c < 2^(27-2*r) := he ▸ revbits_bound hp_lt
      have qlower : q*5 ≤ q*c := Nat.mul_le_mul_left q hc5
      have hqbound : q ≤ cap (r+1) := by
        rw [next_cap hrlt, Nat.le_div_iff_mul_le (by decide : 0 < 5)]
        omega
      have hindex : 8-d = r+1 := by dsimp [r]; omega
      have hscan : scan rev leaf (r+1) q = true := by
        rw [← hindex] at hqbound ⊢
        exact ih (by omega) hqbound
      have c_le : c ≤ (2^(27-2*r)-1)/q := by
        rw [Nat.le_div_iff_mul_le hqprime.pos, Nat.mul_comm]
        omega
      let i := (c-5)/2
      have ci : 2*i+5=c := by dsimp [i]; omega
      have hi : i < ((2^(27-2*r)-1)/q - 3)/2 := by dsimp [i]; omega
      simp only [scan] at hscan
      have test := of_allBefore hscan hi
      have pr : rev (q*(2*i+5)) = p := by
        rw [ci, rev_ok, hr]
        exact hprod.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      change scan rev leaf r p = true
      simpa only [pr, show ¬p > cap r from not_lt_of_ge hpbound, decide_false,
        possible_of_prime hp, Bool.not_true, Bool.false_or] using test
  exact go chain (by decide) bound

end A235146Enumeration

/-!
The terminal reverse-search frontier contains 59 possible starting values.
For a prime survivor, a factorization tree for successive bit reversals
certifies `Good 8`. The primality witnesses are Lucas certificates.
-/
open A235146Bridge OMA.S_oeis_a235146
namespace A235146Leaves

private theorem primeCons {p : ℕ} {fs : List ℕ} (hp : p.Prime)
    (hfs : ∀ q ∈ fs, Nat.Prime q) : ∀ q ∈ p :: fs, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | h
  · exact hp
  · exact hfs q h

private theorem primeNil : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

private theorem binary_pow (n : ℕ) {M : Type*} [Monoid M] (a : M) :
    npowBinRec n a = a^n := by
  induction n with
  | zero => simp [npowBinRec, npowBinRec.go]
  | succ n ih => rw [npowBinRec_succ, pow_succ, ih]

private theorem lucas (n a : ℕ) (fs : List ℕ) (hv : fs.prod = n-1)
    (full : npowBinRec (n-1) (a : ZMod n) = 1)
    (tests : fs.all (fun q => decide (npowBinRec ((n-1)/q) (a : ZMod n) ≠ 1)) = true)
    (primes : ∀ q ∈ fs, Nat.Prime q) : n.Prime := by
  apply lucas_primality n a ((binary_pow _ _).symm.trans full)
  intro q hq hd
  rw [← hv] at hd
  obtain ⟨f, hf, hdiv⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes f hf)).mp hdiv
  rw [← binary_pow]
  exact of_decide_eq_true (List.all_eq_true.mp tests q hf)

private theorem goodBase {p : ℕ} (hb : Base p) : (h : ℕ) → Good h p
  | 0 => hb
  | _+1 => Or.inl hb

private theorem goodCons {p h : ℕ} {fs : List ℕ} (hp : p.Prime) (hg : Good h p)
    (hfs : ∀ q ∈ fs, Nat.Prime q ∧ Good h q) :
    ∀ q ∈ p :: fs, Nat.Prime q ∧ Good h q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hmem
  · exact ⟨hp, hg⟩
  · exact hfs q hmem

private theorem goodNil (h : ℕ) : ∀ q ∈ ([] : List ℕ), Nat.Prime q ∧ Good h q := by simp

private theorem goodFactors {p h : ℕ} (fs : List ℕ) (product : revbits p = fs.prod)
    (allGood : ∀ q ∈ fs, Nat.Prime q ∧ Good h q) : Good (h+1) p := by
  right
  intro q hq
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hp := Nat.prime_of_mem_primeFactors hq
  rw [product] at hd
  obtain ⟨f, hf, hdiv⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (allGood f hf).1).mp hdiv
  exact (allGood q hf).2

private theorem p5 : Nat.Prime 5 := by norm_num

private theorem p7 : Nat.Prime 7 := by norm_num

private theorem p11 : Nat.Prime 11 := by norm_num

private theorem p13 : Nat.Prime 13 := by norm_num

private theorem p17 : Nat.Prime 17 := by norm_num

private theorem p19 : Nat.Prime 19 := by norm_num

private theorem p23 : Nat.Prime 23 := by norm_num

private theorem p29 : Nat.Prime 29 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p43 : Nat.Prime 43 := by norm_num

private theorem p47 : Nat.Prime 47 := by norm_num

private theorem p53 : Nat.Prime 53 := by norm_num

private theorem p61 : Nat.Prime 61 := by norm_num

private theorem p67 : Nat.Prime 67 := by norm_num

private theorem p71 : Nat.Prime 71 := by norm_num

private theorem p73 : Nat.Prime 73 := by norm_num

private theorem p83 : Nat.Prime 83 := by norm_num

private theorem p97 : Nat.Prime 97 := by norm_num

private theorem p101 : Nat.Prime 101 := by norm_num

private theorem p103 : Nat.Prime 103 := by norm_num

private theorem p107 : Nat.Prime 107 := by norm_num

private theorem p109 : Nat.Prime 109 := by norm_num

private theorem p113 : Nat.Prime 113 := by norm_num

private theorem p157 : Nat.Prime 157 := by norm_num

private theorem p173 : Nat.Prime 173 := by norm_num

private theorem p179 : Nat.Prime 179 := by norm_num

private theorem p181 : Nat.Prime 181 := by norm_num

private theorem p317 : Nat.Prime 317 := by norm_num

private theorem p347 : Nat.Prime 347 := by norm_num

private theorem p349 : Nat.Prime 349 := by norm_num

private theorem p373 : Nat.Prime 373 := by norm_num

private theorem p389 : Nat.Prime 389 := by norm_num

private theorem p521 : Nat.Prime 521 := by norm_num

private theorem p547 : Nat.Prime 547 := by norm_num

private theorem p557 : Nat.Prime 557 := by norm_num

private theorem p577 : Nat.Prime 577 := by norm_num

private theorem p599 : Nat.Prime 599 := by norm_num

private theorem p631 : Nat.Prime 631 := by norm_num

private theorem p647 : Nat.Prime 647 := by norm_num

private theorem p827 : Nat.Prime 827 := by norm_num

private theorem p883 : Nat.Prime 883 := by norm_num

private theorem p919 : Nat.Prime 919 := by norm_num

private theorem p937 : Nat.Prime 937 := by norm_num

private theorem p953 : Nat.Prime 953 := by norm_num

private theorem p1019 : Nat.Prime 1019 := by norm_num

private theorem p1049 : Nat.Prime 1049 := by norm_num

private theorem p1217 : Nat.Prime 1217 := by norm_num

private theorem p1249 : Nat.Prime 1249 := by norm_num

private theorem p1327 : Nat.Prime 1327 := by norm_num

private theorem p1381 : Nat.Prime 1381 := by norm_num

private theorem p1423 : Nat.Prime 1423 := by norm_num

private theorem p1487 : Nat.Prime 1487 := by norm_num

private theorem p1567 : Nat.Prime 1567 := by norm_num

private theorem p1663 : Nat.Prime 1663 := by norm_num

private theorem p1933 : Nat.Prime 1933 := by norm_num

private theorem p1949 : Nat.Prime 1949 := by norm_num

private theorem p1987 : Nat.Prime 1987 := by norm_num

private theorem p3343 : Nat.Prime 3343 := by norm_num

private theorem p3851 : Nat.Prime 3851 := by norm_num

private theorem p4157 : Nat.Prime 4157 := by norm_num

private theorem p4201 : Nat.Prime 4201 := by norm_num

private theorem p4243 : Nat.Prime 4243 := by norm_num

private theorem p4691 : Nat.Prime 4691 := by norm_num

private theorem p4801 : Nat.Prime 4801 := by norm_num

private theorem p4861 : Nat.Prime 4861 := by norm_num

private theorem p4919 : Nat.Prime 4919 := by norm_num

private theorem p5381 : Nat.Prime 5381 := by norm_num

private theorem p6011 : Nat.Prime 6011 := by norm_num

private theorem p6121 : Nat.Prime 6121 := by norm_num

private theorem p6317 : Nat.Prime 6317 := by norm_num

private theorem p6473 : Nat.Prime 6473 := by norm_num

private theorem p7577 : Nat.Prime 7577 := by norm_num

private theorem p7933 : Nat.Prime 7933 := by norm_num

private theorem p8969 : Nat.Prime 8969 := by norm_num

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p10651 : Nat.Prime 10651 := by norm_num

private theorem p139 : Nat.Prime 139 := by norm_num

private theorem p11399 : Nat.Prime 11399 := by norm_num

private theorem p6551 : Nat.Prime 6551 := by norm_num

private theorem p13103 : Nat.Prime 13103 := by norm_num

private theorem p15667 : Nat.Prime 15667 := by norm_num

private theorem p1499 : Nat.Prime 1499 := by norm_num

private theorem p17989 : Nat.Prime 17989 := by norm_num

private theorem p29527 : Nat.Prime 29527 := by norm_num

private theorem p32563 : Nat.Prime 32563 := by norm_num

private theorem p151 : Nat.Prime 151 := by norm_num

private theorem p36241 : Nat.Prime 36241 := by norm_num

private theorem p36697 : Nat.Prime 36697 := by norm_num

private theorem p89 : Nat.Prime 89 := by norm_num

private theorem p44501 : Nat.Prime 44501 := by norm_num

private theorem p1549 : Nat.Prime 1549 := by norm_num

private theorem p46471 : Nat.Prime 46471 := by norm_num

private theorem p383 : Nat.Prime 383 := by norm_num

private theorem p46727 : Nat.Prime 46727 := by norm_num

private theorem p47653 : Nat.Prime 47653 := by norm_num

private theorem p229 : Nat.Prime 229 := by norm_num

private theorem p57709 : Nat.Prime 57709 := by norm_num

private theorem p57773 : Nat.Prime 57773 := by norm_num

private theorem p1171 : Nat.Prime 1171 := by norm_num

private theorem p103049 : Nat.Prime 103049 := by norm_num

private theorem p617 : Nat.Prime 617 := by norm_num

private theorem p122167 : Nat.Prime 122167 := by norm_num

private theorem p152219 : Nat.Prime 152219 := by norm_num

private theorem p161047 : Nat.Prime 161047 := by norm_num

private theorem p170363 : Nat.Prime 170363 := by norm_num

private theorem p3229 : Nat.Prime 3229 := by norm_num

private theorem p193741 : Nat.Prime 193741 := by norm_num

private theorem p8747 : Nat.Prime 8747 := by norm_num

private theorem p209929 : Nat.Prime 209929 := by norm_num

private theorem p3643 : Nat.Prime 3643 := by norm_num

private theorem p87433 : Nat.Prime 87433 := by norm_num

private theorem p524599 : Nat.Prime 524599 := by norm_num

private theorem p379 : Nat.Prime 379 := by norm_num

private theorem p163729 : Nat.Prime 163729 := by norm_num

private theorem p654917 : Nat.Prime 654917 := by norm_num

private theorem p2591 : Nat.Prime 2591 := by norm_num

private theorem p730663 : Nat.Prime 730663 := by norm_num

private theorem p12041 : Nat.Prime 12041 := by norm_num

private theorem p2480447 : Nat.Prime 2480447 := by norm_num

private theorem p5849 : Nat.Prime 5849 := by norm_num

private theorem p2538467 : Nat.Prime 2538467 := by norm_num

private theorem p743 : Nat.Prime 743 := by norm_num

private theorem p708823 : Nat.Prime 708823 := by norm_num

private theorem p2835293 : Nat.Prime 2835293 := by norm_num

private theorem p3202939 : Nat.Prime 3202939 := by norm_num

private theorem p983 : Nat.Prime 983 := by norm_num

private theorem p1777 : Nat.Prime 1777 := by norm_num

private theorem p3493583 : Nat.Prime 3493583 := by norm_num

private theorem p163 : Nat.Prime 163 := by norm_num

private theorem p263 : Nat.Prime 263 := by norm_num

private theorem p6944779 : Nat.Prime 6944779 := by norm_num

private theorem p2417 : Nat.Prime 2417 := by norm_num

private theorem p9112091 : Nat.Prime 9112091 := by norm_num

private theorem p313 : Nat.Prime 313 := by norm_num

private theorem p1303 : Nat.Prime 1303 := by norm_num

private theorem p11419493 : Nat.Prime 11419493 :=
  lucas 11419493 2 [2, 2, 7, 313, 1303] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p7 (primeCons p313 (primeCons p1303 primeNil)))))

private theorem p2137 : Nat.Prime 2137 := by norm_num

private theorem p13587047 : Nat.Prime 13587047 :=
  lucas 13587047 5 [2, 11, 17, 17, 2137] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p11 (primeCons p17 (primeCons p17 (primeCons p2137 primeNil)))))

private theorem p463 : Nat.Prime 463 := by norm_num

private theorem p57413 : Nat.Prime 57413 := by norm_num

private theorem p344479 : Nat.Prime 344479 := by norm_num

private theorem p14468119 : Nat.Prime 14468119 :=
  lucas 14468119 3 [2, 3, 7, 344479] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p7 (primeCons p344479 primeNil))))

private theorem p433 : Nat.Prime 433 := by norm_num

private theorem p25981 : Nat.Prime 25981 := by norm_num

private theorem p15120943 : Nat.Prime 15120943 :=
  lucas 15120943 5 [2, 3, 97, 25981] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p97 (primeCons p25981 primeNil))))

private theorem p569 : Nat.Prime 569 := by norm_num

private theorem p23899 : Nat.Prime 23899 := by norm_num

private theorem p95597 : Nat.Prime 95597 := by norm_num

private theorem p2867911 : Nat.Prime 2867911 := by norm_num

private theorem p17207467 : Nat.Prime 17207467 :=
  lucas 17207467 3 [2, 3, 2867911] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p2867911 primeNil)))

private theorem p2939 : Nat.Prime 2939 := by norm_num

private theorem p18039583 : Nat.Prime 18039583 :=
  lucas 18039583 3 [2, 3, 3, 11, 31, 2939] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p3 (primeCons p11 (primeCons p31 (primeCons p2939 primeNil))))))

private theorem p241 : Nat.Prime 241 := by norm_num

private theorem p971 : Nat.Prime 971 := by norm_num

private theorem p18252859 : Nat.Prime 18252859 :=
  lucas 18252859 2 [2, 3, 13, 241, 971] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p3 (primeCons p13 (primeCons p241 (primeCons p971 primeNil)))))

private theorem p149 : Nat.Prime 149 := by norm_num

private theorem p73309 : Nat.Prime 73309 := by norm_num

private theorem p19646813 : Nat.Prime 19646813 :=
  lucas 19646813 2 [2, 2, 67, 73309] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p67 (primeCons p73309 primeNil))))

private theorem p233 : Nat.Prime 233 := by norm_num

private theorem p251 : Nat.Prime 251 := by norm_num

private theorem p20586017 : Nat.Prime 20586017 :=
  lucas 20586017 3 [2, 2, 2, 2, 2, 11, 233, 251] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p2 (primeCons p11 (primeCons p233 (primeCons p251 primeNil))))))))

private theorem p79 : Nat.Prime 79 := by norm_num

private theorem p271 : Nat.Prime 271 := by norm_num

private theorem p26017 : Nat.Prime 26017 := by norm_num

private theorem p24664117 : Nat.Prime 24664117 :=
  lucas 24664117 2 [2, 2, 3, 79, 26017] (by decide +kernel) (by decide +kernel) (by decide +kernel) (primeCons p2 (primeCons p2 (primeCons p3 (primeCons p79 (primeCons p26017 primeNil)))))

private theorem g0_5 : Good 0 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 0

private theorem g0_23 : Good 0 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 0

private theorem g0_37 : Good 0 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 0

private theorem g0_41 : Good 0 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 0

private theorem g1_5 : Good 1 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 1

private theorem g1_7 : Good 1 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 1

private theorem g1_103 : Good 1 103 :=
  goodFactors [5, 23] (by decide +kernel) (goodCons p5 g0_5 (goodCons p23 g0_23 (goodNil 0)))

private theorem g1_157 : Good 1 157 :=
  goodFactors [5, 37] (by decide +kernel) (goodCons p5 g0_5 (goodCons p37 g0_37 (goodNil 0)))

private theorem g1_179 : Good 1 179 :=
  goodFactors [5, 41] (by decide +kernel) (goodCons p5 g0_5 (goodCons p41 g0_41 (goodNil 0)))

private theorem g2_7 : Good 2 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 2

private theorem g2_11 : Good 2 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 2

private theorem g2_547 : Good 2 547 :=
  goodFactors [5, 157] (by decide +kernel) (goodCons p5 g1_5 (goodCons p157 g1_157 (goodNil 1)))

private theorem g2_557 : Good 2 557 :=
  goodFactors [7, 103] (by decide +kernel) (goodCons p7 g1_7 (goodCons p103 g1_103 (goodNil 1)))

private theorem g2_1019 : Good 2 1019 :=
  goodFactors [5, 179] (by decide +kernel) (goodCons p5 g1_5 (goodCons p179 g1_179 (goodNil 1)))

private theorem g3_5 : Good 3 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 3

private theorem g3_7 : Good 3 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 3

private theorem g3_23 : Good 3 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 3

private theorem g3_47 : Good 3 47 :=
  goodBase (base_of_rev_prime p47 ((show revbits 47 = 61 from by decide +kernel).symm ▸ p61)) 3

private theorem g3_4157 : Good 3 4157 :=
  goodFactors [11, 547] (by decide +kernel) (goodCons p11 g2_11 (goodCons p547 g2_547 (goodNil 2)))

private theorem g3_6011 : Good 3 6011 :=
  goodFactors [7, 1019] (by decide +kernel) (goodCons p7 g2_7 (goodCons p1019 g2_1019 (goodNil 2)))

private theorem g3_7933 : Good 3 7933 :=
  goodFactors [11, 557] (by decide +kernel) (goodCons p11 g2_11 (goodCons p557 g2_557 (goodNil 2)))

private theorem g4_5 : Good 4 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 4

private theorem g4_7 : Good 4 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 4

private theorem g4_17 : Good 4 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 4

private theorem g4_19 : Good 4 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g3_5 (goodCons p5 g3_5 (goodNil 3)))

private theorem g4_31 : Good 4 31 :=
  goodBase (base_of_rev_prime p31 ((show revbits 31 = 31 from by decide +kernel).symm ▸ p31)) 4

private theorem g4_37 : Good 4 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 4

private theorem g4_41 : Good 4 41 :=
  goodBase (base_of_rev_prime p41 ((show revbits 41 = 37 from by decide +kernel).symm ▸ p37)) 4

private theorem g4_43 : Good 4 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 4

private theorem g4_103 : Good 4 103 :=
  goodFactors [5, 23] (by decide +kernel) (goodCons p5 g3_5 (goodCons p23 g3_23 (goodNil 3)))

private theorem g4_107 : Good 4 107 :=
  goodBase (base_of_rev_prime p107 ((show revbits 107 = 107 from by decide +kernel).symm ▸ p107)) 4

private theorem g4_1249 : Good 4 1249 :=
  goodFactors [23, 47] (by decide +kernel) (goodCons p23 g3_23 (goodCons p47 g3_47 (goodNil 3)))

private theorem g4_17989 : Good 4 17989 :=
  goodFactors [5, 4157] (by decide +kernel) (goodCons p5 g3_5 (goodCons p4157 g3_4157 (goodNil 3)))

private theorem g4_29527 : Good 4 29527 :=
  goodFactors [5, 6011] (by decide +kernel) (goodCons p5 g3_5 (goodCons p6011 g3_6011 (goodNil 3)))

private theorem g4_36697 : Good 4 36697 :=
  goodFactors [5, 7933] (by decide +kernel) (goodCons p5 g3_5 (goodCons p7933 g3_7933 (goodNil 3)))

private theorem g4_47653 : Good 4 47653 :=
  goodFactors [7, 6011] (by decide +kernel) (goodCons p7 g3_7 (goodCons p6011 g3_6011 (goodNil 3)))

private theorem g5_5 : Good 5 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 5

private theorem g5_7 : Good 5 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 5

private theorem g5_11 : Good 5 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 5

private theorem g5_13 : Good 5 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 5

private theorem g5_17 : Good 5 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 5

private theorem g5_19 : Good 5 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g4_5 (goodCons p5 g4_5 (goodNil 4)))

private theorem g5_23 : Good 5 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 5

private theorem g5_113 : Good 5 113 :=
  goodBase (base_of_rev_prime p113 ((show revbits 113 = 71 from by decide +kernel).symm ▸ p71)) 5

private theorem g5_179 : Good 5 179 :=
  goodFactors [5, 41] (by decide +kernel) (goodCons p5 g4_5 (goodCons p41 g4_41 (goodNil 4)))

private theorem g5_389 : Good 5 389 :=
  goodFactors [17, 19] (by decide +kernel) (goodCons p17 g4_17 (goodCons p19 g4_19 (goodNil 4)))

private theorem g5_557 : Good 5 557 :=
  goodFactors [7, 103] (by decide +kernel) (goodCons p7 g4_7 (goodCons p103 g4_103 (goodNil 4)))

private theorem g5_631 : Good 5 631 :=
  goodBase (base_of_rev_prime p631 ((show revbits 631 = 953 from by decide +kernel).symm ▸ p953)) 5

private theorem g5_937 : Good 5 937 :=
  goodBase (base_of_rev_prime p937 ((show revbits 937 = 599 from by decide +kernel).symm ▸ p599)) 5

private theorem g5_1381 : Good 5 1381 :=
  goodFactors [31, 43] (by decide +kernel) (goodCons p31 g4_31 (goodCons p43 g4_43 (goodNil 4)))

private theorem g5_161047 : Good 5 161047 :=
  goodFactors [5, 47653] (by decide +kernel) (goodCons p5 g4_5 (goodCons p47653 g4_47653 (goodNil 4)))

private theorem g5_193741 : Good 5 193741 :=
  goodFactors [5, 36697] (by decide +kernel) (goodCons p5 g4_5 (goodCons p36697 g4_36697 (goodNil 4)))

private theorem g5_209929 : Good 5 209929 :=
  goodFactors [5, 29527] (by decide +kernel) (goodCons p5 g4_5 (goodCons p29527 g4_29527 (goodNil 4)))

private theorem g5_654917 : Good 5 654917 :=
  goodFactors [37, 17989] (by decide +kernel) (goodCons p37 g4_37 (goodCons p17989 g4_17989 (goodNil 4)))

private theorem g5_730663 : Good 5 730663 :=
  goodFactors [7, 107, 1249] (by decide +kernel) (goodCons p7 g4_7 (goodCons p107 g4_107 (goodCons p1249 g4_1249 (goodNil 4))))

private theorem g6_5 : Good 6 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 6

private theorem g6_7 : Good 6 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 6

private theorem g6_11 : Good 6 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 6

private theorem g6_13 : Good 6 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 6

private theorem g6_17 : Good 6 17 :=
  goodBase (base_of_rev_prime p17 ((show revbits 17 = 17 from by decide +kernel).symm ▸ p17)) 6

private theorem g6_19 : Good 6 19 :=
  goodFactors [5, 5] (by decide +kernel) (goodCons p5 g5_5 (goodCons p5 g5_5 (goodNil 5)))

private theorem g6_23 : Good 6 23 :=
  goodBase (base_of_rev_prime p23 ((show revbits 23 = 29 from by decide +kernel).symm ▸ p29)) 6

private theorem g6_29 : Good 6 29 :=
  goodBase (base_of_rev_prime p29 ((show revbits 29 = 23 from by decide +kernel).symm ▸ p23)) 6

private theorem g6_37 : Good 6 37 :=
  goodBase (base_of_rev_prime p37 ((show revbits 37 = 41 from by decide +kernel).symm ▸ p41)) 6

private theorem g6_43 : Good 6 43 :=
  goodBase (base_of_rev_prime p43 ((show revbits 43 = 53 from by decide +kernel).symm ▸ p53)) 6

private theorem g6_53 : Good 6 53 :=
  goodBase (base_of_rev_prime p53 ((show revbits 53 = 43 from by decide +kernel).symm ▸ p43)) 6

private theorem g6_61 : Good 6 61 :=
  goodBase (base_of_rev_prime p61 ((show revbits 61 = 47 from by decide +kernel).symm ▸ p47)) 6

private theorem g6_71 : Good 6 71 :=
  goodBase (base_of_rev_prime p71 ((show revbits 71 = 113 from by decide +kernel).symm ▸ p113)) 6

private theorem g6_73 : Good 6 73 :=
  goodBase (base_of_rev_prime p73 ((show revbits 73 = 73 from by decide +kernel).symm ▸ p73)) 6

private theorem g6_97 : Good 6 97 :=
  goodBase (base_of_rev_prime p97 ((show revbits 97 = 67 from by decide +kernel).symm ▸ p67)) 6

private theorem g6_101 : Good 6 101 :=
  goodBase (base_of_rev_prime p101 ((show revbits 101 = 83 from by decide +kernel).symm ▸ p83)) 6

private theorem g6_103 : Good 6 103 :=
  goodFactors [5, 23] (by decide +kernel) (goodCons p5 g5_5 (goodCons p23 g5_23 (goodNil 5)))

private theorem g6_109 : Good 6 109 :=
  goodFactors [7, 13] (by decide +kernel) (goodCons p7 g5_7 (goodCons p13 g5_13 (goodNil 5)))

private theorem g6_113 : Good 6 113 :=
  goodBase (base_of_rev_prime p113 ((show revbits 113 = 71 from by decide +kernel).symm ▸ p71)) 6

private theorem g6_349 : Good 6 349 :=
  goodBase (base_of_rev_prime p349 ((show revbits 349 = 373 from by decide +kernel).symm ▸ p373)) 6

private theorem g6_521 : Good 6 521 :=
  goodBase (base_of_rev_prime p521 ((show revbits 521 = 577 from by decide +kernel).symm ▸ p577)) 6

private theorem g6_919 : Good 6 919 :=
  goodFactors [5, 11, 17] (by decide +kernel) (goodCons p5 g5_5 (goodCons p11 g5_11 (goodCons p17 g5_17 (goodNil 5))))

private theorem g6_1019 : Good 6 1019 :=
  goodFactors [5, 179] (by decide +kernel) (goodCons p5 g5_5 (goodCons p179 g5_179 (goodNil 5)))

private theorem g6_1987 : Good 6 1987 :=
  goodBase (base_of_rev_prime p1987 ((show revbits 1987 = 1567 from by decide +kernel).symm ▸ p1567)) 6

private theorem g6_4201 : Good 6 4201 :=
  goodBase (base_of_rev_prime p4201 ((show revbits 4201 = 4801 from by decide +kernel).symm ▸ p4801)) 6

private theorem g6_10651 : Good 6 10651 :=
  goodFactors [5, 5, 557] (by decide +kernel) (goodCons p5 g5_5 (goodCons p5 g5_5 (goodCons p557 g5_557 (goodNil 5))))

private theorem g6_32563 : Good 6 32563 :=
  goodFactors [19, 1381] (by decide +kernel) (goodCons p19 g5_19 (goodCons p1381 g5_1381 (goodNil 5)))

private theorem g6_44501 : Good 6 44501 :=
  goodFactors [113, 389] (by decide +kernel) (goodCons p113 g5_113 (goodCons p389 g5_389 (goodNil 5)))

private theorem g6_57709 : Good 6 57709 :=
  goodBase (base_of_rev_prime p57709 ((show revbits 57709 = 46727 from by decide +kernel).symm ▸ p46727)) 6

private theorem g6_524599 : Good 6 524599 :=
  goodFactors [5, 193741] (by decide +kernel) (goodCons p5 g5_5 (goodCons p193741 g5_193741 (goodNil 5)))

private theorem g6_2480447 : Good 6 2480447 :=
  goodFactors [7, 631, 937] (by decide +kernel) (goodCons p7 g5_7 (goodCons p631 g5_631 (goodCons p937 g5_937 (goodNil 5))))

private theorem g6_2538467 : Good 6 2538467 :=
  goodFactors [5, 654917] (by decide +kernel) (goodCons p5 g5_5 (goodCons p654917 g5_654917 (goodNil 5)))

private theorem g6_2835293 : Good 6 2835293 :=
  goodFactors [19, 161047] (by decide +kernel) (goodCons p19 g5_19 (goodCons p161047 g5_161047 (goodNil 5)))

private theorem g6_3202939 : Good 6 3202939 :=
  goodFactors [5, 730663] (by decide +kernel) (goodCons p5 g5_5 (goodCons p730663 g5_730663 (goodNil 5)))

private theorem g6_3493583 : Good 6 3493583 :=
  goodFactors [19, 209929] (by decide +kernel) (goodCons p19 g5_19 (goodCons p209929 g5_209929 (goodNil 5)))

private theorem g7_5 : Good 7 5 :=
  goodBase (base_of_rev_prime p5 ((show revbits 5 = 5 from by decide +kernel).symm ▸ p5)) 7

private theorem g7_7 : Good 7 7 :=
  goodBase (base_of_rev_prime p7 ((show revbits 7 = 7 from by decide +kernel).symm ▸ p7)) 7

private theorem g7_11 : Good 7 11 :=
  goodBase (base_of_rev_prime p11 ((show revbits 11 = 13 from by decide +kernel).symm ▸ p13)) 7

private theorem g7_13 : Good 7 13 :=
  goodBase (base_of_rev_prime p13 ((show revbits 13 = 11 from by decide +kernel).symm ▸ p11)) 7

private theorem g7_103 : Good 7 103 :=
  goodFactors [5, 23] (by decide +kernel) (goodCons p5 g6_5 (goodCons p23 g6_23 (goodNil 6)))

private theorem g7_107 : Good 7 107 :=
  goodBase (base_of_rev_prime p107 ((show revbits 107 = 107 from by decide +kernel).symm ▸ p107)) 7

private theorem g7_157 : Good 7 157 :=
  goodFactors [5, 37] (by decide +kernel) (goodCons p5 g6_5 (goodCons p37 g6_37 (goodNil 6)))

private theorem g7_181 : Good 7 181 :=
  goodBase (base_of_rev_prime p181 ((show revbits 181 = 173 from by decide +kernel).symm ▸ p173)) 7

private theorem g7_317 : Good 7 317 :=
  goodFactors [13, 29] (by decide +kernel) (goodCons p13 g6_13 (goodCons p29 g6_29 (goodNil 6)))

private theorem g7_347 : Good 7 347 :=
  goodFactors [19, 23] (by decide +kernel) (goodCons p19 g6_19 (goodCons p23 g6_23 (goodNil 6)))

private theorem g7_631 : Good 7 631 :=
  goodBase (base_of_rev_prime p631 ((show revbits 631 = 953 from by decide +kernel).symm ▸ p953)) 7

private theorem g7_647 : Good 7 647 :=
  goodFactors [17, 53] (by decide +kernel) (goodCons p17 g6_17 (goodCons p53 g6_53 (goodNil 6)))

private theorem g7_827 : Good 7 827 :=
  goodBase (base_of_rev_prime p827 ((show revbits 827 = 883 from by decide +kernel).symm ▸ p883)) 7

private theorem g7_1217 : Good 7 1217 :=
  goodBase (base_of_rev_prime p1217 ((show revbits 1217 = 1049 from by decide +kernel).symm ▸ p1049)) 7

private theorem g7_1327 : Good 7 1327 :=
  goodFactors [19, 103] (by decide +kernel) (goodCons p19 g6_19 (goodCons p103 g6_103 (goodNil 6)))

private theorem g7_1663 : Good 7 1663 :=
  goodFactors [5, 11, 37] (by decide +kernel) (goodCons p5 g6_5 (goodCons p11 g6_11 (goodCons p37 g6_37 (goodNil 6))))

private theorem g7_1933 : Good 7 1933 :=
  goodBase (base_of_rev_prime p1933 ((show revbits 1933 = 1423 from by decide +kernel).symm ▸ p1423)) 7

private theorem g7_1949 : Good 7 1949 :=
  goodBase (base_of_rev_prime p1949 ((show revbits 1949 = 1487 from by decide +kernel).symm ▸ p1487)) 7

private theorem g7_3343 : Good 7 3343 :=
  goodBase (base_of_rev_prime p3343 ((show revbits 3343 = 3851 from by decide +kernel).symm ▸ p3851)) 7

private theorem g7_4243 : Good 7 4243 :=
  goodFactors [7, 919] (by decide +kernel) (goodCons p7 g6_7 (goodCons p919 g6_919 (goodNil 6)))

private theorem g7_4691 : Good 7 4691 :=
  goodBase (base_of_rev_prime p4691 ((show revbits 4691 = 6473 from by decide +kernel).symm ▸ p6473)) 7

private theorem g7_5381 : Good 7 5381 :=
  goodFactors [53, 97] (by decide +kernel) (goodCons p53 g6_53 (goodCons p97 g6_97 (goodNil 6)))

private theorem g7_6121 : Good 7 6121 :=
  goodBase (base_of_rev_prime p6121 ((show revbits 6121 = 4861 from by decide +kernel).symm ▸ p4861)) 7

private theorem g7_6317 : Good 7 6317 :=
  goodFactors [5, 19, 61] (by decide +kernel) (goodCons p5 g6_5 (goodCons p19 g6_19 (goodCons p61 g6_61 (goodNil 6))))

private theorem g7_7577 : Good 7 7577 :=
  goodBase (base_of_rev_prime p7577 ((show revbits 7577 = 4919 from by decide +kernel).symm ▸ p4919)) 7

private theorem g7_8969 : Good 7 8969 :=
  goodFactors [5, 17, 109] (by decide +kernel) (goodCons p5 g6_5 (goodCons p17 g6_17 (goodCons p109 g6_109 (goodNil 6))))

private theorem g7_11399 : Good 7 11399 :=
  goodFactors [7, 29, 71] (by decide +kernel) (goodCons p7 g6_7 (goodCons p29 g6_29 (goodCons p71 g6_71 (goodNil 6))))

private theorem g7_13103 : Good 7 13103 :=
  goodBase (base_of_rev_prime p13103 ((show revbits 13103 = 15667 from by decide +kernel).symm ▸ p15667)) 7

private theorem g7_36241 : Good 7 36241 :=
  goodFactors [101, 349] (by decide +kernel) (goodCons p101 g6_101 (goodCons p349 g6_349 (goodNil 6)))

private theorem g7_46471 : Good 7 46471 :=
  goodBase (base_of_rev_prime p46471 ((show revbits 46471 = 57773 from by decide +kernel).symm ▸ p57773)) 7

private theorem g7_103049 : Good 7 103049 :=
  goodFactors [73, 1019] (by decide +kernel) (goodCons p73 g6_73 (goodCons p1019 g6_1019 (goodNil 6)))

private theorem g7_122167 : Good 7 122167 :=
  goodFactors [61, 1987] (by decide +kernel) (goodCons p61 g6_61 (goodCons p1987 g6_1987 (goodNil 6)))

private theorem g7_152219 : Good 7 152219 :=
  goodFactors [5, 44501] (by decide +kernel) (goodCons p5 g6_5 (goodCons p44501 g6_44501 (goodNil 6)))

private theorem g7_170363 : Good 7 170363 :=
  goodFactors [7, 32563] (by decide +kernel) (goodCons p7 g6_7 (goodCons p32563 g6_32563 (goodNil 6)))

private theorem g7_6944779 : Good 7 6944779 :=
  goodFactors [13, 524599] (by decide +kernel) (goodCons p13 g6_13 (goodCons p524599 g6_524599 (goodNil 6)))

private theorem g7_9112091 : Good 7 9112091 :=
  goodFactors [5, 2835293] (by decide +kernel) (goodCons p5 g6_5 (goodCons p2835293 g6_2835293 (goodNil 6)))

private theorem g7_11419493 : Good 7 11419493 :=
  goodFactors [5, 521, 4201] (by decide +kernel) (goodCons p5 g6_5 (goodCons p521 g6_521 (goodCons p4201 g6_4201 (goodNil 6))))

private theorem g7_13587047 : Good 7 13587047 :=
  goodFactors [13, 109, 10651] (by decide +kernel) (goodCons p13 g6_13 (goodCons p109 g6_109 (goodCons p10651 g6_10651 (goodNil 6))))

private theorem g7_14468119 : Good 7 14468119 :=
  goodFactors [29, 524599] (by decide +kernel) (goodCons p29 g6_29 (goodCons p524599 g6_524599 (goodNil 6)))

private theorem g7_15120943 : Good 7 15120943 :=
  goodFactors [5, 3202939] (by decide +kernel) (goodCons p5 g6_5 (goodCons p3202939 g6_3202939 (goodNil 6)))

private theorem g7_17207467 : Good 7 17207467 :=
  goodFactors [11, 2538467] (by decide +kernel) (goodCons p11 g6_11 (goodCons p2538467 g6_2538467 (goodNil 6)))

private theorem g7_18039583 : Good 7 18039583 :=
  goodFactors [5, 113, 57709] (by decide +kernel) (goodCons p5 g6_5 (goodCons p113 g6_113 (goodCons p57709 g6_57709 (goodNil 6))))

private theorem g7_18252859 : Good 7 18252859 :=
  goodFactors [5, 11, 524599] (by decide +kernel) (goodCons p5 g6_5 (goodCons p11 g6_11 (goodCons p524599 g6_524599 (goodNil 6))))

private theorem g7_19646813 : Good 7 19646813 :=
  goodFactors [7, 3493583] (by decide +kernel) (goodCons p7 g6_7 (goodCons p3493583 g6_3493583 (goodNil 6)))

private theorem g7_20586017 : Good 7 20586017 :=
  goodFactors [7, 2480447] (by decide +kernel) (goodCons p7 g6_7 (goodCons p2480447 g6_2480447 (goodNil 6)))

private theorem g7_24664117 : Good 7 24664117 :=
  goodFactors [43, 524599] (by decide +kernel) (goodCons p43 g6_43 (goodCons p524599 g6_524599 (goodNil 6)))

private theorem g8_35943373 : Good 8 35943373 :=
  goodFactors [5, 827, 11399] (by decide +kernel) (goodCons p5 g7_5 (goodCons p827 g7_827 (goodCons p11399 g7_11399 (goodNil 7))))

private theorem g8_41743259 : Good 8 41743259 :=
  goodFactors [5, 11419493] (by decide +kernel) (goodCons p5 g7_5 (goodCons p11419493 g7_11419493 (goodNil 7)))

private theorem g8_49646287 : Good 8 49646287 :=
  goodFactors [7, 9112091] (by decide +kernel) (goodCons p7 g7_7 (goodCons p9112091 g7_9112091 (goodNil 7)))

private theorem g8_59061173 : Good 8 59061173 :=
  goodFactors [5, 9112091] (by decide +kernel) (goodCons p5 g7_5 (goodCons p9112091 g7_9112091 (goodNil 7)))

private theorem g8_61894177 : Good 8 61894177 :=
  goodFactors [5, 6944779] (by decide +kernel) (goodCons p5 g7_5 (goodCons p6944779 g7_6944779 (goodNil 7)))

private theorem g8_69850243 : Good 8 69850243 :=
  goodFactors [7, 14468119] (by decide +kernel) (goodCons p7 g7_7 (goodCons p14468119 g7_14468119 (goodNil 7)))

private theorem g8_71556643 : Good 8 71556643 :=
  goodFactors [5, 103, 317, 631] (by decide +kernel) (goodCons p5 g7_5 (goodCons p103 g7_103 (goodCons p317 g7_317 (goodCons p631 g7_631 (goodNil 7)))))

private theorem g8_73120477 : Good 8 73120477 :=
  goodFactors [5, 19646813] (by decide +kernel) (goodCons p5 g7_5 (goodCons p19646813 g7_19646813 (goodNil 7)))

private theorem g8_75820247 : Good 8 75820247 :=
  goodFactors [5, 24664117] (by decide +kernel) (goodCons p5 g7_5 (goodCons p24664117 g7_24664117 (goodNil 7)))

private theorem g8_77023123 : Good 8 77023123 :=
  goodFactors [7, 15120943] (by decide +kernel) (goodCons p7 g7_7 (goodCons p15120943 g7_15120943 (goodNil 7)))

private theorem g8_81114577 : Good 8 81114577 :=
  goodFactors [5, 1933, 7577] (by decide +kernel) (goodCons p5 g7_5 (goodCons p1933 g7_1933 (goodCons p7577 g7_7577 (goodNil 7))))

private theorem g8_81615631 : Good 8 81615631 :=
  goodFactors [7, 18039583] (by decide +kernel) (goodCons p7 g7_7 (goodCons p18039583 g7_18039583 (goodNil 7)))

private theorem g8_86723107 : Good 8 86723107 :=
  goodFactors [5, 20586017] (by decide +kernel) (goodCons p5 g7_5 (goodCons p20586017 g7_20586017 (goodNil 7)))

private theorem g8_94993831 : Good 8 94993831 :=
  goodFactors [7, 17207467] (by decide +kernel) (goodCons p7 g7_7 (goodCons p17207467 g7_17207467 (goodNil 7)))

private theorem g8_100780417 : Good 8 100780417 :=
  goodFactors [5, 13587047] (by decide +kernel) (goodCons p5 g7_5 (goodCons p13587047 g7_13587047 (goodNil 7)))

private theorem g8_106265713 : Good 8 106265713 :=
  goodFactors [5, 1663, 8969] (by decide +kernel) (goodCons p5 g7_5 (goodCons p1663 g7_1663 (goodCons p8969 g7_8969 (goodNil 7))))

private theorem g8_106412539 : Good 8 106412539 :=
  goodFactors [5, 647, 36241] (by decide +kernel) (goodCons p5 g7_5 (goodCons p647 g7_647 (goodCons p36241 g7_36241 (goodNil 7))))

private theorem g8_109174943 : Good 8 109174943 :=
  goodFactors [7, 181, 103049] (by decide +kernel) (goodCons p7 g7_7 (goodCons p181 g7_181 (goodCons p103049 g7_103049 (goodNil 7))))

private theorem g8_111290623 : Good 8 111290623 :=
  goodFactors [5, 157, 170363] (by decide +kernel) (goodCons p5 g7_5 (goodCons p157 g7_157 (goodCons p170363 g7_170363 (goodNil 7))))

private theorem g8_112997099 : Good 8 112997099 :=
  goodFactors [7, 347, 46471] (by decide +kernel) (goodCons p7 g7_7 (goodCons p347 g7_347 (goodCons p46471 g7_46471 (goodNil 7))))

private theorem g8_113597711 : Good 8 113597711 :=
  goodFactors [5, 4691, 5381] (by decide +kernel) (goodCons p5 g7_5 (goodCons p4691 g7_4691 (goodCons p5381 g7_5381 (goodNil 7))))

private theorem g8_119883893 : Good 8 119883893 :=
  goodFactors [5, 18252859] (by decide +kernel) (goodCons p5 g7_5 (goodCons p18252859 g7_18252859 (goodNil 7)))

private theorem g8_120412013 : Good 8 120412013 :=
  goodFactors [5, 157, 122167] (by decide +kernel) (goodCons p5 g7_5 (goodCons p157 g7_157 (goodCons p122167 g7_122167 (goodNil 7))))

private theorem g8_120677399 : Good 8 120677399 :=
  goodFactors [7, 1327, 13103] (by decide +kernel) (goodCons p7 g7_7 (goodCons p1327 g7_1327 (goodCons p13103 g7_13103 (goodNil 7))))

private theorem g8_123005431 : Good 8 123005431 :=
  goodFactors [11, 11419493] (by decide +kernel) (goodCons p11 g7_11 (goodCons p11419493 g7_11419493 (goodNil 7)))

private theorem g8_123482719 : Good 8 123482719 :=
  goodFactors [11, 1949, 6121] (by decide +kernel) (goodCons p11 g7_11 (goodCons p1949 g7_1949 (goodCons p6121 g7_6121 (goodNil 7))))

private theorem g8_124358657 : Good 8 124358657 :=
  goodFactors [13, 1217, 4243] (by decide +kernel) (goodCons p13 g7_13 (goodCons p1217 g7_1217 (goodCons p4243 g7_4243 (goodNil 7))))

private theorem g8_128919187 : Good 8 128919187 :=
  goodFactors [5, 3343, 6317] (by decide +kernel) (goodCons p5 g7_5 (goodCons p3343 g7_3343 (goodCons p6317 g7_6317 (goodNil 7))))

private theorem g8_133672603 : Good 8 133672603 :=
  goodFactors [7, 107, 152219] (by decide +kernel) (goodCons p7 g7_7 (goodCons p107 g7_107 (goodCons p152219 g7_152219 (goodNil 7))))

set_option maxRecDepth 12000 in
theorem good_leaf (p : ℕ) (hp : p.Prime) (h : A235146Numeric.leaf p = true) : Good 8 p := by
  have hmem : p ∈ A235146Numeric.candidates := List.contains_iff_mem.mp h
  simp only [A235146Numeric.candidates, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g8_35943373
  · have h := (Nat.dvd_prime hp).mp (show 907 ∣ 36380677 from ⟨40111, rfl⟩)
    omega
  · exact g8_41743259
  · have h := (Nat.dvd_prime hp).mp (show 109 ∣ 46681757 from ⟨428273, rfl⟩)
    omega
  · exact g8_49646287
  · have h := (Nat.dvd_prime hp).mp (show 103 ∣ 57967267 from ⟨562789, rfl⟩)
    omega
  · exact g8_59061173
  · have h := (Nat.dvd_prime hp).mp (show 131 ∣ 59742157 from ⟨456047, rfl⟩)
    omega
  · exact g8_61894177
  · exact g8_69850243
  · have h := (Nat.dvd_prime hp).mp (show 227 ∣ 70752949 from ⟨311687, rfl⟩)
    omega
  · exact g8_71556643
  · exact g8_73120477
  · exact g8_75820247
  · exact g8_77023123
  · have h := (Nat.dvd_prime hp).mp (show 251 ∣ 78827303 from ⟨314053, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 101 ∣ 79235813 from ⟨784513, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2971 ∣ 79554467 from ⟨26777, rfl⟩)
    omega
  · exact g8_81114577
  · exact g8_81615631
  · have h := (Nat.dvd_prime hp).mp (show 4933 ∣ 82376167 from ⟨16699, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 227 ∣ 83172119 from ⟨366397, rfl⟩)
    omega
  · exact g8_86723107
  · exact g8_94993831
  · have h := (Nat.dvd_prime hp).mp (show 5237 ∣ 95266267 from ⟨18191, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 4463 ∣ 96217817 from ⟨21559, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 479 ∣ 98097763 from ⟨204797, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1723 ∣ 98895031 from ⟨57397, rfl⟩)
    omega
  · exact g8_100780417
  · have h := (Nat.dvd_prime hp).mp (show 293 ∣ 105035519 from ⟨358483, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 167 ∣ 106089589 from ⟨635267, rfl⟩)
    omega
  · exact g8_106265713
  · exact g8_106412539
  · have h := (Nat.dvd_prime hp).mp (show 251 ∣ 106890107 from ⟨425857, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 2543 ∣ 107373089 from ⟨42223, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 6427 ∣ 108044297 from ⟨16811, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 443 ∣ 108093329 from ⟨244003, rfl⟩)
    omega
  · exact g8_109174943
  · have h := (Nat.dvd_prime hp).mp (show 101 ∣ 109306543 from ⟨1082243, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 193 ∣ 110046863 from ⟨570191, rfl⟩)
    omega
  · exact g8_111290623
  · have h := (Nat.dvd_prime hp).mp (show 887 ∣ 111729181 from ⟨125963, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 251 ∣ 112771037 from ⟨449287, rfl⟩)
    omega
  · exact g8_112997099
  · exact g8_113597711
  · have h := (Nat.dvd_prime hp).mp (show 193 ∣ 115547363 from ⟨598691, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 199 ∣ 116713699 from ⟨586501, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 1483 ∣ 118849103 from ⟨80141, rfl⟩)
    omega
  · exact g8_119883893
  · exact g8_120412013
  · exact g8_120677399
  · exact g8_123005431
  · have h := (Nat.dvd_prime hp).mp (show 1181 ∣ 123099173 from ⟨104233, rfl⟩)
    omega
  · exact g8_123482719
  · exact g8_124358657
  · have h := (Nat.dvd_prime hp).mp (show 3709 ∣ 124425823 from ⟨33547, rfl⟩)
    omega
  · have h := (Nat.dvd_prime hp).mp (show 10853 ∣ 128488667 from ⟨11839, rfl⟩)
    omega
  · exact g8_128919187
  · exact g8_133672603

end A235146Leaves

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a235146.main) := by
  apply A235146Chain.disproof_of_prime_check
  intro p hbound hp hchain
  apply A235146Leaves.good_leaf p hp
  apply A235146Enumeration.leaf_of_chain A235146Fast.reverse A235146Numeric.leaf
    (fun _ h => A235146Fast.reverse_eq h) A235146Numeric.seed_scan hchain
  change p ≤ 133819378
  omega
