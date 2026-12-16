import OMAStatements.S_oeis_a300219

-- Problem: A300219 (n^2 = x^2 + y^2 + z^2 + w^2 with z <= w, x and 4x - 3y powers of 4)
-- Upstream: statements/oeis-a300219.lean (declaration OMA.S_oeis_a300219.main)
-- Credit: @Coglizer
--
-- Disproof. The second clause says a(n) = 1 exactly when n = 4^k * m with
-- m in {1, 2, 3, 5, 15, 37, 83, 263}. But a(11378) = 1, with the single tuple
-- (4096, 5120, 4658, 8048): 4096 = 4^6, 4 * 4096 - 3 * 5120 = 1024 = 4^5 and
-- 4096^2 + 5120^2 + 4658^2 + 8048^2 = 11378^2. Since 11378 = 2 mod 4, it is not 4^k * m.
--
-- Uniqueness: x = 4^j <= 11378 and 4x - 3y = 4^i leave 35 pairs (x, y). For 34 of them
-- M = 11378^2 - x^2 - y^2 is not a sum of two squares (M = 3 mod 4, or a prime q = 3 mod 4
-- divides M to an odd power). For (4096, 5120), M = 4 * 21616817 forces z = 2a, w = 2b with
-- a^2 + b^2 = 21616817, and a search over a < 3288 leaves only (2329, 4024).

namespace A300219

open OMA.S_oeis_a300219

lemma sqmod (a : ℕ) : ∃ t, a ^ 2 = 4 * t + a % 2 := by
  obtain ⟨q, hq | hq⟩ : ∃ q, a = 2 * q ∨ a = 2 * q + 1 := ⟨a / 2, by omega⟩
  · exact ⟨q * q, by subst hq; have : 2 * q % 2 = 0 := by omega
                     rw [this]; ring⟩
  · exact ⟨q * q + q, by subst hq; have : (2 * q + 1) % 2 = 1 := by omega
                         rw [this]; ring⟩

/-- A sum of two squares is not `3` mod `4`. -/
lemma mod4 (z w M : ℕ) (h : z ^ 2 + w ^ 2 = M) (hM : M % 4 = 3) : False := by
  obtain ⟨t1, e1⟩ := sqmod z
  obtain ⟨t2, e2⟩ := sqmod w
  rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
  rcases Nat.mod_two_eq_zero_or_one w with hw | hw <;>
  rw [hz] at e1 <;> rw [hw] at e2 <;> omega

/-- A prime `q = 3 mod 4` dividing a sum of two squares divides both terms. -/
lemma dvd_both (q : ℕ) (hq : q.Prime) (hq4 : q % 4 = 3) (z w : ℕ) (hd : q ∣ z ^ 2 + w ^ 2) :
    q ∣ z ∧ q ∣ w := by
  have hfact : Fact q.Prime := ⟨hq⟩
  have h0 : ((z : ZMod q)) ^ 2 + (w : ZMod q) ^ 2 = 0 := by
    have : ((z ^ 2 + w ^ 2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).2 hd
    push_cast at this
    exact this
  have hw : (w : ZMod q) = 0 := by
    by_contra hne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hne (eq_neg_of_add_eq_zero_left h0) hq4
  have hz : (z : ZMod q) = 0 := by
    rw [hw] at h0
    simpa using h0
  exact ⟨(ZMod.natCast_eq_zero_iff z q).1 hz, (ZMod.natCast_eq_zero_iff w q).1 hw⟩

/-- A prime `q = 3 mod 4` divides a sum of two squares to an even power. -/
lemma obs (q : ℕ) (hq : q.Prime) (hq4 : q % 4 = 3) :
    ∀ (t z w M : ℕ), z ^ 2 + w ^ 2 = M → q ^ (2 * t + 1) ∣ M → ¬ q ^ (2 * t + 2) ∣ M → False := by
  intro t
  induction t with
  | zero =>
    intro z w M h hd hnd
    have hd' : q ∣ z ^ 2 + w ^ 2 := by rw [h]; simpa using hd
    obtain ⟨dz, dw⟩ := dvd_both q hq hq4 z w hd'
    apply hnd
    rw [← h]
    exact dvd_add (pow_dvd_pow_of_dvd dz 2) (pow_dvd_pow_of_dvd dw 2)
  | succ t ih =>
    intro z w M h hd hnd
    have hd' : q ∣ z ^ 2 + w ^ 2 := by
      rw [h]; exact dvd_trans (dvd_pow_self q (by omega)) hd
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := dvd_both q hq hq4 z w hd'
    have hM : M = q ^ 2 * (a ^ 2 + b ^ 2) := by rw [← h]; ring
    have hqpos : 0 < q ^ 2 := pow_pos hq.pos 2
    apply ih a b (a ^ 2 + b ^ 2) rfl
    · have e : q ^ (2 * (t + 1) + 1) = q ^ 2 * q ^ (2 * t + 1) := by ring
      rw [hM, e] at hd
      exact (Nat.mul_dvd_mul_iff_left hqpos).1 hd
    · intro hc
      apply hnd
      have e : q ^ (2 * (t + 1) + 2) = q ^ 2 * q ^ (2 * t + 2) := by ring
      rw [hM, e]
      exact Nat.mul_dvd_mul_left _ hc

lemma no_0_0 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129458882) : False :=
  obs 751 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_0_1 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129458883) : False :=
  mod4 z w _ h (by norm_num)

lemma no_1_0 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129458843) : False :=
  mod4 z w _ h (by norm_num)

lemma no_1_1 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129458852) : False :=
  obs 31 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_1_2 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129458868) : False :=
  obs 3 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_2_0 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129458187) : False :=
  mod4 z w _ h (by norm_num)

lemma no_2_1 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129458228) : False :=
  obs 103 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_2_2 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129458372) : False :=
  obs 479 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_2_3 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129458628) : False :=
  obs 3 (by norm_num) (by norm_num) 1 z w _ h (by norm_num) (by norm_num)

lemma no_3_0 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129447563) : False :=
  mod4 z w _ h (by norm_num)

lemma no_3_1 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129447732) : False :=
  obs 3 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_3_2 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129448388) : False :=
  obs 631 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_3_3 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129450692) : False :=
  obs 7 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_3_4 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129454788) : False :=
  obs 3 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_4_0 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129277067) : False :=
  mod4 z w _ h (by norm_num)

lemma no_4_1 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129277748) : False :=
  obs 19 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_4_2 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129280452) : False :=
  obs 3 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_4_3 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129290948) : False :=
  obs 59 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_4_4 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129327812) : False :=
  obs 1879 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_4_5 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 129393348) : False :=
  obs 3 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_5_0 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 126547083) : False :=
  mod4 z w _ h (by norm_num)

lemma no_5_1 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 126549812) : False :=
  obs 31 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_5_2 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 126560708) : False :=
  obs 887 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_5_3 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 126603972) : False :=
  obs 11 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_5_4 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 126771908) : False :=
  obs 127 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_5_5 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 127361732) : False :=
  obs 1847 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_5_6 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 128410308) : False :=
  obs 31 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_6_0 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 82859147) : False :=
  mod4 z w _ h (by norm_num)

lemma no_6_1 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 82870068) : False :=
  obs 3 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_6_2 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 82913732) : False :=
  obs 11 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_6_3 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 83088068) : False :=
  obs 7 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_6_4 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 83780292) : False :=
  obs 3 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_6_6 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 95904452) : False :=
  obs 7 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

lemma no_6_7 (z w : ℕ) (h : z ^ 2 + w ^ 2 = 112681668) : False :=
  obs 3 (by norm_num) (by norm_num) 0 z w _ h (by norm_num) (by norm_num)

/-- One binary step of a candidate integer square root. -/
def bstep (r w b : ℕ) : ℕ := cond (Nat.ble ((w + b) * (w + b)) r) (w + b) w

/-- Candidate square root, 13 binary steps. Used only through the certificate `notSqB`. -/
def bs13 (r : ℕ) : ℕ :=
  bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r
    (bstep r (bstep r (bstep r 0 4096) 2048) 1024) 512) 256) 128) 64) 32) 16) 8) 4) 2) 1

/-- Certificate that `m` is not a square: `k ^ 2 < m < (k + 1) ^ 2`. -/
def notSqB (k m : ℕ) : Bool := Nat.blt (k * k) m && Nat.blt m ((k + 1) * (k + 1))

lemma notSq_sound (k m u : ℕ) (h : notSqB k m = true) (hm : u * u = m) : False := by
  unfold notSqB at h
  rw [Bool.and_eq_true] at h
  have h1 : k * k < m := Nat.le_of_ble_eq_true h.1
  have h2 : m < (k + 1) * (k + 1) := Nat.le_of_ble_eq_true h.2
  rw [← hm] at h1 h2
  have a1 : k < u := by
    by_contra hh
    have := Nat.mul_le_mul (not_lt.1 hh) (not_lt.1 hh)
    omega
  have a2 : u < k + 1 := by
    by_contra hh
    have := Nat.mul_le_mul (not_lt.1 hh) (not_lt.1 hh)
    omega
  omega

/-- For `a < 3288`, `21616817 - a ^ 2` is a square only at `a = 2329`. -/
def chk : Bool :=
  (List.range 3288).all fun a =>
    Nat.beq a 2329 || notSqB (bs13 (21616817 - a * a)) (21616817 - a * a)

set_option maxRecDepth 100000 in
lemma chk_true : chk = true := by decide +kernel

lemma prime_case (a b : ℕ) (hab : a ≤ b) (h : a * a + b * b = 21616817) : a = 2329 ∧ b = 4024 := by
  have ha : a < 3288 := by
    by_contra hh
    have h1 := Nat.mul_le_mul (not_lt.1 hh) (not_lt.1 hh)
    have h2 := Nat.mul_le_mul hab hab
    omega
  have hc := chk_true
  unfold chk at hc
  simp only [List.all_eq_true, List.mem_range] at hc
  have hca := hc a ha
  rw [Bool.or_eq_true] at hca
  rcases hca with hca | hca
  · have e : a = 2329 := Nat.eq_of_beq_eq_true hca
    subst e
    refine ⟨rfl, ?_⟩
    have hb : b * b = 4024 * 4024 := by omega
    exact Nat.mul_self_inj.1 hb
  · exfalso
    exact notSq_sound _ _ b hca (by omega)

lemma good (z w : ℕ) (hzw : z ≤ w) (h : z ^ 2 + w ^ 2 = 86467268) : z = 4658 ∧ w = 8048 := by
  obtain ⟨t1, e1⟩ := sqmod z
  obtain ⟨t2, e2⟩ := sqmod w
  have hz : z % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
    rcases Nat.mod_two_eq_zero_or_one w with hw | hw <;>
    rw [hz] at e1 <;> rw [hw] at e2 <;> omega
  have hw : w % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz <;>
    rcases Nat.mod_two_eq_zero_or_one w with hw | hw <;>
    rw [hz] at e1 <;> rw [hw] at e2 <;> omega
  obtain ⟨a, rfl⟩ : ∃ a, z = 2 * a := ⟨z / 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, w = 2 * b := ⟨w / 2, by omega⟩
  have h' : a * a + b * b = 21616817 := by
    have : 4 * (a * a + b * b) = 86467268 := by rw [← h]; ring
    omega
  obtain ⟨ea, eb⟩ := prime_case a b (by omega) h'
  subst ea; subst eb
  exact ⟨rfl, rfl⟩

lemma only (x y z w : ℕ) (hsum : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 11378 ^ 2) (hzw : z ≤ w)
    (hx : ∃ j : ℕ, x = 4 ^ j) (hy : ∃ j : ℕ, 4 * (x : ℤ) - 3 * y = 4 ^ j) :
    x = 4096 ∧ y = 5120 ∧ z = 4658 ∧ w = 8048 := by
  obtain ⟨j, rfl⟩ := hx
  obtain ⟨i, hi⟩ := hy
  have hxn : 4 ^ j ≤ 11378 := by
    by_contra hh
    have := Nat.pow_lt_pow_left (not_le.1 hh) (show (2 : ℕ) ≠ 0 by norm_num)
    omega
  have hj : j < 7 := by
    by_contra hh
    have := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (not_lt.1 hh)
    norm_num at this
    omega
  have hy0 : (0 : ℤ) ≤ (y : ℤ) := Int.natCast_nonneg y
  have hi2 : i < j + 2 := by
    by_contra hh
    have h1 : (4 : ℤ) ^ (j + 2) ≤ 4 ^ i := pow_le_pow_right₀ (by norm_num) (not_lt.1 hh)
    have h2 : (4 : ℤ) ^ (j + 2) = 16 * 4 ^ j := by ring
    have h3 : (0 : ℤ) < 4 ^ j := by positivity
    push_cast at hi
    linarith
  interval_cases j <;> interval_cases i
  · have hyv : y = 1 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129458882 := by
      norm_num at hsum ⊢
      omega
    exact (no_0_0 z w hM).elim
  · have hyv : y = 0 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129458883 := by
      norm_num at hsum ⊢
      omega
    exact (no_0_1 z w hM).elim
  · have hyv : y = 5 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129458843 := by
      norm_num at hsum ⊢
      omega
    exact (no_1_0 z w hM).elim
  · have hyv : y = 4 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129458852 := by
      norm_num at hsum ⊢
      omega
    exact (no_1_1 z w hM).elim
  · have hyv : y = 0 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129458868 := by
      norm_num at hsum ⊢
      omega
    exact (no_1_2 z w hM).elim
  · have hyv : y = 21 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129458187 := by
      norm_num at hsum ⊢
      omega
    exact (no_2_0 z w hM).elim
  · have hyv : y = 20 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129458228 := by
      norm_num at hsum ⊢
      omega
    exact (no_2_1 z w hM).elim
  · have hyv : y = 16 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129458372 := by
      norm_num at hsum ⊢
      omega
    exact (no_2_2 z w hM).elim
  · have hyv : y = 0 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129458628 := by
      norm_num at hsum ⊢
      omega
    exact (no_2_3 z w hM).elim
  · have hyv : y = 85 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129447563 := by
      norm_num at hsum ⊢
      omega
    exact (no_3_0 z w hM).elim
  · have hyv : y = 84 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129447732 := by
      norm_num at hsum ⊢
      omega
    exact (no_3_1 z w hM).elim
  · have hyv : y = 80 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129448388 := by
      norm_num at hsum ⊢
      omega
    exact (no_3_2 z w hM).elim
  · have hyv : y = 64 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129450692 := by
      norm_num at hsum ⊢
      omega
    exact (no_3_3 z w hM).elim
  · have hyv : y = 0 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129454788 := by
      norm_num at hsum ⊢
      omega
    exact (no_3_4 z w hM).elim
  · have hyv : y = 341 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129277067 := by
      norm_num at hsum ⊢
      omega
    exact (no_4_0 z w hM).elim
  · have hyv : y = 340 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129277748 := by
      norm_num at hsum ⊢
      omega
    exact (no_4_1 z w hM).elim
  · have hyv : y = 336 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129280452 := by
      norm_num at hsum ⊢
      omega
    exact (no_4_2 z w hM).elim
  · have hyv : y = 320 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129290948 := by
      norm_num at hsum ⊢
      omega
    exact (no_4_3 z w hM).elim
  · have hyv : y = 256 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129327812 := by
      norm_num at hsum ⊢
      omega
    exact (no_4_4 z w hM).elim
  · have hyv : y = 0 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 129393348 := by
      norm_num at hsum ⊢
      omega
    exact (no_4_5 z w hM).elim
  · have hyv : y = 1365 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 126547083 := by
      norm_num at hsum ⊢
      omega
    exact (no_5_0 z w hM).elim
  · have hyv : y = 1364 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 126549812 := by
      norm_num at hsum ⊢
      omega
    exact (no_5_1 z w hM).elim
  · have hyv : y = 1360 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 126560708 := by
      norm_num at hsum ⊢
      omega
    exact (no_5_2 z w hM).elim
  · have hyv : y = 1344 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 126603972 := by
      norm_num at hsum ⊢
      omega
    exact (no_5_3 z w hM).elim
  · have hyv : y = 1280 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 126771908 := by
      norm_num at hsum ⊢
      omega
    exact (no_5_4 z w hM).elim
  · have hyv : y = 1024 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 127361732 := by
      norm_num at hsum ⊢
      omega
    exact (no_5_5 z w hM).elim
  · have hyv : y = 0 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 128410308 := by
      norm_num at hsum ⊢
      omega
    exact (no_5_6 z w hM).elim
  · have hyv : y = 5461 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 82859147 := by
      norm_num at hsum ⊢
      omega
    exact (no_6_0 z w hM).elim
  · have hyv : y = 5460 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 82870068 := by
      norm_num at hsum ⊢
      omega
    exact (no_6_1 z w hM).elim
  · have hyv : y = 5456 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 82913732 := by
      norm_num at hsum ⊢
      omega
    exact (no_6_2 z w hM).elim
  · have hyv : y = 5440 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 83088068 := by
      norm_num at hsum ⊢
      omega
    exact (no_6_3 z w hM).elim
  · have hyv : y = 5376 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 83780292 := by
      norm_num at hsum ⊢
      omega
    exact (no_6_4 z w hM).elim
  · have hyv : y = 5120 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 86467268 := by
      norm_num at hsum ⊢
      omega
    obtain ⟨ez, ew⟩ := good z w hzw hM
    exact ⟨by norm_num, rfl, ez, ew⟩
  · have hyv : y = 4096 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 95904452 := by
      norm_num at hsum ⊢
      omega
    exact (no_6_6 z w hM).elim
  · have hyv : y = 0 := by
      norm_num at hi
      omega
    subst hyv
    have hM : z ^ 2 + w ^ 2 = 112681668 := by
      norm_num at hsum ⊢
      omega
    exact (no_6_7 z w hM).elim

lemma a_eq : a 11378 = 1 := by
  classical
  have hset : ((Finset.range (11378 + 1) ×ˢ Finset.range (11378 + 1) ×ˢ Finset.range (11378 + 1) ×ˢ
      Finset.range (11378 + 1)).filter
      fun t : ℕ × ℕ × ℕ × ℕ => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = 11378 ^ 2 ∧
        t.2.2.1 ≤ t.2.2.2 ∧ (∃ j : ℕ, t.1 = 4 ^ j) ∧
        (∃ j : ℕ, 4 * (t.1 : ℤ) - 3 * t.2.1 = 4 ^ j)) =
      {((4096 : ℕ), (5120 : ℕ), (4658 : ℕ), (8048 : ℕ))} := by
    ext ⟨x, y, z, w⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨-, hsum, hzw, hx, hy⟩
      exact only x y z w hsum hzw hx hy
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num, by norm_num,
        ⟨6, by norm_num⟩, ⟨5, by norm_num⟩⟩
  unfold a
  convert Finset.card_singleton ((4096 : ℕ), (5120 : ℕ), (4658 : ℕ), (8048 : ℕ)) using 2

end A300219

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a300219.main) := by
  rintro ⟨-, h2, -⟩
  obtain ⟨k, m, hm, hk⟩ := (h2 11378 (by norm_num)).1 A300219.a_eq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases k with _ | k
  · rw [pow_zero, one_mul] at hk
    omega
  · have e : 4 ^ (k + 1) * m = 4 * (4 ^ k * m) := by ring
    omega
