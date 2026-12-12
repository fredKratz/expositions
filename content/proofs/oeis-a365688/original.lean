import OMAStatements.S_oeis_a365688
import Mathlib

namespace OMA.P_oeis_a365688

/-- An odd prime dividing u^4 + y^4 but not u is 1 mod 8. -/
lemma prime_one_mod8 (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (u y : ℕ)
    (hd : q ∣ u ^ 4 + y ^ 4) (hu : ¬ q ∣ u) : q % 8 = 1 := by
  haveI := Fact.mk hq
  haveI : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le (Ne.symm hq2)⟩
  have h0 : (u : ZMod q) ^ 4 + (y : ZMod q) ^ 4 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (u ^ 4 + y ^ 4) q).mpr hd
  have hu0 : (u : ZMod q) ≠ 0 := fun h => hu ((ZMod.natCast_eq_zero_iff u q).mp h)
  have hy0 : (y : ZMod q) ≠ 0 := fun h => hu0 (by simpa [h] using h0)
  have hz : ((u : ZMod q) / y) ^ 4 = -1 := by
    rw [div_pow, eq_neg_of_add_eq_zero_left h0, neg_div, div_self (pow_ne_zero 4 hy0)]
  have hord : orderOf ((u : ZMod q) / y) = 2 ^ (2 + 1) := orderOf_eq_prime_pow
    (by rw [show (2 : ℕ) ^ 2 = 4 from rfl, hz]; exact ZMod.neg_one_ne_one)
    (by rw [show (2 : ℕ) ^ (2 + 1) = 4 * 2 from rfl, pow_mul, hz]; norm_num)
  have := hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (div_ne_zero hu0 hy0))
  norm_num at this
  have := hq.two_le
  omega

/-- Key lemma: an odd factor A of u^4 + y^4 whose cofactor shares no prime with A, u, y
is 1 mod 8. -/
lemma key : ∀ A : ℕ, Odd A → ∀ B u y : ℕ, A * B = u ^ 4 + y ^ 4 →
    (∀ q : ℕ, q.Prime → q ∣ A → q ∣ B → q ∣ u → q ∣ y → False) → A % 8 = 1 := by
  intro A
  induction A using Nat.strong_induction_on with
  | _ A ih =>
  intro hA B u y h hc
  by_cases hA1 : A = 1
  · simp [hA1]
  obtain ⟨q, hq, A', rfl⟩ := Nat.exists_prime_and_dvd hA1
  have hq2 : q ≠ 2 := by rintro rfl; rw [Nat.odd_iff] at hA; omega
  have hA' := (Nat.odd_mul.mp hA).2
  have hd : q ∣ u ^ 4 + y ^ 4 := ⟨A' * B, by rw [← h]; ring⟩
  have := hq.two_le
  by_cases hu : q ∣ u
  · have hy : q ∣ y := hq.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_pow hu (by norm_num))).mp hd)
    have hB : ¬ q ∣ B := fun hB => hc q hq (dvd_mul_right _ _) hB hu hy
    obtain ⟨u', rfl⟩ := hu
    obtain ⟨y', rfl⟩ := hy
    obtain ⟨A'', hA''⟩ : q ^ 4 ∣ q * A' :=
      (Nat.Coprime.pow_left 4 ((Nat.Prime.coprime_iff_not_dvd hq).mpr hB)).dvd_of_dvd_mul_right
        ⟨u' ^ 4 + y' ^ 4, by rw [h]; ring⟩
    have hodd : Odd A'' := (Nat.odd_mul.mp (hA'' ▸ hA)).2
    have hr := ih A'' (by rw [hA'']; nlinarith [Nat.one_lt_pow (by norm_num : 4 ≠ 0) hq.one_lt, hodd.pos])
      hodd B u' y' (Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 4) (by rw [← mul_assoc, ← hA'', h]; ring))
      (fun p hp h1 h2 h3 h4 => hc p hp (hA'' ▸ h1.mul_left _) h2 (h3.mul_left _) (h4.mul_left _))
    have : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by
      have := hq.eq_two_or_odd.resolve_left hq2; omega
    rw [hA'', Nat.mul_mod, Nat.pow_mod, hr]
    rcases this with h8 | h8 | h8 | h8 <;> rw [h8]
  · have hr := ih A' (by nlinarith [hA'.pos]) hA' (B * q) u y (by rw [← h]; ring)
      (fun p hp h1 h2 h3 h4 => (hp.dvd_mul.mp h2).elim (fun hB => hc p hp (h1.mul_left _) hB h3 h4)
        (fun hpq => hu ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq ▸ h3)))
    rw [Nat.mul_mod, prime_one_mod8 q hq hq2 u y hd hu, hr]

lemma pow4_mod16 (x : ℕ) : (x % 2 = 0 ∧ x ^ 4 % 16 = 0) ∨ (x % 2 = 1 ∧ x ^ 4 % 16 = 1) := by
  rw [Nat.pow_mod, show x % 2 = x % 16 % 2 by omega]
  have := Nat.mod_lt x (show 16 > 0 by norm_num)
  interval_cases x % 16 <;> simp

lemma sq_mod16 (k : ℕ) : (k % 8 = 1 ∧ k ^ 2 % 16 = 1) ∨ (k % 8 = 7 ∧ k ^ 2 % 16 = 1) ∨
    k ^ 2 % 16 = 0 ∨ k ^ 2 % 16 = 4 ∨ k ^ 2 % 16 = 9 := by
  rw [Nat.pow_mod, show k % 8 = k % 16 % 8 by omega]
  have := Nat.mod_lt k (show 16 > 0 by norm_num)
  interval_cases k % 16 <;> simp

lemma sq_mod8_even (x : ℕ) : x % 2 = 0 →
    (x % 4 = 0 ∧ x ^ 2 % 8 = 0) ∨ (x % 4 = 2 ∧ x ^ 2 % 8 = 4) := by
  rw [Nat.pow_mod, show x % 4 = x % 8 % 4 by omega, show x % 2 = x % 8 % 2 by omega]
  have := Nat.mod_lt x (show 8 > 0 by norm_num)
  interval_cases x % 8 <;> simp

lemma pow4_mod5 (x : ℕ) : (x % 5 = 0 ∧ x ^ 4 % 5 = 0) ∨ (x % 5 ≠ 0 ∧ x ^ 4 % 5 = 1) := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (show 5 > 0 by norm_num)
  interval_cases x % 5 <;> simp

lemma sq_mod5 (k : ℕ) : ((k % 5 = 1 ∨ k % 5 = 4) ∧ k ^ 2 % 5 = 1) ∨ k ^ 2 % 5 = 0 ∨
    k ^ 2 % 5 = 4 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt k (show 5 > 0 by norm_num)
  interval_cases k % 5 <;> simp

/-- Core: u odd, x and y even, no common prime: then k is 1 mod 8 and 4 divides x. -/
lemma core (k u x y : ℕ) (hu : u % 2 = 1) (hx : x % 2 = 0) (hy : y % 2 = 0)
    (h : k ^ 2 = u ^ 4 + x ^ 4 + y ^ 4)
    (hc : ∀ q : ℕ, q.Prime → q ∣ u → q ∣ x → q ∣ y → False) : k % 8 = 1 ∧ x % 4 = 0 := by
  have hlt : x ^ 2 < k := by
    by_contra h'
    push_neg at h'
    nlinarith [Nat.mul_le_mul h' h', pow_pos (show 0 < u by omega) 4, Nat.zero_le (y ^ 4)]
  obtain ⟨A, hA⟩ : ∃ A, k = A + x ^ 2 := ⟨k - x ^ 2, by omega⟩
  have hAB : A * (A + 2 * x ^ 2) = u ^ 4 + y ^ 4 := by
    have : k ^ 2 = A * (A + 2 * x ^ 2) + x ^ 4 := by rw [hA]; ring
    omega
  have := sq_mod16 k
  have := pow4_mod16 u
  have := pow4_mod16 x
  have := pow4_mod16 y
  have := sq_mod8_even x hx
  have hAodd : A % 2 = 1 := by omega
  have : A % 8 = 1 := by
    refine key A (Nat.odd_iff.mpr hAodd) _ u y hAB fun q hq h1 h2 h3 h4 => ?_
    rcases hq.dvd_mul.mp ((Nat.dvd_add_right h1).mp h2) with h6 | h6
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h6] at h1; omega
    · exact hc q hq h3 (hq.dvd_of_dvd_pow h6) h4
  omega

theorem main' : ∀ k u v w : ℕ, 0 < u → 0 < v → 0 < w → Nat.gcd (Nat.gcd u v) w = 1 →
    k ^ 2 = u ^ 4 + v ^ 4 + w ^ 4 →
    k % 8 = 1 ∧ (k % 40 = 1 ∨ k % 40 = 9) ∧
      ((Odd u ∧ 4 ∣ v ∧ 4 ∣ w) ∨ (4 ∣ u ∧ Odd v ∧ 4 ∣ w) ∨ (4 ∣ u ∧ 4 ∣ v ∧ Odd w)) := by
  intro k u v w _ _ _ hg h
  have hc : ∀ q : ℕ, q.Prime → q ∣ u → q ∣ v → q ∣ w → False := fun q hq h1 h2 h3 =>
    hq.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3)
  have h2 : ¬ (u % 2 = 0 ∧ v % 2 = 0 ∧ w % 2 = 0) := fun _ =>
    hc 2 Nat.prime_two (by omega) (by omega) (by omega)
  have h5 : ¬ (u % 5 = 0 ∧ v % 5 = 0 ∧ w % 5 = 0) := fun _ =>
    hc 5 (by norm_num) (by omega) (by omega) (by omega)
  have := sq_mod5 k
  have := pow4_mod5 u
  have := pow4_mod5 v
  have := pow4_mod5 w
  have := sq_mod16 k
  have := pow4_mod16 u
  have := pow4_mod16 v
  have := pow4_mod16 w
  have hpar : (u % 2 = 1 ∧ v % 2 = 0 ∧ w % 2 = 0) ∨ (u % 2 = 0 ∧ v % 2 = 1 ∧ w % 2 = 0) ∨
      (u % 2 = 0 ∧ v % 2 = 0 ∧ w % 2 = 1) := by omega
  simp only [Nat.odd_iff]
  rcases hpar with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · have := core k u v w a b c h hc
    have := core k u w v a c b (by omega) fun q hq h1 h2 h3 => hc q hq h1 h3 h2
    omega
  · have := core k v u w b a c (by omega) fun q hq h1 h2 h3 => hc q hq h2 h1 h3
    have := core k v w u b c a (by omega) fun q hq h1 h2 h3 => hc q hq h3 h1 h2
    omega
  · have := core k w u v c a b (by omega) fun q hq h1 h2 h3 => hc q hq h2 h3 h1
    have := core k w v u c b a (by omega) fun q hq h1 h2 h3 => hc q hq h3 h2 h1
    omega

end OMA.P_oeis_a365688

theorem OMA.solution : type_of% @OMA.S_oeis_a365688.main := OMA.P_oeis_a365688.main'
