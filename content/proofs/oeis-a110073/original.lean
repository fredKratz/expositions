import OMAStatements.S_oeis_a110073

/- References:
- Farideh Firoozbakht, OEIS A110073, 2005, https://oeis.org/A110073
- Henry Cabourn Pocklington, The determination of the prime or composite nature of large numbers by Fermat's theorem, Proc. Cambridge Philos. Soc. 18 (1914), 29-30.
- Edouard Lucas, Theorie des fonctions numeriques simplement periodiques, Amer. J. Math. 1 (1878), 184-240, 289-321 (via Mathlib lucas_primality).
-/

namespace OMA.Disproof_oeis_a110073

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | k + 1, b, e, m, acc =>
    if e % 2 = 1 then
      powModAux k ((b * b) % m) (e / 2) m ((acc * b) % m)
    else
      powModAux k ((b * b) % m) (e / 2) m acc

private theorem powModAux_mod (k b e m acc : ℕ) (he : e < 2 ^ k) :
    powModAux k b e m acc % m = (acc * b ^ e) % m := by
  induction k generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModAux]
  | succ k ih =>
    have he2 : e / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hpow : ((b * b) % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
      (Nat.mod_modEq (b * b) m).pow (e / 2)
    unfold powModAux
    split_ifs with hodd
    · rw [ih _ _ _ he2]
      have hmul : (acc * b) % m * ((b * b) % m) ^ (e / 2) ≡
          (acc * b) * (b * b) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq (acc * b) m).mul hpow
      rw [Nat.ModEq] at hmul
      rw [hmul]
      congr 1
      have h1 : 2 * (e / 2) + 1 = e := by omega
      calc
        acc * b * (b * b) ^ (e / 2) = acc * b * (b ^ 2) ^ (e / 2) := by rw [sq]
        _ = acc * (b ^ (2 * (e / 2)) * b) := by rw [← pow_mul]; ring
        _ = acc * b ^ (2 * (e / 2) + 1) := by rw [← pow_succ]
        _ = acc * b ^ e := by rw [h1]
    · rw [ih _ _ _ he2]
      have hmul : acc * ((b * b) % m) ^ (e / 2) ≡ acc * (b * b) ^ (e / 2) [MOD m] :=
        Nat.ModEq.refl acc |>.mul hpow
      rw [Nat.ModEq] at hmul
      rw [hmul]
      congr 1
      have h1 : 2 * (e / 2) = e := by omega
      calc
        acc * (b * b) ^ (e / 2) = acc * (b ^ 2) ^ (e / 2) := by rw [sq]
        _ = acc * b ^ (2 * (e / 2)) := by rw [← pow_mul]
        _ = acc * b ^ e := by rw [h1]

private theorem pow_mod_eq {k b e m r : ℕ} (he : e < 2 ^ k)
    (h : powModAux k b e m 1 % m = r) : b ^ e % m = r := by
  have := powModAux_mod k b e m 1 he
  simpa [one_mul] using this.symm.trans h

private theorem zmod_pow_eq_one {p a e : ℕ} (h : a ^ e % p = 1) (hp : 1 < p) :
    (a : ZMod p) ^ e = 1 := by
  have hmod : a ^ e ≡ 1 [MOD p] := by
    rw [Nat.ModEq, h, Nat.mod_eq_of_lt hp]
  have hcast := (ZMod.natCast_eq_natCast_iff (a ^ e) 1 p).mpr hmod
  simpa using hcast

private theorem zmod_pow_ne_one {p a e r : ℕ} (h : a ^ e % p = r)
    (hr1 : r ≠ 1) (hp : 1 < p) :
    (a : ZMod p) ^ e ≠ 1 := by
  intro heq
  have hcast : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
  have hmod : a ^ e ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff (a ^ e) 1 p).mp hcast
  rw [Nat.ModEq, h, Nat.mod_eq_of_lt hp] at hmod
  exact hr1 hmod

private theorem pocklington_prime {N q m a r : ℕ}
    (hN : 2 ≤ N) (hq : q.Prime) (hNm : q * m + 1 = N) (hsq : N < q * q)
    (hpow1 : a ^ (N - 1) % N = 1) (hpowm : a ^ m % N = r)
    (hr : 1 ≤ r) (hcop : Nat.Coprime (r - 1) N) : N.Prime := by
  by_contra hnot
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsqp : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
  have hmod1 : a ^ (N - 1) ≡ 1 [MOD N] := by
    rw [Nat.ModEq, hpow1, Nat.mod_eq_of_lt (by omega)]
  have ha1 : (a : ZMod p) ^ (N - 1) = 1 := by
    have hcast := (ZMod.natCast_eq_natCast_iff (a ^ (N - 1)) 1 p).mpr (hmod1.of_dvd hpN)
    simpa using hcast
  have ham : (a : ZMod p) ^ m ≠ 1 := by
    intro heq
    have hrlt : r < N := by rw [← hpowm]; exact Nat.mod_lt _ (by omega)
    have hmodm : a ^ m ≡ r [MOD N] := by
      rw [Nat.ModEq, hpowm, Nat.mod_eq_of_lt hrlt]
    have h1 : a ^ m ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff (a ^ m) 1 p).mp (by simpa using heq)
    have hr1 : 1 ≡ r [MOD p] := h1.symm.trans (hmodm.of_dvd hpN)
    have hpr : p ∣ r - 1 := (Nat.modEq_iff_dvd' hr).mp hr1
    have hp1 : p ∣ Nat.gcd (r - 1) N := Nat.dvd_gcd hpr hpN
    rw [hcop.gcd_eq_one] at hp1
    exact hp.not_dvd_one hp1
  have hNm' : N - 1 = q * m := by omega
  have hd1 : orderOf (a : ZMod p) ∣ q * m := by
    rw [← hNm']
    exact orderOf_dvd_of_pow_eq_one ha1
  have hd2 : ¬ orderOf (a : ZMod p) ∣ m := fun h => ham (orderOf_dvd_iff_pow_eq_one.mp h)
  have hqd : q ∣ orderOf (a : ZMod p) := by
    by_contra hnq
    have hcopq : (orderOf (a : ZMod p)).Coprime q := (hq.coprime_iff_not_dvd.mpr hnq).symm
    exact hd2 (hcopq.dvd_of_dvd_mul_left hd1)
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : N - 1 ≠ 0)] at ha1
    exact zero_ne_one ha1
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  have hdp : orderOf (a : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hqp : q ∣ p - 1 := hqd.trans hdp
  have hp2 : 2 ≤ p := hp.two_le
  have hqp_le : q ≤ p - 1 := Nat.le_of_dvd (by omega) hqp
  have hq_lt_p : q < p := by omega
  have : q * q < p * p := Nat.mul_lt_mul'' hq_lt_p hq_lt_p
  omega

private theorem prime_1487 : Nat.Prime 1487 := by norm_num

private theorem prime_29741 : Nat.Prime 29741 :=
  pocklington_prime (q := 1487) (m := 20) (a := 2) (r := 7641)
    (by norm_num) prime_1487 (by norm_num) (by norm_num)
    (pow_mod_eq (k := 16) (by norm_num) (by decide))
    (pow_mod_eq (k := 6) (by norm_num) (by decide))
    (by norm_num) (by norm_num)

private theorem prime_237929 : Nat.Prime 237929 :=
  pocklington_prime (q := 29741) (m := 8) (a := 2) (r := 256)
    (by norm_num) prime_29741 (by norm_num) (by norm_num)
    (pow_mod_eq (k := 19) (by norm_num) (by decide))
    (pow_mod_eq (k := 4) (by norm_num) (by decide))
    (by norm_num) (by norm_num)

private theorem prime_475859 : Nat.Prime 475859 :=
  pocklington_prime (q := 237929) (m := 2) (a := 2) (r := 4)
    (by norm_num) prime_237929 (by norm_num) (by norm_num)
    (pow_mod_eq (k := 20) (by norm_num) (by decide))
    (pow_mod_eq (k := 2) (by norm_num) (by decide))
    (by norm_num) (by norm_num)

private theorem prime_59513 : Nat.Prime 59513 := by
  apply lucas_primality 59513 (3 : ZMod 59513)
  · exact zmod_pow_eq_one (pow_mod_eq (k := 17) (by norm_num) (by decide)) (by norm_num)
  · intro q hq hdvd
    have hfac : 59513 - 1 = 2 ^ 3 * 43 * 173 := by norm_num
    rw [hfac] at hdvd
    have hcases : q = 2 ∨ q = 43 ∨ q = 173 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h173
      · rcases hq.dvd_mul.mp h1 with h2 | h43
        · left; exact (Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h2) |>.resolve_left hq.ne_one
        · right; left; exact (Nat.dvd_prime (by norm_num : Nat.Prime 43)).mp h43 |>.resolve_left hq.ne_one
      · right; right; exact (Nat.dvd_prime (by norm_num : Nat.Prime 173)).mp h173 |>.resolve_left hq.ne_one
    rcases hcases with rfl | rfl | rfl
    · exact zmod_pow_ne_one (r := 59512) (pow_mod_eq (k := 16) (by norm_num) (by decide)) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one (r := 1992) (pow_mod_eq (k := 12) (by norm_num) (by decide)) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one (r := 26944) (pow_mod_eq (k := 10) (by norm_num) (by decide)) (by norm_num) (by norm_num)

private theorem prime_119027 : Nat.Prime 119027 :=
  pocklington_prime (q := 59513) (m := 2) (a := 2) (r := 4)
    (by norm_num) prime_59513 (by norm_num) (by norm_num)
    (pow_mod_eq (k := 18) (by norm_num) (by decide))
    (pow_mod_eq (k := 2) (by norm_num) (by decide))
    (by norm_num) (by norm_num)

private theorem prime_28094837 : Nat.Prime 28094837 := by
  apply lucas_primality 28094837 (2 : ZMod 28094837)
  · exact zmod_pow_eq_one (pow_mod_eq (k := 26) (by norm_num) (by decide)) (by norm_num)
  · intro q hq hdvd
    have hfac : 28094837 - 1 = 2 ^ 2 * 7 ^ 2 * 11 * 83 * 157 := by norm_num
    rw [hfac] at hdvd
    have hcases : q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 83 ∨ q = 157 := by
      rcases hq.dvd_mul.mp hdvd with h1 | h157
      · rcases hq.dvd_mul.mp h1 with h2 | h83
        · rcases hq.dvd_mul.mp h2 with h3 | h11
          · rcases hq.dvd_mul.mp h3 with h4 | h7
            · left; exact (Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h4) |>.resolve_left hq.ne_one
            · right; left; exact (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow h7) |>.resolve_left hq.ne_one
          · right; right; left; exact (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp h11 |>.resolve_left hq.ne_one
        · right; right; right; left; exact (Nat.dvd_prime (by norm_num : Nat.Prime 83)).mp h83 |>.resolve_left hq.ne_one
      · right; right; right; right; exact (Nat.dvd_prime (by norm_num : Nat.Prime 157)).mp h157 |>.resolve_left hq.ne_one
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact zmod_pow_ne_one (r := 28094836) (pow_mod_eq (k := 25) (by norm_num) (by decide)) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one (r := 17846976) (pow_mod_eq (k := 23) (by norm_num) (by decide)) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one (r := 2225936) (pow_mod_eq (k := 22) (by norm_num) (by decide)) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one (r := 15890977) (pow_mod_eq (k := 20) (by norm_num) (by decide)) (by norm_num) (by norm_num)
    · exact zmod_pow_ne_one (r := 6429950) (pow_mod_eq (k := 19) (by norm_num) (by decide)) (by norm_num) (by norm_num)

private theorem prime_224758697 : Nat.Prime 224758697 :=
  pocklington_prime (q := 28094837) (m := 8) (a := 2) (r := 256)
    (by norm_num) prime_28094837 (by norm_num) (by norm_num)
    (pow_mod_eq (k := 29) (by norm_num) (by decide))
    (pow_mod_eq (k := 4) (by norm_num) (by decide))
    (by norm_num) (by norm_num)

private theorem prime_1712150619380417 : Nat.Prime 1712150619380417 :=
  pocklington_prime (q := 224758697) (m := 7617728) (a := 2) (r := 1467804446565662)
    (by norm_num) prime_224758697 (by norm_num) (by norm_num)
    (pow_mod_eq (k := 52) (by norm_num) (by decide))
    (pow_mod_eq (k := 24) (by norm_num) (by decide))
    (by norm_num) (by norm_num)

private theorem sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  simp [ArithmeticFunction.sigma_one_apply, hp.divisors, Ne.symm hp.ne_one, Nat.add_comm]

theorem disproof_aux : ¬ (type_of% @OMA.S_oeis_a110073.main) := by
  intro hmain
  let q : ℕ := 475859
  let P : ℕ := 1712150619380417
  let p : ℕ := 237929
  let q1 : ℕ := 119027
  let r : ℕ := 224758697
  let n : ℕ := 4 * q * P
  have hcop1 : Nat.Coprime 4 q := by norm_num [q]
  have hcop2 : Nat.Coprime (4 * q) P := by norm_num [q, P]
  have hsig4 : ArithmeticFunction.sigma 1 4 = 7 := by decide
  have hsig : ArithmeticFunction.sigma 1 n = 7 * (q + 1) * (P + 1) := by
    change ArithmeticFunction.sigma 1 (4 * q * P) = _
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1,
      hsig4, sigma_one_prime prime_475859, sigma_one_prime prime_1712150619380417]
  have hphi4 : Nat.totient 4 = 2 := by decide
  have hphi256 : Nat.totient 256 = 128 := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.totient_prime_pow_succ Nat.prime_two]
    norm_num
  have hphi_n : n.totient = 256 * p * q1 * r := by
    change (4 * q * P).totient = 256 * p * q1 * r
    rw [Nat.totient_mul hcop2, Nat.totient_mul hcop1, hphi4,
      Nat.totient_prime prime_475859, Nat.totient_prime prime_1712150619380417]
    norm_num [q, P, p, q1, r]
  have hcp1 : Nat.Coprime 256 p := by norm_num [p]
  have hcp2 : Nat.Coprime (256 * p) q1 := by norm_num [p, q1]
  have hcp3 : Nat.Coprime (256 * p * q1) r := by norm_num [p, q1, r]
  have hphiphi : n.totient.totient = 128 * (p - 1) * (q1 - 1) * (r - 1) := by
    rw [hphi_n, Nat.totient_mul hcp3, Nat.totient_mul hcp2, Nat.totient_mul hcp1,
      hphi256, Nat.totient_prime prime_237929, Nat.totient_prime prime_119027,
      Nat.totient_prime prime_224758697]
  have heq : (ArithmeticFunction.sigma 1 n : ℤ) = 2 * (n : ℤ) - (n.totient.totient : ℤ) := by
    rw [hsig, hphiphi]
    norm_num [n, q, P, p, q1, r]
  obtain ⟨t, _, _, ht⟩ := hmain n (by norm_num [n, q, P]) heq
  dsimp only [n, q, P] at ht
  omega

end OMA.Disproof_oeis_a110073

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a110073.main) :=
  OMA.Disproof_oeis_a110073.disproof_aux
