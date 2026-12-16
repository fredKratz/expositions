import OMAStatements.S_oeis_a324478

/-!
Proof. Let v = v_p be the p-adic valuation and write q = p^i.

For every q > 0 and all n, r:  r/q + n/q + 3*((n+r)/q) <= 4r/q + 4n/q  (floor division).
Writing n = a*q + x and r = b*q + y with x, y < q this reduces to 3*((x+y)/q) <= 4x/q + 4y/q,
which holds because (x+y)/q is 0 or 1 and in the second case 4x + 4y >= 4q. By Legendre's
formula this gives v(r!) + v(n!) + 3 v((n+r)!) <= v((4r)!) + v((4n)!) for every prime p.

For p = 2 there is room for the extra factor 8: v((4m)!) = v(m!) + 3m and v((n+r)!) < n + r
when n + r > 0. Hence 8 * r! * n! * (n+r)!^3 divides (4r)! * (4n)! for r >= 1, which is (2);
for (1) take C(r) = C(r+1), since (n+r)! divides (n+r+1)!.
-/

namespace A324478Aux

theorem term (n r q : ℕ) (hq : 0 < q) :
    r / q + n / q + 3 * ((n + r) / q) ≤ 4 * r / q + 4 * n / q := by
  obtain ⟨a, x, hx, rfl⟩ : ∃ a x, x < q ∧ n = x + q * a :=
    ⟨n / q, n % q, Nat.mod_lt _ hq, (Nat.mod_add_div n q).symm⟩
  obtain ⟨b, y, hy, rfl⟩ : ∃ b y, y < q ∧ r = y + q * b :=
    ⟨r / q, r % q, Nat.mod_lt _ hq, (Nat.mod_add_div r q).symm⟩
  have e1 : (y + q * b) / q = y / q + b := Nat.add_mul_div_left _ _ hq
  have e2 : (x + q * a) / q = x / q + a := Nat.add_mul_div_left _ _ hq
  have e3 : (x + q * a + (y + q * b)) / q = (x + y) / q + (a + b) := by
    rw [show x + q * a + (y + q * b) = (x + y) + q * (a + b) by ring]
    exact Nat.add_mul_div_left _ _ hq
  have e4 : 4 * (y + q * b) / q = 4 * y / q + 4 * b := by
    rw [show 4 * (y + q * b) = 4 * y + q * (4 * b) by ring]
    exact Nat.add_mul_div_left _ _ hq
  have e5 : 4 * (x + q * a) / q = 4 * x / q + 4 * a := by
    rw [show 4 * (x + q * a) = 4 * x + q * (4 * a) by ring]
    exact Nat.add_mul_div_left _ _ hq
  have hx0 : x / q = 0 := Nat.div_eq_of_lt hx
  have hy0 : y / q = 0 := Nat.div_eq_of_lt hy
  rw [e1, e2, e3, e4, e5, hx0, hy0]
  clear e1 e2 e3 e4 e5 hx0 hy0
  rcases Nat.lt_or_ge (x + y) q with h | h
  · rw [Nat.div_eq_of_lt h]
    generalize 4 * x / q = A
    generalize 4 * y / q = B
    omega
  · have hs : (x + y) / q = 1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · omega
    rw [hs]
    have hA := Nat.lt_div_mul_add (a := 4 * x) hq
    have hB := Nat.lt_div_mul_add (a := 4 * y) hq
    generalize 4 * x / q = A at hA ⊢
    generalize 4 * y / q = B at hB ⊢
    by_contra hc
    have hle : A + B ≤ 2 := by omega
    have h1 : 4 * x + 4 * y < (A + B + 2) * q := by nlinarith
    have h2 : (A + B + 2) * q ≤ 4 * q := Nat.mul_le_mul_right q (by omega)
    omega

theorem legendre (p : ℕ) [hp : Fact p.Prime] (n r : ℕ) :
    padicValNat p r.factorial + padicValNat p n.factorial +
        3 * padicValNat p (n + r).factorial ≤
      padicValNat p (4 * r).factorial + padicValNat p (4 * n).factorial := by
  have hb : ∀ m, m ≤ 4 * n + 4 * r → Nat.log p m < 4 * n + 4 * r + 1 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · have := Nat.log_lt_self p (Nat.pos_iff_ne_zero.mp h)
      omega
  rw [padicValNat_factorial (hb r (by omega)), padicValNat_factorial (hb n (by omega)),
    padicValNat_factorial (hb (n + r) (by omega)), padicValNat_factorial (hb (4 * r) (by omega)),
    padicValNat_factorial (hb (4 * n) (by omega)), Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact term n r (p ^ i) (pow_pos hp.out.pos i)

theorem two_adic (n r : ℕ) (hr : 1 ≤ r) :
    3 + padicValNat 2 r.factorial + padicValNat 2 n.factorial +
        3 * padicValNat 2 (n + r).factorial ≤
      padicValNat 2 (4 * r).factorial + padicValNat 2 (4 * n).factorial := by
  have h4 : ∀ m, padicValNat 2 (4 * m).factorial = padicValNat 2 m.factorial + 3 * m := by
    intro m
    have a1 := padicValNat_factorial_mul (p := 2) (2 * m)
    have a2 := padicValNat_factorial_mul (p := 2) m
    rw [show 4 * m = 2 * (2 * m) by ring, a1, a2]
    ring
  have hlt := padicValNat_factorial_lt_of_ne_zero 2 (n := n + r) (by omega)
  rw [h4, h4]
  omega

theorem key (n r : ℕ) (hr : 1 ≤ r) :
    8 * r.factorial * n.factorial * (n + r).factorial ^ 3 ∣
      (4 * r).factorial * (4 * n).factorial := by
  have hd : 8 * r.factorial * n.factorial * (n + r).factorial ^ 3 ≠ 0 := by positivity
  have hn : (4 * r).factorial * (4 * n).factorial ≠ 0 := by positivity
  rw [← Nat.factorization_prime_le_iff_dvd hd hn]
  intro p pp
  have : Fact p.Prime := ⟨pp⟩
  have f1 : r.factorial ≠ 0 := by positivity
  have f2 : n.factorial ≠ 0 := by positivity
  have f3 : (n + r).factorial ≠ 0 := by positivity
  have f4 : (4 * r).factorial ≠ 0 := by positivity
  have f5 : (4 * n).factorial ≠ 0 := by positivity
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) f2, Nat.factorization_mul (by norm_num) f1,
    Nat.factorization_pow, Nat.factorization_mul f4 f5]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Nat.factorization_def _ pp, Nat.factorization_def _ pp, Nat.factorization_def _ pp,
    Nat.factorization_def _ pp, Nat.factorization_def _ pp, Nat.factorization_def _ pp]
  have hL := legendre p n r
  by_cases hp2 : p = 2
  · subst hp2
    have h8 : padicValNat 2 8 = 3 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, padicValNat.prime_pow]
    have := two_adic n r hr
    omega
  · have h8 : padicValNat p 8 = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      have : p ∣ 2 := pp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by norm_num; exact hd)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp this)
    omega

end A324478Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a324478.main := by
  have part2 : ∀ r : ℕ, 1 ≤ r → 8 * r.factorial ∣ (4 * r).factorial ∧
      ∀ n : ℕ, n.factorial * (n + r).factorial ^ 3 ∣
        (4 * r).factorial / (8 * r.factorial) * (4 * n).factorial := by
    intro r hr
    have h0 := A324478Aux.key 0 r hr
    simp only [Nat.factorial_zero, mul_one, zero_add, Nat.mul_zero] at h0
    have hdiv : 8 * r.factorial ∣ (4 * r).factorial :=
      dvd_trans (Dvd.intro _ rfl) h0
    refine ⟨hdiv, fun n => ?_⟩
    obtain ⟨c, hc⟩ := hdiv
    have hpos : 0 < 8 * r.factorial := by positivity
    rw [hc, Nat.mul_div_cancel_left _ hpos]
    have hk := A324478Aux.key n r hr
    rw [hc] at hk
    have hk' : 8 * r.factorial * (n.factorial * (n + r).factorial ^ 3) ∣
        8 * r.factorial * (c * (4 * n).factorial) := by
      simpa only [mul_assoc] using hk
    exact Nat.dvd_of_mul_dvd_mul_left hpos hk'
  refine ⟨fun r => ?_, part2⟩
  obtain ⟨hd, hall⟩ := part2 (r + 1) (by omega)
  refine ⟨(4 * (r + 1)).factorial / (8 * (r + 1).factorial), ?_, fun n => ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd (by positivity) hd) (by positivity)
  · refine dvd_trans ?_ (hall n)
    apply Nat.mul_dvd_mul_left
    apply pow_dvd_pow_of_dvd
    rw [← add_assoc]
    exact Nat.factorial_dvd_factorial (by omega)
