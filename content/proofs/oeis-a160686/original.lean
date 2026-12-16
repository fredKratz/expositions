import OMAStatements.S_oeis_a160686

-- Problem: A160686: Numbers n such that n/A000005(A000045(n)) is an integer.
-- Upstream: formal-conjectures statements/oeis-a160686.lean:0 (declaration OMA.S_oeis_a160686.main)

namespace OeisA160686Proof

/-! ### Part 1: Elementary Number Theory Helpers -/

lemma even_two_pow' {n : ℕ} (hn : n ≠ 0) : Even (2 ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨2 ^ k, by rw [pow_succ', two_mul]⟩

lemma list_prod_mod_four_eq_one :
    ∀ l : List ℕ, (∀ p ∈ l, p % 4 = 1) → l.prod % 4 = 1
  | [], _ => rfl
  | a :: t, h => by
    have ha : a % 4 = 1 := h a (by simp)
    have ht : t.prod % 4 = 1 := list_prod_mod_four_eq_one t (fun p hp => h p (by simp [hp]))
    rw [List.prod_cons, Nat.mul_mod, ha, ht]

lemma exists_prime_dvd_mod_four_eq_three {M : ℕ} (hM : M % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p % 4 = 3 := by
  by_contra h
  push Not at h
  have hM0 : M ≠ 0 := by omega
  have hall : ∀ p ∈ M.primeFactorsList, p % 4 = 1 := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactorsList hp
    have hne3 : p % 4 ≠ 3 := h p hprime hdvd
    have hne2 : p ≠ 2 := by
      intro h2
      subst h2
      omega
    have hodd : p % 2 = 1 := by
      have := hprime.eq_two_or_odd
      omega
    omega
  have hprod : M.primeFactorsList.prod % 4 = 1 := list_prod_mod_four_eq_one _ hall
  rw [Nat.prod_primeFactorsList hM0] at hprod
  omega

lemma not_dvd_sq_add_sq_of_mod_four_eq_three {M c : ℕ} (hM : M % 4 = 3) (hc : Nat.Coprime c M)
    (x : ℤ) : ¬ ((M : ℤ) ∣ x ^ 2 + (c : ℤ) ^ 2) := by
  intro hdvd
  obtain ⟨p, hp, hpM, hp4⟩ := exists_prime_dvd_mod_four_eq_three hM
  have : Fact p.Prime := ⟨hp⟩
  have hpc : ¬ (p ∣ c) := by
    intro hdiv
    have h1 : p ∣ Nat.gcd c M := Nat.dvd_gcd hdiv hpM
    rw [hc.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hc0 : (c : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hpdvd : (p : ℤ) ∣ x ^ 2 + (c : ℤ) ^ 2 := dvd_trans (Int.natCast_dvd_natCast.mpr hpM) hdvd
  have hzero : ((x ^ 2 + (c : ℤ) ^ 2 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpdvd
  push_cast at hzero
  have hsq : ((x : ZMod p) * (c : ZMod p)⁻¹) ^ 2 = -1 := by
    rw [mul_pow, inv_pow]
    have h1 : (x : ZMod p) ^ 2 = -((c : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hzero
    rw [h1, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hc0)]
  have hisSq : IsSquare (-1 : ZMod p) := ⟨(x : ZMod p) * (c : ZMod p)⁻¹, by rw [← pow_two, hsq]⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hisSq) hp4

lemma even_card_divisors_of_not_isSquare {n : ℕ} (hn : n ≠ 0) (hnsq : ¬ IsSquare n) :
    2 ∣ n.divisors.card := by
  rw [Nat.card_divisors hn]
  by_contra hndvd
  have hall : ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
    intro p hp
    by_contra hneven
    have hodd : Odd (n.factorization p) := Nat.not_even_iff_odd.mp hneven
    have h2dvd : 2 ∣ n.factorization p + 1 := by
      rcases hodd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    exact hndvd (dvd_trans h2dvd (Finset.dvd_prod_of_mem _ hp))
  let r : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hr : r * r = n := by
    calc r * r = r ^ 2 := (pow_two r).symm
      _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 := by
            rw [Finset.prod_pow]
      _ = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [← pow_mul]
            rcases hall p hp with ⟨k, hk⟩
            congr 1
            omega
      _ = n := by
            rw [← Nat.prod_factorization_eq_prod_primeFactors]
            exact Nat.prod_factorization_pow_eq_self hn
  exact hnsq ⟨r, hr.symm⟩

lemma card_divisors_prime {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  rw [Nat.Prime.divisors hp, Finset.card_pair hp.ne_one.symm]

lemma card_divisors_two_pow (k : ℕ) : (2 ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]

lemma exists_two_pow_mul_odd : ∀ n : ℕ, n ≠ 0 → ∃ a m : ℕ, Odd m ∧ n = 2 ^ a * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : Even n
    · obtain ⟨k, hk⟩ := he
      have hk0 : k ≠ 0 := by omega
      have hkn : k < n := by omega
      obtain ⟨a, m, hm, hkm⟩ := ih k hkn hk0
      refine ⟨a + 1, m, hm, ?_⟩
      rw [pow_succ', mul_assoc, ← hkm]
      omega
    · refine ⟨0, n, Nat.not_even_iff_odd.mp he, by simp⟩

lemma exists_two_mul_two_pow_mul_odd_of_dvd_four {d : ℕ} (hd0 : d ≠ 0) (hd4 : 4 ∣ d) :
    ∃ t q : ℕ, 1 ≤ t ∧ Odd q ∧ d = 2 * 2 ^ t * q := by
  obtain ⟨a, q, hq, hEq⟩ := exists_two_pow_mul_odd d hd0
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a ≤ 1 := by omega
    interval_cases a
    · simp only [pow_zero, one_mul] at hEq
      rcases hq with ⟨k, hk⟩
      rcases hd4 with ⟨j, hj⟩
      omega
    · simp only [pow_one] at hEq
      rcases hq with ⟨k, hk⟩
      rcases hd4 with ⟨j, hj⟩
      omega
  refine ⟨a - 1, q, by omega, hq, ?_⟩
  have hpow : 2 * 2 ^ (a - 1) = 2 ^ a := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow, hEq]

lemma exists_two_mul_two_pow_mul_odd_of_dvd_eight {d : ℕ} (hd0 : d ≠ 0) (hd8 : 8 ∣ d) :
    ∃ t q : ℕ, 2 ≤ t ∧ Odd q ∧ d = 2 * 2 ^ t * q := by
  obtain ⟨a, q, hq, hEq⟩ := exists_two_pow_mul_odd d hd0
  have ha3 : 3 ≤ a := by
    by_contra hlt
    have ha2 : a ≤ 2 := by omega
    interval_cases a
    · simp only [pow_zero, one_mul] at hEq
      rcases hq with ⟨k, hk⟩; rcases hd8 with ⟨j, hj⟩; omega
    · simp only [pow_one] at hEq
      rcases hq with ⟨k, hk⟩; rcases hd8 with ⟨j, hj⟩; omega
    · norm_num at hEq
      rcases hq with ⟨k, hk⟩; rcases hd8 with ⟨j, hj⟩; omega
  refine ⟨a - 1, q, by omega, hq, ?_⟩
  have hpow : 2 * 2 ^ (a - 1) = 2 ^ a := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow, hEq]

/-! ### Part 2: Lucas Numbers and Identities -/

def lucas (n : ℕ) : ℕ :=
  ((fun p : ℕ × ℕ => (p.2, p.1 + p.2))^[n] (2, 1)).1

@[simp] lemma lucas_zero : lucas 0 = 2 := rfl
@[simp] lemma lucas_one : lucas 1 = 1 := rfl
@[simp] lemma lucas_two : lucas 2 = 3 := rfl
@[simp] lemma lucas_three : lucas 3 = 4 := rfl

lemma lucas_add_two (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := by
  simp [lucas, Function.iterate_succ_apply']

lemma lucas_pos : ∀ n : ℕ, 0 < lucas n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by rw [lucas_add_two]; have := lucas_pos n; omega

lemma lucas_succ_eq_fib : ∀ n : ℕ, lucas (n + 1) = 2 * Nat.fib n + Nat.fib (n + 1)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have h0 := lucas_succ_eq_fib n
    have h1 : lucas (n + 2) = 2 * Nat.fib (n + 1) + Nat.fib (n + 2) := lucas_succ_eq_fib (n + 1)
    have hl : lucas (n + 3) = lucas (n + 1) + lucas (n + 2) := lucas_add_two (n + 1)
    have hf1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hf2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
    change lucas (n + 3) = 2 * Nat.fib (n + 2) + Nat.fib (n + 3)
    omega

lemma fib_two_mul_eq (n : ℕ) : Nat.fib (2 * n) = Nat.fib n * lucas n := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.fib_two_mul_add_two n
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, h, lucas_succ_eq_fib]

lemma gcd_fib_lucas_dvd_two (n : ℕ) : Nat.gcd (Nat.fib n) (lucas n) ∣ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [lucas_succ_eq_fib, Nat.gcd_add_self_right]
    have hcop : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := Nat.fib_coprime_fib_succ n
    rw [hcop.gcd_mul_right_cancel_right 2]
    exact Nat.gcd_dvd_right _ _

lemma cassini : ∀ k : ℕ,
    (Nat.fib (k + 2) : ℤ) * (Nat.fib k : ℤ) - (Nat.fib (k + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := cassini k
    have h1 : (Nat.fib (k + 3) : ℤ) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
      exact_mod_cast Nat.fib_add_two (n := k + 1)
    have h2 : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    rw [pow_succ (-1 : ℤ) (k + 1), ← ih]
    nlinarith [h1, h2]

lemma fib_two_mul_add_one_add (k : ℕ) :
    (Nat.fib (1 + 2 * k) : ℤ) + (-1 : ℤ) ^ k = (Nat.fib (1 + k) : ℤ) * (lucas k : ℤ) := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 : (Nat.fib (1 + 2 * (k + 1)) : ℤ) =
        (Nat.fib (k + 2) : ℤ) ^ 2 + (Nat.fib (k + 1) : ℤ) ^ 2 := by
      rw [show 1 + 2 * (k + 1) = 2 * (k + 1) + 1 by ring]
      exact_mod_cast Nat.fib_two_mul_add_one (k + 1)
    have h2 : (lucas (k + 1) : ℤ) = 2 * Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast lucas_succ_eq_fib k
    have h3 : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    have hc := cassini k
    rw [show 1 + (k + 1) = k + 2 by ring, h1, h2, ← hc]
    nlinarith [h3]

lemma fib_add_two_mul : ∀ a k : ℕ,
    (Nat.fib (a + 2 * k) : ℤ) + (-1 : ℤ) ^ k * (Nat.fib a : ℤ) =
      (Nat.fib (a + k) : ℤ) * (lucas k : ℤ)
  | 0, k => by
    simp only [zero_add, Nat.fib_zero, Nat.cast_zero, mul_zero, add_zero]
    exact_mod_cast fib_two_mul_eq k
  | 1, k => by
    simp only [Nat.fib_one, Nat.cast_one, mul_one]
    exact fib_two_mul_add_one_add k
  | a + 2, k => by
    have ih0 := fib_add_two_mul a k
    have ih1 := fib_add_two_mul (a + 1) k
    have hf1 : (Nat.fib (a + 2 + 2 * k) : ℤ) =
        Nat.fib (a + 2 * k) + Nat.fib (a + 1 + 2 * k) := by
      rw [show a + 2 + 2 * k = (a + 2 * k) + 2 by ring,
          show a + 1 + 2 * k = (a + 2 * k) + 1 by ring]
      exact_mod_cast Nat.fib_add_two
    have hf2 : (Nat.fib (a + 2) : ℤ) = Nat.fib a + Nat.fib (a + 1) := by
      exact_mod_cast Nat.fib_add_two
    have hf3 : (Nat.fib (a + 2 + k) : ℤ) = Nat.fib (a + k) + Nat.fib (a + 1 + k) := by
      rw [show a + 2 + k = (a + k) + 2 by ring,
          show a + 1 + k = (a + k) + 1 by ring]
      exact_mod_cast Nat.fib_add_two
    rw [hf1, hf2, hf3]
    linarith

lemma lucas_add_two_mul (a k : ℕ) :
    (lucas (a + 2 * k) : ℤ) + (-1 : ℤ) ^ k * (lucas a : ℤ) =
      (lucas (a + k) : ℤ) * (lucas k : ℤ) := by
  cases a with
  | succ a =>
    have h0 := fib_add_two_mul a k
    have h1 := fib_add_two_mul (a + 1) k
    have hl1 : (lucas (a + 1 + 2 * k) : ℤ) =
        2 * Nat.fib (a + 2 * k) + Nat.fib (a + 1 + 2 * k) := by
      rw [show a + 1 + 2 * k = (a + 2 * k) + 1 by ring]
      exact_mod_cast lucas_succ_eq_fib (a + 2 * k)
    have hl2 : (lucas (a + 1) : ℤ) = 2 * Nat.fib a + Nat.fib (a + 1) := by
      exact_mod_cast lucas_succ_eq_fib a
    have hl3 : (lucas (a + 1 + k) : ℤ) = 2 * Nat.fib (a + k) + Nat.fib (a + 1 + k) := by
      rw [show a + 1 + k = (a + k) + 1 by ring]
      exact_mod_cast lucas_succ_eq_fib (a + k)
    rw [hl1, hl2, hl3]
    linarith
  | zero =>
    have h1 : (lucas (1 + 2 * k) : ℤ) + (-1 : ℤ) ^ k * (lucas 1 : ℤ) =
        (lucas (1 + k) : ℤ) * (lucas k : ℤ) := by
      have f0 := fib_add_two_mul 0 k
      have f1 := fib_add_two_mul 1 k
      have hl1 : (lucas (1 + 2 * k) : ℤ) = 2 * Nat.fib (2 * k) + Nat.fib (1 + 2 * k) := by
        rw [show 1 + 2 * k = 2 * k + 1 by ring]
        exact_mod_cast lucas_succ_eq_fib (2 * k)
      have hl2 : (lucas (1 + k) : ℤ) = 2 * Nat.fib k + Nat.fib (1 + k) := by
        rw [show 1 + k = k + 1 by ring]
        exact_mod_cast lucas_succ_eq_fib k
      simp only [zero_add, Nat.fib_zero, Nat.cast_zero, mul_zero, add_zero] at f0
      simp only [Nat.fib_one, Nat.cast_one, mul_one] at f1
      rw [hl1, hl2, lucas_one]
      ring_nf at f0 f1 ⊢
      linarith
    have h2 : (lucas (2 + 2 * k) : ℤ) + (-1 : ℤ) ^ k * (lucas 2 : ℤ) =
        (lucas (2 + k) : ℤ) * (lucas k : ℤ) := by
      have f1 := fib_add_two_mul 1 k
      have f2 := fib_add_two_mul 2 k
      have hl1 : (lucas (2 + 2 * k) : ℤ) = 2 * Nat.fib (1 + 2 * k) + Nat.fib (2 + 2 * k) := by
        rw [show 2 + 2 * k = (1 + 2 * k) + 1 by ring]
        exact_mod_cast lucas_succ_eq_fib (1 + 2 * k)
      have hl2 : (lucas (2 + k) : ℤ) = 2 * Nat.fib (1 + k) + Nat.fib (2 + k) := by
        rw [show 2 + k = (1 + k) + 1 by ring]
        exact_mod_cast lucas_succ_eq_fib (1 + k)
      have hl3 : (lucas 2 : ℤ) = 2 * Nat.fib 1 + Nat.fib 2 := by
        exact_mod_cast lucas_succ_eq_fib 1
      rw [hl1, hl2, hl3]
      ring_nf at f1 f2 ⊢
      linarith
    have ha1 : (lucas (2 + 2 * k) : ℤ) = lucas (2 * k) + lucas (1 + 2 * k) := by
      rw [show 2 + 2 * k = 2 * k + 2 by ring, show 1 + 2 * k = 2 * k + 1 by ring]
      exact_mod_cast lucas_add_two (2 * k)
    have ha2 : (lucas (2 + k) : ℤ) = lucas k + lucas (1 + k) := by
      rw [show 2 + k = k + 2 by ring, show 1 + k = k + 1 by ring]
      exact_mod_cast lucas_add_two k
    simp only [zero_add, lucas_zero, lucas_one, lucas_two, Nat.cast_ofNat, Nat.cast_one] at h1 h2 ⊢
    rw [ha1, ha2] at h2
    ring_nf at h1 h2 ⊢
    linarith

lemma lucas_two_mul_of_even {k : ℕ} (hk : Even k) :
    lucas (2 * k) + 2 = (lucas k) ^ 2 := by
  have h := lucas_add_two_mul 0 k
  rw [hk.neg_one_pow] at h
  simp only [zero_add, lucas_zero, one_mul, Nat.cast_ofNat] at h
  zify
  linarith [sq (lucas k : ℤ)]

lemma lucas_two_mul_of_odd {k : ℕ} (hk : Odd k) :
    lucas (2 * k) = (lucas k) ^ 2 + 2 := by
  have h := lucas_add_two_mul 0 k
  rw [hk.neg_one_pow] at h
  simp only [zero_add, lucas_zero, Nat.cast_ofNat] at h
  zify
  linarith [sq (lucas k : ℤ)]

/-! ### Part 3: Congruences modulo `lucas k` for even `k` -/

lemma lucas_dvd_fib_add_two_mul {a k : ℕ} (hk : Even k) :
    (lucas k : ℤ) ∣ (Nat.fib (a + 2 * k) : ℤ) + (Nat.fib a : ℤ) := by
  refine ⟨Nat.fib (a + k), ?_⟩
  have h := fib_add_two_mul a k
  rw [hk.neg_one_pow, one_mul] at h
  linarith

lemma lucas_dvd_fib_sub_four_mul {a k : ℕ} (hk : Even k) :
    (lucas k : ℤ) ∣ (Nat.fib (a + 4 * k) : ℤ) - (Nat.fib a : ℤ) := by
  have h1 := lucas_dvd_fib_add_two_mul (a := a) hk
  have h2 := lucas_dvd_fib_add_two_mul (a := a + 2 * k) hk
  rw [show a + 2 * k + 2 * k = a + 4 * k by ring] at h2
  have h3 := dvd_sub h2 h1
  rwa [show ((Nat.fib (a + 4 * k) : ℤ) + (Nat.fib (a + 2 * k) : ℤ)) -
      ((Nat.fib (a + 2 * k) : ℤ) + (Nat.fib a : ℤ)) =
      (Nat.fib (a + 4 * k) : ℤ) - (Nat.fib a : ℤ) by ring] at h3

lemma lucas_dvd_fib_sub_four_mul_mul {a k : ℕ} (hk : Even k) :
    ∀ t : ℕ, (lucas k : ℤ) ∣ (Nat.fib (a + 4 * k * t) : ℤ) - (Nat.fib a : ℤ)
  | 0 => by simp
  | t + 1 => by
    have ih := lucas_dvd_fib_sub_four_mul_mul (a := a) hk t
    have hstep := lucas_dvd_fib_sub_four_mul (a := a + 4 * k * t) hk
    rw [show a + 4 * k * t + 4 * k = a + 4 * k * (t + 1) by ring] at hstep
    have h3 := dvd_add hstep ih
    rwa [show ((Nat.fib (a + 4 * k * (t + 1)) : ℤ) - (Nat.fib (a + 4 * k * t) : ℤ)) +
        ((Nat.fib (a + 4 * k * t) : ℤ) - (Nat.fib a : ℤ)) =
        (Nat.fib (a + 4 * k * (t + 1)) : ℤ) - (Nat.fib a : ℤ) by ring] at h3

lemma lucas_dvd_fib_add_odd_mul {a k q : ℕ} (hk : Even k) (hq : Odd q) :
    (lucas k : ℤ) ∣ (Nat.fib (a + 2 * k * q) : ℤ) + (Nat.fib a : ℤ) := by
  rcases hq with ⟨t, rfl⟩
  have h1 := lucas_dvd_fib_sub_four_mul_mul (a := a + 2 * k) hk t
  have h2 := lucas_dvd_fib_add_two_mul (a := a) hk
  rw [show a + 2 * k + 4 * k * t = a + 2 * k * (2 * t + 1) by ring] at h1
  have h3 := dvd_add h1 h2
  rwa [show ((Nat.fib (a + 2 * k * (2 * t + 1)) : ℤ) - (Nat.fib (a + 2 * k) : ℤ)) +
      ((Nat.fib (a + 2 * k) : ℤ) + (Nat.fib a : ℤ)) =
      (Nat.fib (a + 2 * k * (2 * t + 1)) : ℤ) + (Nat.fib a : ℤ) by ring] at h3

lemma lucas_dvd_lucas_add_two_mul {a k : ℕ} (hk : Even k) :
    (lucas k : ℤ) ∣ (lucas (a + 2 * k) : ℤ) + (lucas a : ℤ) := by
  refine ⟨lucas (a + k), ?_⟩
  have h := lucas_add_two_mul a k
  rw [hk.neg_one_pow, one_mul] at h
  linarith

lemma lucas_dvd_lucas_sub_four_mul {a k : ℕ} (hk : Even k) :
    (lucas k : ℤ) ∣ (lucas (a + 4 * k) : ℤ) - (lucas a : ℤ) := by
  have h1 := lucas_dvd_lucas_add_two_mul (a := a) hk
  have h2 := lucas_dvd_lucas_add_two_mul (a := a + 2 * k) hk
  rw [show a + 2 * k + 2 * k = a + 4 * k by ring] at h2
  have h3 := dvd_sub h2 h1
  rwa [show ((lucas (a + 4 * k) : ℤ) + (lucas (a + 2 * k) : ℤ)) -
      ((lucas (a + 2 * k) : ℤ) + (lucas a : ℤ)) =
      (lucas (a + 4 * k) : ℤ) - (lucas a : ℤ) by ring] at h3

lemma lucas_dvd_lucas_sub_four_mul_mul {a k : ℕ} (hk : Even k) :
    ∀ t : ℕ, (lucas k : ℤ) ∣ (lucas (a + 4 * k * t) : ℤ) - (lucas a : ℤ)
  | 0 => by simp
  | t + 1 => by
    have ih := lucas_dvd_lucas_sub_four_mul_mul (a := a) hk t
    have hstep := lucas_dvd_lucas_sub_four_mul (a := a + 4 * k * t) hk
    rw [show a + 4 * k * t + 4 * k = a + 4 * k * (t + 1) by ring] at hstep
    have h3 := dvd_add hstep ih
    rwa [show ((lucas (a + 4 * k * (t + 1)) : ℤ) - (lucas (a + 4 * k * t) : ℤ)) +
        ((lucas (a + 4 * k * t) : ℤ) - (lucas a : ℤ)) =
        (lucas (a + 4 * k * (t + 1)) : ℤ) - (lucas a : ℤ) by ring] at h3

lemma lucas_dvd_lucas_add_odd_mul {a k q : ℕ} (hk : Even k) (hq : Odd q) :
    (lucas k : ℤ) ∣ (lucas (a + 2 * k * q) : ℤ) + (lucas a : ℤ) := by
  rcases hq with ⟨t, rfl⟩
  have h1 := lucas_dvd_lucas_sub_four_mul_mul (a := a + 2 * k) hk t
  have h2 := lucas_dvd_lucas_add_two_mul (a := a) hk
  rw [show a + 2 * k + 4 * k * t = a + 2 * k * (2 * t + 1) by ring] at h1
  have h3 := dvd_add h1 h2
  rwa [show ((lucas (a + 2 * k * (2 * t + 1)) : ℤ) - (lucas (a + 2 * k) : ℤ)) +
      ((lucas (a + 2 * k) : ℤ) + (lucas a : ℤ)) =
      (lucas (a + 2 * k * (2 * t + 1)) : ℤ) + (lucas a : ℤ) by ring] at h3

lemma lucas_dvd_fib_two_mul_sub_one {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    (lucas k : ℤ) ∣ (Nat.fib (2 * k - 1) : ℤ) + 1 := by
  have h0 : (lucas k : ℤ) ∣ (Nat.fib (2 * k) : ℤ) := by
    exact_mod_cast (⟨Nat.fib k, by rw [fib_two_mul_eq, mul_comm]⟩ : lucas k ∣ Nat.fib (2 * k))
  have h1 : (lucas k : ℤ) ∣ (Nat.fib (2 * k + 1) : ℤ) + 1 := by
    have := lucas_dvd_fib_add_two_mul (a := 1) hk
    rwa [show 1 + 2 * k = 2 * k + 1 by ring, Nat.fib_one, Nat.cast_one] at this
  have hf : (Nat.fib (2 * k + 1) : ℤ) = Nat.fib (2 * k - 1) + Nat.fib (2 * k) := by
    have hnat : Nat.fib ((2 * k - 1) + 2) = Nat.fib (2 * k - 1) + Nat.fib ((2 * k - 1) + 1) :=
      Nat.fib_add_two
    rw [show (2 * k - 1) + 2 = 2 * k + 1 by omega,
        show (2 * k - 1) + 1 = 2 * k by omega] at hnat
    exact_mod_cast hnat
  have hEq : (Nat.fib (2 * k - 1) : ℤ) + 1 = ((Nat.fib (2 * k + 1) : ℤ) + 1) - (Nat.fib (2 * k) : ℤ) := by
    linarith
  rw [hEq]
  exact dvd_sub h1 h0

lemma lucas_dvd_fib_odd_mul_sub_one {k q : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (hq : Odd q) :
    (lucas k : ℤ) ∣ (Nat.fib (2 * k * q - 1) : ℤ) + 1 := by
  rcases hq with ⟨t, rfl⟩
  have h1 := lucas_dvd_fib_sub_four_mul_mul (a := 2 * k - 1) hk t
  have h2 := lucas_dvd_fib_two_mul_sub_one hk hk2
  have hidx : 2 * k - 1 + 4 * k * t = 2 * k * (2 * t + 1) - 1 := by
    have ha : 1 ≤ 2 * k := by omega
    have hb : 1 ≤ 2 * k * (2 * t + 1) := by nlinarith
    zify [ha, hb]; ring
  rw [hidx] at h1
  have h3 := dvd_add h1 h2
  rwa [show ((Nat.fib (2 * k * (2 * t + 1) - 1) : ℤ) - (Nat.fib (2 * k - 1) : ℤ)) +
      ((Nat.fib (2 * k - 1) : ℤ) + 1) =
      (Nat.fib (2 * k * (2 * t + 1) - 1) : ℤ) + 1 by ring] at h3

lemma lucas_dvd_fib_two_mul_sub_three {k : ℕ} (hk : Even k) (hk2 : 2 ≤ k) :
    (lucas k : ℤ) ∣ (Nat.fib (2 * k - 3) : ℤ) + 2 := by
  have h0 : (lucas k : ℤ) ∣ (Nat.fib (2 * k) : ℤ) := by
    exact_mod_cast (⟨Nat.fib k, by rw [fib_two_mul_eq, mul_comm]⟩ : lucas k ∣ Nat.fib (2 * k))
  have h1 := lucas_dvd_fib_two_mul_sub_one hk hk2
  have hf2 : (Nat.fib (2 * k) : ℤ) = Nat.fib (2 * k - 2) + Nat.fib (2 * k - 1) := by
    have hnat : Nat.fib ((2 * k - 2) + 2) = Nat.fib (2 * k - 2) + Nat.fib ((2 * k - 2) + 1) :=
      Nat.fib_add_two
    rw [show (2 * k - 2) + 2 = 2 * k by omega,
        show (2 * k - 2) + 1 = 2 * k - 1 by omega] at hnat
    exact_mod_cast hnat
  have hf3 : (Nat.fib (2 * k - 1) : ℤ) = Nat.fib (2 * k - 3) + Nat.fib (2 * k - 2) := by
    have hnat : Nat.fib ((2 * k - 3) + 2) = Nat.fib (2 * k - 3) + Nat.fib ((2 * k - 3) + 1) :=
      Nat.fib_add_two
    rw [show (2 * k - 3) + 2 = 2 * k - 1 by omega,
        show (2 * k - 3) + 1 = 2 * k - 2 by omega] at hnat
    exact_mod_cast hnat
  have hEq : (Nat.fib (2 * k - 3) : ℤ) + 2 =
      2 * ((Nat.fib (2 * k - 1) : ℤ) + 1) - (Nat.fib (2 * k) : ℤ) := by
    linarith
  rw [hEq]
  exact dvd_sub (dvd_mul_of_dvd_right h1 2) h0

lemma lucas_dvd_fib_odd_mul_sub_three {k q : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (hq : Odd q) :
    (lucas k : ℤ) ∣ (Nat.fib (2 * k * q - 3) : ℤ) + 2 := by
  rcases hq with ⟨t, rfl⟩
  have h1 := lucas_dvd_fib_sub_four_mul_mul (a := 2 * k - 3) hk t
  have h2 := lucas_dvd_fib_two_mul_sub_three hk hk2
  have hidx : 2 * k - 3 + 4 * k * t = 2 * k * (2 * t + 1) - 3 := by
    have ha : 3 ≤ 2 * k := by omega
    have hb : 3 ≤ 2 * k * (2 * t + 1) := by nlinarith
    zify [ha, hb]; ring
  rw [hidx] at h1
  have h3 := dvd_add h1 h2
  rwa [show ((Nat.fib (2 * k * (2 * t + 1) - 3) : ℤ) - (Nat.fib (2 * k - 3) : ℤ)) +
      ((Nat.fib (2 * k - 3) : ℤ) + 2) =
      (Nat.fib (2 * k * (2 * t + 1) - 3) : ℤ) + 2 by ring] at h3

lemma lucas_dvd_lucas_two_mul_sub_six {k : ℕ} (hk : Even k) (hk4 : 4 ≤ k) :
    (lucas k : ℤ) ∣ (lucas (2 * k - 6) : ℤ) + 18 := by
  have h0 : (lucas k : ℤ) ∣ (lucas (2 * k) : ℤ) + 2 := by
    have := lucas_dvd_lucas_add_two_mul (a := 0) hk
    simpa using this
  have h1 : (lucas k : ℤ) ∣ (lucas (2 * k + 1) : ℤ) + 1 := by
    have := lucas_dvd_lucas_add_two_mul (a := 1) hk
    rw [show 1 + 2 * k = 2 * k + 1 by ring, lucas_one] at this
    simpa using this
  have step : ∀ m : ℕ, (lucas (m + 2) : ℤ) = lucas m + lucas (m + 1) :=
    fun m => by exact_mod_cast lucas_add_two m
  have s1 := step (2 * k - 1)
  have s2 := step (2 * k - 2)
  have s3 := step (2 * k - 3)
  have s4 := step (2 * k - 4)
  have s5 := step (2 * k - 5)
  have s6 := step (2 * k - 6)
  rw [show 2 * k - 1 + 2 = 2 * k + 1 by omega, show 2 * k - 1 + 1 = 2 * k by omega] at s1
  rw [show 2 * k - 2 + 2 = 2 * k by omega, show 2 * k - 2 + 1 = 2 * k - 1 by omega] at s2
  rw [show 2 * k - 3 + 2 = 2 * k - 1 by omega, show 2 * k - 3 + 1 = 2 * k - 2 by omega] at s3
  rw [show 2 * k - 4 + 2 = 2 * k - 2 by omega, show 2 * k - 4 + 1 = 2 * k - 3 by omega] at s4
  rw [show 2 * k - 5 + 2 = 2 * k - 3 by omega, show 2 * k - 5 + 1 = 2 * k - 4 by omega] at s5
  rw [show 2 * k - 6 + 2 = 2 * k - 4 by omega, show 2 * k - 6 + 1 = 2 * k - 5 by omega] at s6
  have hEq : (lucas (2 * k - 6) : ℤ) + 18 =
      13 * ((lucas (2 * k) : ℤ) + 2) - 8 * ((lucas (2 * k + 1) : ℤ) + 1) := by
    linarith
  rw [hEq]
  exact dvd_sub (dvd_mul_of_dvd_right h0 13) (dvd_mul_of_dvd_right h1 8)

lemma lucas_dvd_lucas_odd_mul_sub_six {k q : ℕ} (hk : Even k) (hk4 : 4 ≤ k) (hq : Odd q) :
    (lucas k : ℤ) ∣ (lucas (2 * k * q - 6) : ℤ) + 18 := by
  rcases hq with ⟨t, rfl⟩
  have h1 := lucas_dvd_lucas_sub_four_mul_mul (a := 2 * k - 6) hk t
  have h2 := lucas_dvd_lucas_two_mul_sub_six hk hk4
  have hidx : 2 * k - 6 + 4 * k * t = 2 * k * (2 * t + 1) - 6 := by
    have ha : 6 ≤ 2 * k := by omega
    have hb : 6 ≤ 2 * k * (2 * t + 1) := by nlinarith
    zify [ha, hb]; ring
  rw [hidx] at h1
  have h3 := dvd_add h1 h2
  rwa [show ((lucas (2 * k * (2 * t + 1) - 6) : ℤ) - (lucas (2 * k - 6) : ℤ)) +
      ((lucas (2 * k - 6) : ℤ) + 18) =
      (lucas (2 * k * (2 * t + 1) - 6) : ℤ) + 18 by ring] at h3

/-! ### Part 4: Properties of `lucas (2 ^ t)` and Modular Periodicities -/

lemma lucas_two_pow_mod_four : ∀ t : ℕ, 1 ≤ t → lucas (2 ^ t) % 4 = 3
  | 0, h => by omega
  | 1, _ => by simp
  | t + 2, _ => by
    have ih := lucas_two_pow_mod_four (t + 1) (by omega)
    have hev : Even (2 ^ (t + 1)) := even_two_pow' (by omega)
    have hstep := lucas_two_mul_of_even hev
    rw [show 2 * 2 ^ (t + 1) = 2 ^ (t + 2) by ring] at hstep
    have hsq : lucas (2 ^ (t + 1)) ^ 2 % 4 = 1 := by
      rw [pow_two, Nat.mul_mod, ih]
    omega

lemma lucas_two_pow_mod_three : ∀ t : ℕ, 3 ≤ t → lucas (2 ^ t) % 3 = 2
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | t + 4, _ => by
    have ih := lucas_two_pow_mod_three (t + 3) (by omega)
    have hev : Even (2 ^ (t + 3)) := even_two_pow' (by omega)
    have hstep := lucas_two_mul_of_even hev
    rw [show 2 * 2 ^ (t + 3) = 2 ^ (t + 4) by ring] at hstep
    have hsq : lucas (2 ^ (t + 3)) ^ 2 % 3 = 1 := by
      rw [pow_two, Nat.mul_mod, ih]
    omega

lemma coprime_three_lucas_two_pow {t : ℕ} (ht : 2 ≤ t) : Nat.Coprime 3 (lucas (2 ^ t)) := by
  refine Nat.Prime.coprime_iff_not_dvd (by norm_num) |>.mpr ?_
  intro hdvd
  have hmod0 : lucas (2 ^ t) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  by_cases ht2 : t = 2
  · subst ht2
    have : lucas (2 ^ 2) % 3 = 1 := by decide
    omega
  · have := lucas_two_pow_mod_three t (by omega)
    omega

lemma coprime_two_lucas_two_pow {t : ℕ} (ht : 1 ≤ t) : Nat.Coprime 2 (lucas (2 ^ t)) := by
  have h := lucas_two_pow_mod_four t ht
  refine Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr ?_
  omega

lemma fib_add_six_mod_four (n : ℕ) : Nat.fib (n + 6) % 4 = Nat.fib n % 4 := by
  have h2 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  have h5 : Nat.fib (n + 5) = Nat.fib (n + 3) + Nat.fib (n + 4) := Nat.fib_add_two
  have h6 : Nat.fib (n + 6) = Nat.fib (n + 4) + Nat.fib (n + 5) := Nat.fib_add_two
  omega

lemma fib_mod_four_eq (n : ℕ) : Nat.fib n % 4 = Nat.fib (n % 6) % 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 6
    · rw [Nat.mod_eq_of_lt hlt]
    · have h1 : n = (n - 6) + 6 := by omega
      conv_lhs => rw [h1, fib_add_six_mod_four]
      rw [ih (n - 6) (by omega)]
      congr 2
      omega

lemma lucas_add_twelve_mod_eight (n : ℕ) : lucas (n + 12) % 8 = lucas n % 8 := by
  have h2 : lucas (n + 2) = lucas n + lucas (n + 1) := lucas_add_two n
  have h3 : lucas (n + 3) = lucas (n + 1) + lucas (n + 2) := lucas_add_two (n + 1)
  have h4 : lucas (n + 4) = lucas (n + 2) + lucas (n + 3) := lucas_add_two (n + 2)
  have h5 : lucas (n + 5) = lucas (n + 3) + lucas (n + 4) := lucas_add_two (n + 3)
  have h6 : lucas (n + 6) = lucas (n + 4) + lucas (n + 5) := lucas_add_two (n + 4)
  have h7 : lucas (n + 7) = lucas (n + 5) + lucas (n + 6) := lucas_add_two (n + 5)
  have h8 : lucas (n + 8) = lucas (n + 6) + lucas (n + 7) := lucas_add_two (n + 6)
  have h9 : lucas (n + 9) = lucas (n + 7) + lucas (n + 8) := lucas_add_two (n + 7)
  have h10 : lucas (n + 10) = lucas (n + 8) + lucas (n + 9) := lucas_add_two (n + 8)
  have h11 : lucas (n + 11) = lucas (n + 9) + lucas (n + 10) := lucas_add_two (n + 9)
  have h12 : lucas (n + 12) = lucas (n + 10) + lucas (n + 11) := lucas_add_two (n + 10)
  omega

lemma lucas_mod_eight_eq (n : ℕ) : lucas n % 8 = lucas (n % 12) % 8 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 12
    · rw [Nat.mod_eq_of_lt hlt]
    · have h1 : n = (n - 12) + 12 := by omega
      conv_lhs => rw [h1, lucas_add_twelve_mod_eight]
      rw [ih (n - 12) (by omega)]
      congr 2
      omega

lemma lucas_add_eight_mod_three (n : ℕ) : lucas (n + 8) % 3 = lucas n % 3 := by
  have h2 : lucas (n + 2) = lucas n + lucas (n + 1) := lucas_add_two n
  have h3 : lucas (n + 3) = lucas (n + 1) + lucas (n + 2) := lucas_add_two (n + 1)
  have h4 : lucas (n + 4) = lucas (n + 2) + lucas (n + 3) := lucas_add_two (n + 2)
  have h5 : lucas (n + 5) = lucas (n + 3) + lucas (n + 4) := lucas_add_two (n + 3)
  have h6 : lucas (n + 6) = lucas (n + 4) + lucas (n + 5) := lucas_add_two (n + 4)
  have h7 : lucas (n + 7) = lucas (n + 5) + lucas (n + 6) := lucas_add_two (n + 5)
  have h8 : lucas (n + 8) = lucas (n + 6) + lucas (n + 7) := lucas_add_two (n + 6)
  omega

lemma lucas_mod_three_eq (n : ℕ) : lucas n % 3 = lucas (n % 8) % 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 8
    · rw [Nat.mod_eq_of_lt hlt]
    · have h1 : n = (n - 8) + 8 := by omega
      conv_lhs => rw [h1, lucas_add_eight_mod_three]
      rw [ih (n - 8) (by omega)]
      congr 2
      omega

lemma fib_odd_of_not_dvd_three {n : ℕ} (h3 : ¬ (3 ∣ n)) : Odd (Nat.fib n) := by
  have h := fib_mod_four_eq n
  have hm : n % 6 < 6 := Nat.mod_lt n (by omega)
  rw [Nat.odd_iff]
  interval_cases hval : n % 6
  · omega
  · rw [show Nat.fib 1 % 4 = 1 by decide] at h; omega
  · rw [show Nat.fib 2 % 4 = 1 by decide] at h; omega
  · omega
  · rw [show Nat.fib 4 % 4 = 3 by decide] at h; omega
  · rw [show Nat.fib 5 % 4 = 1 by decide] at h; omega

lemma lucas_odd_of_not_dvd_three {n : ℕ} (h3 : ¬ (3 ∣ n)) : Odd (lucas n) := by
  have h := lucas_mod_eight_eq n
  have hm : n % 12 < 12 := Nat.mod_lt n (by omega)
  rw [Nat.odd_iff]
  interval_cases hval : n % 12
  · omega
  · rw [show lucas 1 % 8 = 1 by decide] at h; omega
  · rw [show lucas 2 % 8 = 3 by decide] at h; omega
  · omega
  · rw [show lucas 4 % 8 = 7 by decide] at h; omega
  · rw [show lucas 5 % 8 = 3 by decide] at h; omega
  · omega
  · rw [show lucas 7 % 8 = 5 by decide] at h; omega
  · rw [show lucas 8 % 8 = 7 by decide] at h; omega
  · omega
  · rw [show lucas 10 % 8 = 3 by decide] at h; omega
  · rw [show lucas 11 % 8 = 7 by decide] at h; omega

lemma coprime_fib_lucas_of_not_dvd_three {n : ℕ} (h3 : ¬ (3 ∣ n)) :
    Nat.Coprime (Nat.fib n) (lucas n) := by
  have hg := gcd_fib_lucas_dvd_two n
  have hodd := fib_odd_of_not_dvd_three h3
  have hgodd : Odd (Nat.gcd (Nat.fib n) (lucas n)) :=
    hodd.of_dvd_nat (Nat.gcd_dvd_left _ _)
  have hle : Nat.gcd (Nat.fib n) (lucas n) ≤ 2 := Nat.le_of_dvd (by omega) hg
  rw [Nat.Coprime]
  rcases hgodd with ⟨j, hj⟩
  omega

lemma fib_mod_four_eq_two_of_odd_dvd_three {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) :
    Nat.fib n % 4 = 2 := by
  have h := fib_mod_four_eq n
  have hm : n % 6 = 3 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  rw [hm] at h
  exact h

lemma lucas_mod_eight_ne_zero (n : ℕ) : lucas n % 8 ≠ 0 := by
  rw [lucas_mod_eight_eq]
  have hm : n % 12 < 12 := Nat.mod_lt n (by omega)
  interval_cases n % 12 <;> decide

lemma lucas_mod_four_eq_two_iff (n : ℕ) : lucas n % 4 = 2 ↔ 6 ∣ n := by
  have h := lucas_mod_eight_eq n
  have hm : n % 12 < 12 := Nat.mod_lt n (by omega)
  interval_cases hval : n % 12
  · rw [show lucas 0 % 8 = 2 by decide] at h; constructor <;> intro _ <;> omega
  · rw [show lucas 1 % 8 = 1 by decide] at h; constructor <;> intro _ <;> omega
  · rw [show lucas 2 % 8 = 3 by decide] at h; constructor <;> intro _ <;> omega
  · rw [show lucas 3 % 8 = 4 by decide] at h; constructor <;> intro _ <;> omega
  · rw [show lucas 4 % 8 = 7 by decide] at h; constructor <;> intro _ <;> omega
  · rw [show lucas 5 % 8 = 3 by decide] at h; constructor <;> intro _ <;> omega
  · rw [show lucas 6 % 8 = 2 by decide] at h; constructor <;> intro _ <;> omega
  · rw [show lucas 7 % 8 = 5 by decide] at h; constructor <;> intro _ <;> omega
  · rw [show lucas 8 % 8 = 7 by decide] at h; constructor <;> intro _ <;> omega
  · rw [show lucas 9 % 8 = 4 by decide] at h; constructor <;> intro _ <;> omega
  · rw [show lucas 10 % 8 = 3 by decide] at h; constructor <;> intro _ <;> omega
  · rw [show lucas 11 % 8 = 7 by decide] at h; constructor <;> intro _ <;> omega

lemma lucas_mod_eight_eq_four_of_odd_dvd_three {n : ℕ} (hodd : Odd n) (h3 : 3 ∣ n) :
    lucas n % 8 = 4 := by
  have h := lucas_mod_eight_eq n
  have hm : n % 12 = 3 ∨ n % 12 = 9 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  rcases hm with hm | hm <;> rw [hm] at h <;> exact h

lemma lucas_mod_three_eq_one_of_mod_eight_eq_four {n : ℕ} (h : n % 8 = 4) :
    lucas n % 3 = 1 := by
  rw [lucas_mod_three_eq, h]
  decide

/-! ### Part 5: Cohn's Four Theorems (via quadratic nonresidue `-1` mod `L_{2^t}`) -/

/-- Theorem 1: No positive even `n ≠ 6` satisfies `L_n = 2 * x^2`. -/
lemma lucas_ne_two_mul_sq {n : ℕ} (hn : 0 < n) (hev : Even n) (hne6 : n ≠ 6) :
    ¬ ∃ x : ℕ, lucas n = 2 * x ^ 2 := by
  rintro ⟨x, hx⟩
  have hxodd : Odd x := by
    by_contra hne
    have hxe : Even x := Nat.not_odd_iff_even.mp hne
    rcases hxe with ⟨y, rfl⟩
    have h8 : lucas n % 8 = 0 := by
      rw [hx]
      ring_nf
      omega
    exact lucas_mod_eight_ne_zero n h8
  have hmod4 : lucas n % 4 = 2 := by
    rcases hxodd with ⟨y, rfl⟩
    rw [hx]
    ring_nf
    omega
  have h6 : 6 ∣ n := (lucas_mod_four_eq_two_iff n).mp hmod4
  have hmod8 : n % 8 = 0 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 6 := by
    rcases hev with ⟨k, rfl⟩
    omega
  rcases hmod8 with h0 | h2 | h4 | h6r
  · -- 8 ∣ n
    obtain ⟨t, q, ht2, hq, hEq⟩ :=
      exists_two_mul_two_pow_mul_odd_of_dvd_eight (d := n) (by omega) (Nat.dvd_of_mod_eq_zero h0)
    have hk_ev : Even (2 ^ t) := even_two_pow' (by omega)
    have hdvd := lucas_dvd_lucas_add_odd_mul (a := 0) hk_ev hq
    rw [zero_add, ← hEq, lucas_zero, hx] at hdvd
    have hdvd' : (lucas (2 ^ t) : ℤ) ∣ 2 * ((x : ℤ) ^ 2 + (1 : ℕ) ^ 2) := by
      convert hdvd using 1; push_cast; ring
    have hcop2 : IsCoprime (lucas (2 ^ t) : ℤ) 2 := by
      exact_mod_cast (coprime_two_lucas_two_pow (by omega)).symm.isCoprime
    have hdvd2 := hcop2.dvd_of_dvd_mul_left hdvd'
    exact not_dvd_sq_add_sq_of_mod_four_eq_three (lucas_two_pow_mod_four t (by omega))
      (Nat.coprime_one_left _) x hdvd2
  · -- n % 8 = 2, so 8 ∣ (n + 6)
    obtain ⟨t, q, ht2, hq, hEq⟩ :=
      exists_two_mul_two_pow_mul_odd_of_dvd_eight (d := n + 6) (by omega)
        (Nat.dvd_of_mod_eq_zero (by omega))
    have hk_ev : Even (2 ^ t) := even_two_pow' (by omega)
    have hk4 : 4 ≤ 2 ^ t := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht2
    have hdvd := lucas_dvd_lucas_odd_mul_sub_six hk_ev hk4 hq
    rw [← hEq, Nat.add_sub_cancel, hx] at hdvd
    have hdvd' : (lucas (2 ^ t) : ℤ) ∣ 2 * ((x : ℤ) ^ 2 + (3 : ℕ) ^ 2) := by
      convert hdvd using 1; push_cast; ring
    have hcop2 : IsCoprime (lucas (2 ^ t) : ℤ) 2 := by
      exact_mod_cast (coprime_two_lucas_two_pow (by omega)).symm.isCoprime
    have hdvd2 := hcop2.dvd_of_dvd_mul_left hdvd'
    exact not_dvd_sq_add_sq_of_mod_four_eq_three (lucas_two_pow_mod_four t (by omega))
      (coprime_three_lucas_two_pow ht2) x hdvd2
  · -- n % 8 = 4: L_n ≡ 1 (mod 3), impossible for 2 * x^2
    have h3 := lucas_mod_three_eq_one_of_mod_eight_eq_four h4
    rw [hx] at h3
    have hx3 : x % 3 < 3 := Nat.mod_lt x (by omega)
    have hsq3 : (2 * x ^ 2) % 3 = (2 * (x % 3) ^ 2) % 3 := by
      rw [Nat.mul_mod, pow_two, Nat.mul_mod x x, ← pow_two, ← Nat.mul_mod]
    rw [hsq3] at h3
    interval_cases x % 3 <;> omega
  · -- n % 8 = 6 and n ≠ 6, so 8 ∣ (n - 6) and n - 6 > 0
    have hgt6 : 6 < n := by omega
    obtain ⟨t, q, ht2, hq, hEq⟩ :=
      exists_two_mul_two_pow_mul_odd_of_dvd_eight (d := n - 6) (by omega)
        (Nat.dvd_of_mod_eq_zero (by omega))
    have hk_ev : Even (2 ^ t) := even_two_pow' (by omega)
    have hdvd := lucas_dvd_lucas_add_odd_mul (a := 6) hk_ev hq
    rw [← hEq, show 6 + (n - 6) = n by omega, hx] at hdvd
    have hl6 : lucas 6 = 18 := by decide
    rw [hl6] at hdvd
    have hdvd' : (lucas (2 ^ t) : ℤ) ∣ 2 * ((x : ℤ) ^ 2 + (3 : ℕ) ^ 2) := by
      convert hdvd using 1; push_cast; ring
    have hcop2 : IsCoprime (lucas (2 ^ t) : ℤ) 2 := by
      exact_mod_cast (coprime_two_lucas_two_pow (by omega)).symm.isCoprime
    have hdvd2 := hcop2.dvd_of_dvd_mul_left hdvd'
    exact not_dvd_sq_add_sq_of_mod_four_eq_three (lucas_two_pow_mod_four t (by omega))
      (coprime_three_lucas_two_pow ht2) x hdvd2

/-- Theorem 2: No odd `m ∉ {1, 3}` has `L_m` a square. -/
lemma lucas_ne_sq_of_odd {m : ℕ} (hodd : Odd m) (hne1 : m ≠ 1) (hne3 : m ≠ 3) :
    ¬ IsSquare (lucas m) := by
  rintro ⟨x, hx⟩
  have hmod4 : m % 4 = 1 ∨ m % 4 = 3 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  rcases hmod4 with h1 | h3
  · have hm5 : 5 ≤ m := by omega
    obtain ⟨t, q, ht1, hq, hEq⟩ :=
      exists_two_mul_two_pow_mul_odd_of_dvd_four (d := m - 1) (by omega)
        (Nat.dvd_of_mod_eq_zero (by omega))
    have hk_ev : Even (2 ^ t) := even_two_pow' (by omega)
    have hdvd := lucas_dvd_lucas_add_odd_mul (a := 1) hk_ev hq
    rw [← hEq, show 1 + (m - 1) = m by omega, lucas_one, hx] at hdvd
    have hdvd' : (lucas (2 ^ t) : ℤ) ∣ (x : ℤ) ^ 2 + (1 : ℕ) ^ 2 := by
      convert hdvd using 1; push_cast; ring
    exact not_dvd_sq_add_sq_of_mod_four_eq_three (lucas_two_pow_mod_four t ht1)
      (Nat.coprime_one_left _) x hdvd'
  · have hm7 : 7 ≤ m := by omega
    obtain ⟨t, q, ht1, hq, hEq⟩ :=
      exists_two_mul_two_pow_mul_odd_of_dvd_four (d := m - 3) (by omega)
        (Nat.dvd_of_mod_eq_zero (by omega))
    have hk_ev : Even (2 ^ t) := even_two_pow' (by omega)
    have hdvd := lucas_dvd_lucas_add_odd_mul (a := 3) hk_ev hq
    rw [← hEq, show 3 + (m - 3) = m by omega, lucas_three, hx] at hdvd
    have hdvd' : (lucas (2 ^ t) : ℤ) ∣ (x : ℤ) ^ 2 + (2 : ℕ) ^ 2 := by
      convert hdvd using 1; push_cast; ring
    exact not_dvd_sq_add_sq_of_mod_four_eq_three (lucas_two_pow_mod_four t ht1)
      (coprime_two_lucas_two_pow ht1) x hdvd'

/-- Theorem 3: No odd `m ≠ 1` has `F_m` a square. -/
lemma fib_ne_sq_of_odd {m : ℕ} (hodd : Odd m) (hne1 : m ≠ 1) :
    ¬ IsSquare (Nat.fib m) := by
  rintro ⟨x, hx⟩
  have hmod4 : m % 4 = 1 ∨ m % 4 = 3 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  rcases hmod4 with h1 | h3
  · have hm5 : 5 ≤ m := by omega
    obtain ⟨t, q, ht1, hq, hEq⟩ :=
      exists_two_mul_two_pow_mul_odd_of_dvd_four (d := m - 1) (by omega)
        (Nat.dvd_of_mod_eq_zero (by omega))
    have hk_ev : Even (2 ^ t) := even_two_pow' (by omega)
    have hdvd := lucas_dvd_fib_add_odd_mul (a := 1) hk_ev hq
    rw [← hEq, show 1 + (m - 1) = m by omega, Nat.fib_one, hx] at hdvd
    have hdvd' : (lucas (2 ^ t) : ℤ) ∣ (x : ℤ) ^ 2 + (1 : ℕ) ^ 2 := by
      convert hdvd using 1; push_cast; ring
    exact not_dvd_sq_add_sq_of_mod_four_eq_three (lucas_two_pow_mod_four t ht1)
      (Nat.coprime_one_left _) x hdvd'
  · obtain ⟨t, q, ht1, hq, hEq⟩ :=
      exists_two_mul_two_pow_mul_odd_of_dvd_four (d := m + 1) (by omega)
        (Nat.dvd_of_mod_eq_zero (by omega))
    have hk_ev : Even (2 ^ t) := even_two_pow' (by omega)
    have hk2 : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
    have hdvd := lucas_dvd_fib_odd_mul_sub_one hk_ev hk2 hq
    rw [← hEq, Nat.add_sub_cancel, hx] at hdvd
    have hdvd' : (lucas (2 ^ t) : ℤ) ∣ (x : ℤ) ^ 2 + (1 : ℕ) ^ 2 := by
      convert hdvd using 1; push_cast; ring
    exact not_dvd_sq_add_sq_of_mod_four_eq_three (lucas_two_pow_mod_four t ht1)
      (Nat.coprime_one_left _) x hdvd'

/-- Theorem 4: No odd `m ≠ 3` satisfies `F_m = 2 * x^2`. -/
lemma fib_ne_two_mul_sq_of_odd {m : ℕ} (hodd : Odd m) (hne3 : m ≠ 3) :
    ¬ ∃ x : ℕ, Nat.fib m = 2 * x ^ 2 := by
  rintro ⟨x, hx⟩
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.fib_one] at hx
    omega
  have hmod4 : m % 4 = 1 ∨ m % 4 = 3 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  rcases hmod4 with h1 | h3
  · obtain ⟨t, q, ht1, hq, hEq⟩ :=
      exists_two_mul_two_pow_mul_odd_of_dvd_four (d := m + 3) (by omega)
        (Nat.dvd_of_mod_eq_zero (by omega))
    have hk_ev : Even (2 ^ t) := even_two_pow' (by omega)
    have hk2 : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
    have hdvd := lucas_dvd_fib_odd_mul_sub_three hk_ev hk2 hq
    rw [← hEq, Nat.add_sub_cancel, hx] at hdvd
    have hdvd' : (lucas (2 ^ t) : ℤ) ∣ 2 * ((x : ℤ) ^ 2 + (1 : ℕ) ^ 2) := by
      convert hdvd using 1; push_cast; ring
    have hcop2 : IsCoprime (lucas (2 ^ t) : ℤ) 2 := by
      exact_mod_cast (coprime_two_lucas_two_pow ht1).symm.isCoprime
    have hdvd2 := hcop2.dvd_of_dvd_mul_left hdvd'
    exact not_dvd_sq_add_sq_of_mod_four_eq_three (lucas_two_pow_mod_four t ht1)
      (Nat.coprime_one_left _) x hdvd2
  · have hm7 : 7 ≤ m := by omega
    obtain ⟨t, q, ht1, hq, hEq⟩ :=
      exists_two_mul_two_pow_mul_odd_of_dvd_four (d := m - 3) (by omega)
        (Nat.dvd_of_mod_eq_zero (by omega))
    have hk_ev : Even (2 ^ t) := even_two_pow' (by omega)
    have hdvd := lucas_dvd_fib_add_odd_mul (a := 3) hk_ev hq
    rw [← hEq, show 3 + (m - 3) = m by omega, hx] at hdvd
    have hf3 : Nat.fib 3 = 2 := by decide
    rw [hf3] at hdvd
    have hdvd' : (lucas (2 ^ t) : ℤ) ∣ 2 * ((x : ℤ) ^ 2 + (1 : ℕ) ^ 2) := by
      convert hdvd using 1; push_cast; ring
    have hcop2 : IsCoprime (lucas (2 ^ t) : ℤ) 2 := by
      exact_mod_cast (coprime_two_lucas_two_pow ht1).symm.isCoprime
    have hdvd2 := hcop2.dvd_of_dvd_mul_left hdvd'
    exact not_dvd_sq_add_sq_of_mod_four_eq_three (lucas_two_pow_mod_four t ht1)
      (Nat.coprime_one_left _) x hdvd2

/-! ### Part 6: Explicit Divisor Counts for Small Cases -/

lemma card_divisors_fib_16 : (Nat.fib 16).divisors.card = 8 := by
  have hval : Nat.fib 16 = 3 * (7 * 47) := by decide
  rw [hval,
      Nat.Coprime.card_divisors_mul (by norm_num),
      Nat.Coprime.card_divisors_mul (by norm_num),
      card_divisors_prime (p := 3) (by norm_num),
      card_divisors_prime (p := 7) (by norm_num),
      card_divisors_prime (p := 47) (by norm_num)]

lemma card_divisors_fib_32 : (Nat.fib 32).divisors.card = 16 := by
  have hval : Nat.fib 32 = 3 * (7 * (47 * 2207)) := by decide
  rw [hval,
      Nat.Coprime.card_divisors_mul (by norm_num),
      Nat.Coprime.card_divisors_mul (by norm_num),
      Nat.Coprime.card_divisors_mul (by norm_num),
      card_divisors_prime (p := 3) (by norm_num),
      card_divisors_prime (p := 7) (by norm_num),
      card_divisors_prime (p := 47) (by norm_num),
      card_divisors_prime (p := 2207) (by norm_num)]

lemma card_divisors_fib_64 : (Nat.fib 64).divisors.card = 64 := by
  have hval : Nat.fib 64 = 3 * (7 * (47 * (2207 * (1087 * 4481)))) := by decide
  rw [hval,
      Nat.Coprime.card_divisors_mul (by norm_num),
      Nat.Coprime.card_divisors_mul (by norm_num),
      Nat.Coprime.card_divisors_mul (by norm_num),
      Nat.Coprime.card_divisors_mul (by norm_num),
      Nat.Coprime.card_divisors_mul (by norm_num),
      card_divisors_prime (p := 3) (by norm_num),
      card_divisors_prime (p := 7) (by norm_num),
      card_divisors_prime (p := 47) (by norm_num),
      card_divisors_prime (p := 2207) (by norm_num),
      card_divisors_prime (p := 1087) (by norm_num),
      card_divisors_prime (p := 4481) (by norm_num)]

lemma four_dvd_card_divisors_lucas_64 : 4 ∣ (lucas 64).divisors.card := by
  have hval : lucas 64 = 127 * 186812208641 := by decide
  rw [hval, Nat.Coprime.card_divisors_mul (by norm_num),
      card_divisors_prime (p := 127) (by norm_num)]
  have hnsq : ¬ IsSquare (186812208641 : ℕ) := by
    rintro ⟨k, hk⟩
    have h3 : (k * k) % 3 = 2 := by omega
    have hkm : (k * k) % 3 = ((k % 3) * (k % 3)) % 3 := Nat.mul_mod k k 3
    rw [hkm] at h3
    have : k % 3 < 3 := Nat.mod_lt k (by omega)
    interval_cases k % 3 <;> omega
  have h2 := even_card_divisors_of_not_isSquare (by norm_num) hnsq
  rcases h2 with ⟨m, hm⟩
  exact ⟨m, by omega⟩

lemma two_pow_eight_dvd_card_divisors_fib_128 : 2 ^ 8 ∣ (Nat.fib 128).divisors.card := by
  have h128 : Nat.fib 128 = Nat.fib 64 * lucas 64 := by
    rw [show (128 : ℕ) = 2 * 64 by norm_num, fib_two_mul_eq]
  have hcop : Nat.Coprime (Nat.fib 64) (lucas 64) :=
    coprime_fib_lucas_of_not_dvd_three (by omega)
  rw [h128, hcop.card_divisors_mul, card_divisors_fib_64]
  rcases four_dvd_card_divisors_lucas_64 with ⟨k, hk⟩
  exact ⟨k, by omega⟩

/-! ### Part 7: Inductive 2-adic Bounds on Divisor Counts -/

lemma lucas_even_not_isSquare {k : ℕ} (hk : Even k) : ¬ IsSquare (lucas (2 * k)) := by
  rintro ⟨x, hx⟩
  have h := lucas_two_mul_of_even hk
  rw [hx] at h
  have h1 : (x * x) % 4 = ((x % 4) * (x % 4)) % 4 := Nat.mul_mod x x 4
  have h2 : (lucas k ^ 2) % 4 = ((lucas k % 4) * (lucas k % 4)) % 4 := by
    rw [pow_two, Nat.mul_mod]
  have hx4 : x % 4 < 4 := Nat.mod_lt x (by omega)
  have hl4 : lucas k % 4 < 4 := Nat.mod_lt (lucas k) (by omega)
  interval_cases x % 4 <;> interval_cases lucas k % 4 <;> omega

lemma lucas_two_mul_odd_not_isSquare {m : ℕ} (hodd : Odd m) (h3 : ¬ (3 ∣ m)) :
    ¬ IsSquare (lucas (2 * m)) := by
  rintro ⟨x, hx⟩
  have h := lucas_two_mul_of_odd hodd
  have hlodd := lucas_odd_of_not_dvd_three h3
  rcases hlodd with ⟨y, hy⟩
  rw [hx, hy] at h
  have h1 : (x * x) % 4 = ((x % 4) * (x % 4)) % 4 := Nat.mul_mod x x 4
  have hx4 : x % 4 < 4 := Nat.mod_lt x (by omega)
  have hmod : (x * x) % 4 = 3 := by
    have : (2 * y + 1) ^ 2 + 2 = 4 * (y * y + y) + 3 := by ring
    omega
  rw [h1] at hmod
  interval_cases x % 4 <;> omega

lemma case_power_of_two {a : ℕ} (ha : 7 ≤ a) :
    2 ^ (a + 1) ∣ (Nat.fib (2 ^ a)).divisors.card := by
  induction a, ha using Nat.le_induction with
  | base => exact two_pow_eight_dvd_card_divisors_fib_128
  | succ a ha ih =>
    have h2 : Nat.fib (2 ^ (a + 1)) = Nat.fib (2 ^ a) * lucas (2 ^ a) := by
      rw [pow_succ', fib_two_mul_eq]
    have hndvd3 : ¬ (3 ∣ 2 ^ a) := by
      intro h3
      have h32 : 3 ∣ 2 := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h3)
      omega
    have hcop := coprime_fib_lucas_of_not_dvd_three hndvd3
    rw [h2, hcop.card_divisors_mul]
    have hnsq : ¬ IsSquare (lucas (2 ^ a)) := by
      have heq : 2 ^ a = 2 * 2 ^ (a - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [heq]
      exact lucas_even_not_isSquare (even_two_pow' (by omega))
    have h2dvd := even_card_divisors_of_not_isSquare (lucas_pos _).ne' hnsq
    rw [pow_succ]
    exact mul_dvd_mul ih h2dvd

lemma case_not_dvd_three {m : ℕ} (hodd : Odd m) (hm1 : m ≠ 1) (h3 : ¬ (3 ∣ m)) :
    ∀ a : ℕ, 2 ^ (a + 1) ∣ (Nat.fib (2 ^ a * m)).divisors.card
  | 0 => by
    simp only [zero_add, pow_one, pow_zero, one_mul]
    have hm0 : 0 < m := by rcases hodd with ⟨k, rfl⟩; omega
    exact even_card_divisors_of_not_isSquare (Nat.fib_pos.mpr hm0).ne' (fib_ne_sq_of_odd hodd hm1)
  | a + 1 => by
    have ih := case_not_dvd_three hodd hm1 h3 a
    have h2 : Nat.fib (2 ^ (a + 1) * m) = Nat.fib (2 ^ a * m) * lucas (2 ^ a * m) := by
      rw [pow_succ', mul_assoc, fib_two_mul_eq]
    have hndvd3 : ¬ (3 ∣ 2 ^ a * m) := by
      intro hd
      rcases (Nat.Prime.dvd_mul (by norm_num)).mp hd with h32 | h3m
      · have : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num) h32
        omega
      · exact h3 h3m
    have hcop := coprime_fib_lucas_of_not_dvd_three hndvd3
    rw [h2, hcop.card_divisors_mul]
    have hnsq : ¬ IsSquare (lucas (2 ^ a * m)) := by
      cases a with
      | zero =>
        simp only [pow_zero, one_mul]
        have hm3 : m ≠ 3 := by intro h; subst h; exact h3 (dvd_refl 3)
        exact lucas_ne_sq_of_odd hodd hm1 hm3
      | succ a =>
        cases a with
        | zero =>
          rw [pow_one]
          exact lucas_two_mul_odd_not_isSquare hodd h3
        | succ a =>
          have heq : 2 ^ (a + 2) * m = 2 * (2 ^ (a + 1) * m) := by ring
          rw [heq]
          exact lucas_even_not_isSquare (Even.mul_right (even_two_pow' (by omega)) m)
    have h2dvd := even_card_divisors_of_not_isSquare (lucas_pos _).ne' hnsq
    rw [pow_succ]
    exact mul_dvd_mul ih h2dvd

lemma coprime_odd_parts_of_fib_lucas {k e r c l : ℕ}
    (hf : Nat.fib k = 2 ^ e * r) (hl : lucas k = 2 ^ c * l) (hr : Odd r) :
    Nat.Coprime r l := by
  have hg : Nat.gcd r l ∣ Nat.gcd (Nat.fib k) (lucas k) := by
    refine Nat.dvd_gcd ?_ ?_
    · rw [hf]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left r l) _
    · rw [hl]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right r l) _
  have hg2 : Nat.gcd r l ∣ 2 := dvd_trans hg (gcd_fib_lucas_dvd_two k)
  have hgodd : Odd (Nat.gcd r l) := hr.of_dvd_nat (Nat.gcd_dvd_left r l)
  have hle : Nat.gcd r l ≤ 2 := Nat.le_of_dvd (by omega) hg2
  rw [Nat.Coprime]
  rcases hgodd with ⟨v, hv⟩
  omega

lemma case_dvd_three_gt_three {m : ℕ} (hodd : Odd m) (h3 : 3 ∣ m) (hm3 : m ≠ 3) :
    ∀ a : ℕ, ∃ e r : ℕ, Nat.fib (2 ^ a * m) = 2 ^ e * r ∧ Odd r ∧ 2 ^ (a + 1) ∣ r.divisors.card
  | 0 => by
    have hf4 := fib_mod_four_eq_two_of_odd_dvd_three hodd h3
    let r := Nat.fib m / 2
    have hEq : Nat.fib m = 2 ^ 1 * r := by omega
    have hrodd : Odd r := by rw [Nat.odd_iff]; omega
    have hr0 : r ≠ 0 := by rcases hrodd with ⟨k, hk⟩; omega
    have hnsq : ¬ IsSquare r := by
      rintro ⟨x, hx⟩
      refine fib_ne_two_mul_sq_of_odd hodd hm3 ⟨x, ?_⟩
      rw [hEq, pow_one, hx, pow_two]
    refine ⟨1, r, by simpa using hEq, hrodd, ?_⟩
    simpa using even_card_divisors_of_not_isSquare hr0 hnsq
  | a + 1 => by
    obtain ⟨e, r, hfr, hrodd, h2r⟩ := case_dvd_three_gt_three hodd h3 hm3 a
    have h2 : Nat.fib (2 ^ (a + 1) * m) = Nat.fib (2 ^ a * m) * lucas (2 ^ a * m) := by
      rw [pow_succ', mul_assoc, fib_two_mul_eq]
    cases a with
    | zero =>
      simp only [pow_zero, one_mul] at hfr h2 ⊢
      have hl8 := lucas_mod_eight_eq_four_of_odd_dvd_three hodd h3
      let l := lucas m / 4
      have hlEq : lucas m = 2 ^ 2 * l := by omega
      have hlodd : Odd l := by rw [Nat.odd_iff]; omega
      have hl0 : l ≠ 0 := by rcases hlodd with ⟨k, hk⟩; omega
      have hnsq : ¬ IsSquare l := by
        rintro ⟨x, hx⟩
        have hm1 : m ≠ 1 := by intro h; subst h; omega
        refine lucas_ne_sq_of_odd hodd hm1 hm3 ⟨2 * x, ?_⟩
        rw [hlEq, hx]; ring
      have hcop := coprime_odd_parts_of_fib_lucas hfr hlEq hrodd
      refine ⟨e + 2, r * l, ?_, hrodd.mul hlodd, ?_⟩
      · rw [h2, hfr, hlEq, pow_add]; ring
      · rw [hcop.card_divisors_mul, pow_succ]
        exact mul_dvd_mul h2r (even_card_divisors_of_not_isSquare hl0 hnsq)
    | succ a =>
      have h6 : 6 ∣ 2 ^ (a + 1) * m := by
        rcases h3 with ⟨u, rfl⟩
        exact ⟨2 ^ a * u, by rw [pow_succ']; ring⟩
      have hl4 := (lucas_mod_four_eq_two_iff (2 ^ (a + 1) * m)).mpr h6
      let l := lucas (2 ^ (a + 1) * m) / 2
      have hlEq : lucas (2 ^ (a + 1) * m) = 2 ^ 1 * l := by omega
      have hlodd : Odd l := by rw [Nat.odd_iff]; omega
      have hl0 : l ≠ 0 := by rcases hlodd with ⟨k, hk⟩; omega
      have hgt6 : 2 ^ (a + 1) * m ≠ 6 := by
        have hm9 : 9 ≤ m := by
          rcases hodd with ⟨k, rfl⟩
          omega
        have hp2 : 2 ≤ 2 ^ (a + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith
      have hpos : 0 < 2 ^ (a + 1) * m := by
        have hm0 : 0 < m := by rcases hodd with ⟨k, rfl⟩; omega
        positivity
      have hnsq : ¬ IsSquare l := by
        rintro ⟨x, hx⟩
        refine lucas_ne_two_mul_sq hpos (Even.mul_right (even_two_pow' (by omega)) m) hgt6 ⟨x, ?_⟩
        rw [hlEq, pow_one, hx, pow_two]
      have hcop := coprime_odd_parts_of_fib_lucas hfr hlEq hrodd
      refine ⟨e + 1, r * l, ?_, hrodd.mul hlodd, ?_⟩
      · rw [h2, hfr, hlEq, pow_add]; ring
      · rw [hcop.card_divisors_mul, pow_succ]
        exact mul_dvd_mul h2r (even_card_divisors_of_not_isSquare hl0 hnsq)

lemma case_three_mul_two_pow {a : ℕ} (ha : 5 ≤ a) :
    ∃ e r : ℕ, Nat.fib (2 ^ a * 3) = 2 ^ e * r ∧ Odd r ∧ 2 ^ (a + 1) ∣ r.divisors.card := by
  induction a, ha using Nat.le_induction with
  | base =>
    let r : ℕ := 9 * (7 * (23 * (47 * (1103 * (769 * (2207 * 3167))))))
    refine ⟨7, r, by decide, by decide, ?_⟩
    have hd : r.divisors.card =
        (9 : ℕ).divisors.card * (2 * (2 * (2 * (2 * (2 * (2 * 2)))))) := by
      dsimp only [r]
      rw [Nat.Coprime.card_divisors_mul (by norm_num),
          Nat.Coprime.card_divisors_mul (by norm_num),
          Nat.Coprime.card_divisors_mul (by norm_num),
          Nat.Coprime.card_divisors_mul (by norm_num),
          Nat.Coprime.card_divisors_mul (by norm_num),
          Nat.Coprime.card_divisors_mul (by norm_num),
          Nat.Coprime.card_divisors_mul (by norm_num),
          card_divisors_prime (p := 7) (by norm_num),
          card_divisors_prime (p := 23) (by norm_num),
          card_divisors_prime (p := 47) (by norm_num),
          card_divisors_prime (p := 1103) (by norm_num),
          card_divisors_prime (p := 769) (by norm_num),
          card_divisors_prime (p := 2207) (by norm_num),
          card_divisors_prime (p := 3167) (by norm_num)]
    rw [hd]
    exact ⟨(9 : ℕ).divisors.card * 2, by ring⟩
  | succ a ha ih =>
    obtain ⟨e, r, hfr, hrodd, h2r⟩ := ih
    have h2 : Nat.fib (2 ^ (a + 1) * 3) = Nat.fib (2 ^ a * 3) * lucas (2 ^ a * 3) := by
      rw [pow_succ', mul_assoc, fib_two_mul_eq]
    have h6 : 6 ∣ 2 ^ a * 3 := by
      exact ⟨2 ^ (a - 1), by
        have : 2 * 2 ^ (a - 1) = 2 ^ a := by rw [← pow_succ']; congr 1; omega
        linarith⟩
    have hl4 := (lucas_mod_four_eq_two_iff (2 ^ a * 3)).mpr h6
    let l := lucas (2 ^ a * 3) / 2
    have hlEq : lucas (2 ^ a * 3) = 2 ^ 1 * l := by omega
    have hlodd : Odd l := by rw [Nat.odd_iff]; omega
    have hl0 : l ≠ 0 := by rcases hlodd with ⟨k, hk⟩; omega
    have hgt6 : 2 ^ a * 3 ≠ 6 := by
      have hp : 32 ≤ 2 ^ a := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      omega
    have hnsq : ¬ IsSquare l := by
      rintro ⟨x, hx⟩
      refine lucas_ne_two_mul_sq (by positivity)
        (Even.mul_right (even_two_pow' (by omega)) 3) hgt6 ⟨x, ?_⟩
      rw [hlEq, pow_one, hx, pow_two]
    have hcop := coprime_odd_parts_of_fib_lucas hfr hlEq hrodd
    refine ⟨e + 1, r * l, ?_, hrodd.mul hlodd, ?_⟩
    · rw [h2, hfr, hlEq, pow_add]; ring
    · rw [hcop.card_divisors_mul, pow_succ]
      exact mul_dvd_mul h2r (even_card_divisors_of_not_isSquare hl0 hnsq)

lemma not_dvd_of_two_pow_succ_dvd_odd_mul {a m d : ℕ} (hodd : Odd m)
    (h1 : 2 ^ (a + 1) ∣ d) (h2 : d ∣ 2 ^ a * m) : False := by
  have h3 : 2 ^ (a + 1) ∣ 2 ^ a * m := dvd_trans h1 h2
  rw [pow_succ] at h3
  have h4 : 2 ∣ m := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ a)).mp h3
  rcases hodd with ⟨k, rfl⟩
  omega

lemma small_three_mul_two_pow_false (a : ℕ) (ha : a ≤ 4) :
    ¬ ((Nat.fib (2 ^ a * 3)).divisors.card ∣ 2 ^ a * 3) := by
  interval_cases a
  · decide
  · decide
  · decide
  · -- a = 3, n = 24
    have h24 : Nat.fib (2 ^ 3 * 3) = 2 ^ 5 * (9 * (7 * 23)) := by decide
    rw [h24,
        Nat.Coprime.card_divisors_mul (by norm_num),
        Nat.Coprime.card_divisors_mul (by norm_num),
        Nat.Coprime.card_divisors_mul (by norm_num),
        card_divisors_two_pow 5,
        card_divisors_prime (p := 7) (by norm_num),
        card_divisors_prime (p := 23) (by norm_num)]
    have h9 : (9 : ℕ).divisors.card = 3 := by decide
    rw [h9]
    norm_num
  · -- a = 4, n = 48
    have h48 : Nat.fib (2 ^ 4 * 3) = 2 ^ 6 * 75117609 := by decide
    rw [h48, Nat.Coprime.card_divisors_mul (by norm_num), card_divisors_two_pow 6]
    intro hdvd
    have h7 : (6 + 1) ∣ 2 ^ 4 * 3 := dvd_trans (dvd_mul_right (6 + 1) _) hdvd
    norm_num at h7

end OeisA160686Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a160686.main := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnpos, hdvd⟩
    obtain ⟨a, m, hodd, rfl⟩ := OeisA160686Proof.exists_two_pow_mul_odd n hnpos.ne'
    by_cases hm1 : m = 1
    · subst hm1
      rw [mul_one] at hdvd ⊢
      by_cases ha7 : 7 ≤ a
      · exfalso
        have h2a := OeisA160686Proof.case_power_of_two ha7
        exact OeisA160686Proof.not_dvd_of_two_pow_succ_dvd_odd_mul odd_one h2a (by simpa using hdvd)
      · have ha6 : a ≤ 6 := by omega
        interval_cases a <;> norm_num
    · by_cases h3 : 3 ∣ m
      · by_cases hm3 : m = 3
        · subst hm3
          exfalso
          by_cases ha5 : 5 ≤ a
          · obtain ⟨e, r, hfr, hrodd, h2r⟩ := OeisA160686Proof.case_three_mul_two_pow ha5
            have hcop : Nat.Coprime (2 ^ e) r :=
              Nat.Coprime.pow_left e (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
                (by rcases hrodd with ⟨k, rfl⟩; omega))
            rw [hfr, hcop.card_divisors_mul] at hdvd
            exact OeisA160686Proof.not_dvd_of_two_pow_succ_dvd_odd_mul hodd
              (dvd_mul_of_dvd_right h2r _) hdvd
          · exact OeisA160686Proof.small_three_mul_two_pow_false a (by omega) hdvd
        · exfalso
          obtain ⟨e, r, hfr, hrodd, h2r⟩ :=
            OeisA160686Proof.case_dvd_three_gt_three hodd h3 hm3 a
          have hcop : Nat.Coprime (2 ^ e) r :=
            Nat.Coprime.pow_left e (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
              (by rcases hrodd with ⟨k, rfl⟩; omega))
          rw [hfr, hcop.card_divisors_mul] at hdvd
          exact OeisA160686Proof.not_dvd_of_two_pow_succ_dvd_odd_mul hodd
            (dvd_mul_of_dvd_right h2r _) hdvd
      · exfalso
        have h2a := OeisA160686Proof.case_not_dvd_three hodd hm1 h3 a
        exact OeisA160686Proof.not_dvd_of_two_pow_succ_dvd_odd_mul hodd h2a hdvd
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by rw [OeisA160686Proof.card_divisors_fib_16]; norm_num⟩
    · exact ⟨by norm_num, by rw [OeisA160686Proof.card_divisors_fib_32]; norm_num⟩
    · exact ⟨by norm_num, by rw [OeisA160686Proof.card_divisors_fib_64]⟩
