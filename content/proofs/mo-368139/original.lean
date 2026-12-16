import OMAStatements.S_mo_368139

-- Problem: On nontotient Fibonacci numbers
-- Upstream: formal-conjectures statements/mo-368139.lean:0 (declaration OMA.S_mo_368139.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace Mo368139

lemma root_power_fib {K : Type*} [Field K] (a : K) (ha : a ^ 2 = a + 1) (n : ℕ) :
    a ^ (n + 1) = (Nat.fib (n + 1) : K) * a + Nat.fib n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, show n.succ + 1 = n + 2 by omega, Nat.fib_add_two]
    push_cast
    linear_combination (Nat.fib (n + 1) : K) * ha

lemma fib_eq_zero_of_powers {K : Type*} [Field K] {a b : K} (ha : a ^ 2 = a + 1)
    (hb : b ^ 2 = b + 1) (hne : a ≠ b) {n : ℕ} (heq : a ^ n = b ^ n) :
    (Nat.fib n : K) = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [root_power_fib a ha, root_power_fib b hb] at heq
    exact (mul_eq_zero.mp (show (Nat.fib (n + 1) : K) * (a - b) = 0 by
      linear_combination heq)).resolve_right (sub_ne_zero.mpr hne)

lemma fib_prime_from_sqrt {K : Type*} [Field K] {q : ℕ} [Fact q.Prime] [CharP K q]
    (h2 : (2 : K) ≠ 0) (h5 : (5 : K) ≠ 0) {z : K} (hz : z ^ 2 = 5) :
    ((frobenius K q) z = z → q ∣ Nat.fib (q - 1)) ∧
    ((frobenius K q) z = -z → q ∣ Nat.fib (q + 1)) := by
  let a := (1 + z) / 2
  let b := (1 - z) / 2
  have ha : a ^ 2 = a + 1 := by dsimp [a]; field_simp; linear_combination hz
  have hb : b ^ 2 = b + 1 := by dsimp [b]; field_simp; linear_combination hz
  have hn : a ≠ b := by
    intro h
    have hz0 : z = 0 := by
      have hh := (div_left_inj' h2).mp h
      exact (mul_eq_zero.mp (show (2 : K) * z = 0 by linear_combination hh)).resolve_left h2
    simp [hz0, h5.symm] at hz
  have htwo : frobenius K q 2 = 2 := map_natCast (frobenius K q) 2
  have hq := (Fact.out : q.Prime).two_le
  constructor
  · intro h
    have he (x : K) (hfixed : (frobenius K q) x = x) (hquad : x ^ 2 = x + 1) :
        x ^ (q - 1) = 1 := by
      have hx : x ≠ 0 := by rintro rfl; simp at hquad
      apply mul_right_cancel₀ hx
      rw [← pow_succ, show q - 1 + 1 = q by omega, one_mul]
      exact hfixed
    have haf : (frobenius K q) a = a := by simp [a, h, htwo]
    have hbf : (frobenius K q) b = b := by simp [b, h, htwo]
    exact (CharP.cast_eq_zero_iff K q _).mp
      (fib_eq_zero_of_powers ha hb hn ((he a haf ha).trans (he b hbf hb).symm))
  · intro h
    have haf : a ^ q = b := by
      change frobenius K q a = b
      simp [a, b, h, htwo, sub_eq_add_neg]
    have hbf : b ^ q = a := by
      change frobenius K q b = a
      simp [a, b, h, htwo]
    exact (CharP.cast_eq_zero_iff K q _).mp
      (fib_eq_zero_of_powers ha hb hn (show a ^ (q + 1) = b ^ (q + 1) by
        simp only [pow_succ, haf, hbf, mul_comm]))

lemma cassini_cast (q n : ℕ) :
    (Nat.fib (n + 1) : ZMod q) ^ 2 - Nat.fib n * (Nat.fib (n + 1) : ZMod q) -
      (Nat.fib n : ZMod q) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ + 1 = n + 2 by omega, Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

/-- For an index twice an odd number, a prime divisor congruent to three modulo four
must see 5 as a square. -/
lemma five_square_of_three_mod_four {q k : ℕ} (hq : q.Prime) (hfour : q % 4 = 3)
    (hk : Odd k) (hf : q ∣ Nat.fib (2 * k)) : IsSquare (5 : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  have he := (ZMod.natCast_eq_zero_iff _ _).2 hf
  rw [Nat.fib_two_mul, Nat.cast_mul, Nat.cast_sub (by have := @Nat.fib_le_fib_succ k; omega)] at he
  push_cast at he
  have hc := cassini_cast q k
  rw [hk.neg_one_pow] at hc
  rcases mul_eq_zero.mp he with hx | hl
  · rw [hx] at hc
    have hs : (Nat.fib (k + 1) : ZMod q) ^ 2 = -1 := by linear_combination hc
    exact False.elim (ZMod.mod_four_ne_three_of_sq_eq_neg_one hs hfour)
  · refine ⟨5 * (Nat.fib (k + 1) : ZMod q), ?_⟩
    have hx : (Nat.fib k : ZMod q) = 2 * Nat.fib (k + 1) := by linear_combination -hl
    rw [hx] at hc
    linear_combination 5 * hc

/-- The sign in the Fibonacci divisibility law is determined by whether 5 is a square. -/
lemma apparition (q : ℕ) (hq : q.Prime) (hn2 : q ≠ 2) (hn5 : q ≠ 5) :
    (IsSquare (5 : ZMod q) → q ∣ Nat.fib (q - 1)) ∧
      (¬ IsSquare (5 : ZMod q) → q ∣ Nat.fib (q + 1)) := by
  let : Fact q.Prime := ⟨hq⟩
  have h2 (K : Type) [Field K] [CharP K q] : (2 : K) ≠ 0 :=
    (CharP.cast_eq_zero_iff K q 2).not.mpr
      ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).not.mpr hn2)
  have h5 (K : Type) [Field K] [CharP K q] : (5 : K) ≠ 0 :=
    (CharP.cast_eq_zero_iff K q 5).not.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide)).not.mpr hn5)
  constructor
  · rintro ⟨z, hz⟩
    have hr : z ^ 2 = 5 := by simpa [sq] using hz.symm
    exact ((fib_prime_from_sqrt (q := q) (h2 _) (h5 _) hr).1 (ZMod.pow_card z))
  · intro hs
    let K := AlgebraicClosure (ZMod q)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (by decide : 0 < 2)
    have hpow : (5 : ZMod q) ^ (q / 2) = -1 :=
      (ZMod.pow_div_two_eq_neg_one_or_one q (h5 (ZMod q))).resolve_left
        (fun h => hs ((ZMod.euler_criterion q (h5 (ZMod q))).mpr h))
    have hpowK : (5 : K) ^ (q / 2) = -1 := by
      change ((5 : ℕ) : ZMod q) ^ (q / 2) = -1 at hpow
      change ((5 : ℕ) : K) ^ (q / 2) = -1
      simpa only [map_pow, map_natCast, map_neg, map_one] using
        congrArg (algebraMap (ZMod q) K) hpow
    have hodd := Nat.odd_iff.mp (hq.odd_of_ne_two hn2)
    have hfr : frobenius K q z = -z := by
      change z ^ q = -z
      calc
        z ^ q = z ^ (2 * (q / 2) + 1) := congrArg (z ^ ·) (by omega)
        _ = -z := by rw [pow_succ, pow_mul, hz, hpowK, neg_one_mul]
    exact (fib_prime_from_sqrt (q := q) (h2 _) (h5 _) hz).2 hfr

/-- An odd prime dividing both Fibonacci values forces at least two factors of 3 in the
common index. A common index dividing 6 would give an odd prime divisor of 8. -/
lemma nine_dvd_index {k q j : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hf : q ∣ Nat.fib (6 * 3 ^ k)) (hj : q ∣ Nat.fib j) : 9 ∣ j := by
  have hg : q ∣ Nat.fib (Nat.gcd (6 * 3 ^ k) j) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd hf hj
  have hfact : Nat.gcd (6 * 3 ^ k) j ∣ 2 * 3 ^ (k + 1) := by
    rw [pow_succ, show 2 * (3 ^ k * 3) = 6 * 3 ^ k by ring]
    exact Nat.gcd_dvd_left _ _
  obtain ⟨d, e, hd, he, hde⟩ := exists_dvd_and_dvd_of_dvd_mul hfact
  obtain ⟨r, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp he
  by_cases hr : 2 ≤ r
  · refine dvd_trans ?_ (Nat.gcd_dvd_right (6 * 3 ^ k) j)
    rw [hde]
    exact (pow_dvd_pow 3 hr : 3 ^ 2 ∣ 3 ^ r).trans (dvd_mul_left _ _)
  · have he : 3 ^ r ∣ 3 := by
      interval_cases r <;> norm_num
    have hg6 : Nat.gcd (6 * 3 ^ k) j ∣ 6 := by
      rw [hde]
      exact Nat.mul_dvd_mul hd he
    have h8 := hg.trans (Nat.fib_dvd _ _ hg6)
    have hpow : q ∣ 2 ^ 3 := h8
    exact (h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow hpow))).elim

lemma square_five_iff {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) :
    IsSquare (5 : ZMod q) ↔ q % 5 = 1 ∨ q % 5 = 4 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hqr := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (p := 5) (q := q) (by decide) h2).symm
  have h0 : q % 5 ≠ 0 := fun h =>
    h5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp (by omega)).symm
  have htable : ∀ x : ZMod 5, (∃ y : ZMod 5, x = y * y) ↔
      x.val = 0 ∨ x.val = 1 ∨ x.val = 4 := by decide
  change IsSquare ((5 : ℕ) : ZMod q) ↔ _
  rw [hqr, show IsSquare (q : ZMod 5) ↔
      ∃ y : ZMod 5, (q : ZMod 5) = y * y by rfl, htable, ZMod.val_natCast]
  simp [h0]

lemma fibonacci_prime_residues {k q : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (h5 : q ≠ 5) (hdiv : q ∣ Nat.fib (6 * 3 ^ k)) :
    (q % 9 = 1 ∧ (q % 15 = 1 ∨ q % 15 = 4)) ∨
      (q % 9 = 8 ∧ (q % 15 = 2 ∨ q % 15 = 8) ∧ ¬ IsSquare (5 : ZMod q)) := by
  have hqpos := hq.two_le
  have hqr := square_five_iff hq h2 h5
  have happ := apparition q hq h2 h5
  by_cases hs : IsSquare (5 : ZMod q)
  · have h9 := nine_dvd_index hq h2 hdiv (happ.1 hs)
    have h5 := hqr.mp hs
    exact Or.inl ⟨by omega, by omega⟩
  · have h9 := nine_dvd_index hq h2 hdiv (happ.2 hs)
    have hnotSquare := hqr.not.mp hs
    have h0 : q % 5 ≠ 0 := fun h =>
      h5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp (by omega)).symm
    have hm5 : q % 5 = 2 ∨ q % 5 = 3 := by omega
    have hm9 : q % 9 = 8 := by omega
    have h35 : (q % 15) % 3 = 2 := by omega
    have h55 : (q % 15) % 5 = q % 5 := by omega
    exact Or.inr ⟨hm9, by omega, hs⟩

lemma eight_and_not_sixteen {p : ℕ} (hp : Odd p) :
    8 ∣ Nat.fib (6 * p) ∧ ¬ 16 ∣ Nat.fib (6 * p) := by
  have hg : Nat.gcd (6 * p) 12 = 6 := by
    change Nat.gcd (6 * p) (6 * 2) = 6
    rw [Nat.gcd_mul_left, Nat.coprime_two_right.mpr hp |>.gcd_eq_one, mul_one]
  refine ⟨Nat.fib_dvd 6 (6 * p) (dvd_mul_right _ _), ?_⟩
  intro h
  have hc := Nat.dvd_gcd h (show 16 ∣ Nat.fib 12 by decide)
  rw [← Nat.fib_gcd, hg] at hc
  exact (by decide : ¬ 16 ∣ Nat.fib 6) hc

lemma preimage_product {m n : ℕ} (hm : 0 < m) (heq : m.totient = n)
    (hno : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → ¬ q - 1 ∣ n) :
    n = 2 ^ (m.factorization 2 - 1) * ∏ q ∈ m.primeFactors.erase 2, (q - 1) := by
  have hpred {q : ℕ} (hq : q.Prime) (hdiv : q ∣ m) : q - 1 ∣ n := by
    simpa [← heq, Nat.totient_prime hq] using Nat.totient_dvd_of_dvd hdiv
  have hsimp {q : ℕ} (hqmem : q ∈ m.primeFactors.erase 2) :
      q ^ (m.factorization q - 1) * (q - 1) = q - 1 := by
    obtain ⟨hne, hqm⟩ := Finset.mem_erase.mp hqmem
    have hq := Nat.prime_of_mem_primeFactors hqm
    have hdiv := Nat.dvd_of_mem_primeFactors hqm
    have hlow : m.factorization q ≤ 1 := by
      by_contra! hhigh
      have hsquare := (hq.pow_dvd_iff_le_factorization hm.ne').mpr (show 2 ≤ _ from hhigh)
      have htot := Nat.totient_dvd_of_dvd hsquare
      rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.totient_prime_pow_succ hq, pow_one, heq] at htot
      exact hno q hq hne ((dvd_mul_right q (q - 1)).trans htot) (hpred hq hdiv)
    simp [Nat.sub_eq_zero_of_le hlow]
  have htot := Nat.totient_eq_prod_factorization hm.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at htot
  rw [← heq, htot]
  by_cases htwo : 2 ∈ m.primeFactors
  · rw [← Finset.mul_prod_erase _ _ htwo]
    simpa using (Finset.prod_congr rfl fun q hq => hsimp hq)
  · have hf : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (fun hd =>
        htwo (Nat.prime_two.mem_primeFactors hd hm.ne'))
    rw [hf, Nat.zero_sub, pow_zero, one_mul]
    have hsame := Finset.erase_eq_of_notMem htwo
    rw [hsame]
    exact Finset.prod_congr rfl fun q hq => hsimp (hsame.symm ▸ hq)

/-- Each odd prime predecessor is even. The power of 2 outside their product and the
number of distinct predecessors together cannot exceed three. -/
lemma product_budget {s : Finset ℕ} {b n : ℕ} (hval : ¬ 16 ∣ n)
    (heq : n = 2 ^ b * ∏ q ∈ s, (q - 1))
    (hodd : ∀ q ∈ s, Odd q) : b + s.card ≤ 3 := by
  have hdiv : 2 ^ s.card ∣ ∏ q ∈ s, (q - 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => by
      obtain ⟨k, hk⟩ := hodd q hq
      exact ⟨k, by omega⟩
  by_contra! hlt
  apply hval
  calc
    16 = 2 ^ 4 := rfl
    _ ∣ 2 ^ (b + s.card) := pow_dvd_pow 2 hlt
    _ ∣ n := by rw [heq, pow_add]; exact Nat.mul_dvd_mul_left _ hdiv

lemma fib_six_residue {p : ℕ} (hp : p % 20 = 1) : Nat.fib (6 * p) % 15 = 8 := by
  have h0 : (Nat.fib 120 : ZMod 15) = 0 := by rw [← Nat.fastFib_eq]; decide
  have h1 : (Nat.fib 121 : ZMod 15) = 1 := by rw [← Nat.fastFib_eq]; decide
  have shift (n : ℕ) : (Nat.fib (n + 120) : ZMod 15) = Nat.fib n := by
    cases n with
    | zero => exact h0
    | succ n =>
      rw [show n.succ + 120 = n + 120 + 1 by omega, Nat.fib_add]
      push_cast
      rw [h0, h1]
      ring
  have h (k : ℕ) : (Nat.fib (6 * (20 * k + 1)) : ZMod 15) = 8 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 6 * (20 * (k + 1) + 1) = 6 * (20 * k + 1) + 120 by omega, shift, ih]
  have heq := h (p / 20)
  rw [show 20 * (p / 20) + 1 = p by omega] at heq
  exact (ZMod.natCast_eq_natCast_iff' _ 8 15).mp heq

lemma divisor_residue {n d : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n →
      p % 15 = 1 ∨ p % 15 = 2 ∨ p % 15 = 4 ∨ p % 15 = 8)
    (hn : n ≠ 0) (hd : d ∣ n) : d % 15 = 1 ∨ d % 15 = 2 ∨ d % 15 = 4 ∨ d % 15 = 8 := by
  induction d using induction_on_primes with
  | zero => exact (hn (zero_dvd_iff.mp hd)).elim
  | one => decide
  | prime_mul a b ha hb =>
    have hra := hprime a ha ((dvd_mul_right a b).trans hd)
    have hrb := hb ((dvd_mul_left b a).trans hd)
    rw [Nat.mul_mod]
    rcases hra with h | h | h | h <;> rcases hrb with j | j | j | j <;> rw [h, j] <;> decide

lemma odd_divisor_residue {n d : ℕ}
    (hprime : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → p % 9 = 1 ∨ p % 9 = 8)
    (hd : d ∣ n) (ho : Odd d) : d % 9 = 1 ∨ d % 9 = 8 := by
  induction d using induction_on_primes with
  | zero => simp at ho
  | one => decide
  | prime_mul q d hq ih =>
    obtain ⟨hoq, hod⟩ := Nat.odd_mul.mp ho
    have hn2 : q ≠ 2 := by rintro rfl; exact (by decide : ¬ Odd 2) hoq
    have hq' := hprime q hq hn2 ((dvd_mul_right q d).trans hd)
    have hd' := ih ((dvd_mul_left d q).trans hd) hod
    rw [Nat.mul_mod]
    rcases hq' with h | h <;> rcases hd' with j | j <;> rw [h, j] <;> decide

lemma remove_prime_factor {s : Finset ℕ} {n b a q : ℕ} (hq : q - 1 = 2 ^ a)
    (heq : n = 2 ^ b * ∏ p ∈ s, (p - 1)) :
    ∃ c : ℕ, n = 2 ^ c * ∏ p ∈ s.erase q, (p - 1) := by
  by_cases hmem : q ∈ s
  · refine ⟨b + a, ?_⟩
    rw [heq, ← Finset.mul_prod_erase s (fun p : ℕ => p - 1) hmem, hq, pow_add, mul_assoc]
  · exact ⟨b, by rwa [Finset.erase_eq_of_notMem hmem]⟩

/-- Every odd prime besides 3 and 5 contributes 1 modulo 15 to the totient.
The residue 8 uses all three factors of 2 on the other prime-power factors. -/
lemma no_totient_of_residues {m n : ℕ} (hm : 0 < m)
    (heq : m.totient = n) (hbig : 8 < n) (hval : ¬ 16 ∣ n) (hres : n % 15 = 8)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n →
      p % 15 = 1 ∨ p % 15 = 2 ∨ p % 15 = 4 ∨ p % 15 = 8)
    (hno : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → ¬ q - 1 ∣ n) : False := by
  classical
  let s := m.primeFactors.erase 2
  obtain ⟨b, hb⟩ := remove_prime_factor (s := s) (q := 3) (a := 1) (by decide)
    (preimage_product hm heq hno)
  obtain ⟨c, hc⟩ := remove_prime_factor (q := 5) (a := 2) (by decide) hb
  let t := (s.erase 3).erase 5
  change n = 2 ^ c * ∏ q ∈ t, (q - 1) at hc
  have hdata (q : ℕ) (hq : q ∈ t) : q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ∣ m := by
    obtain ⟨hq5, hq'⟩ := Finset.mem_erase.mp hq
    obtain ⟨hq3, hq'⟩ := Finset.mem_erase.mp hq'
    obtain ⟨hq2, hq'⟩ := Finset.mem_erase.mp hq'
    exact ⟨Nat.prime_of_mem_primeFactors hq', hq2, hq3, hq5, Nat.dvd_of_mem_primeFactors hq'⟩
  have hunit (q : ℕ) (hq : q ∈ t) : (q - 1) % 15 = 1 := by
    obtain ⟨hp, _, h3, h5, hdiv⟩ := hdata q hq
    have hp2 := hp.two_le
    have hdivpred : q - 1 ∣ n := by
      simpa [heq, Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hdiv
    have hres' := divisor_residue hprime (by omega) hdivpred
    have hn3 : ¬ 3 ∣ q :=
      (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).not.mpr h3.symm
    have hn5 : ¬ 5 ∣ q :=
      (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).not.mpr h5.symm
    omega
  have hprod : (∏ q ∈ t, (q - 1)) % 15 = 1 := by
    rw [Finset.prod_nat_mod]
    rw [Finset.prod_eq_one (fun q hq => hunit q hq)]
    decide
  have hbudget := product_budget hval hc (fun q hq => (hdata q hq).1.odd_of_ne_two (hdata q hq).2.1)
  rw [hc, Nat.mul_mod, hprod, mul_one, Nat.mod_mod] at hres
  have hc3 : c = 3 := by
    have hcle : c ≤ 3 := by omega
    interval_cases c <;> first | rfl | contradiction
  subst c
  have ht : t = ∅ := Finset.card_eq_zero.mp (by omega)
  simp [ht] at hc
  omega

/-- An odd prime in the Fibonacci value cannot also contribute its predecessor
as a divisor of that value. This excludes repeated odd primes in a preimage. -/
lemma no_consecutive_divisors {k q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5)
    (hf : q ∣ Nat.fib (6 * 3 ^ k)) (hres : Nat.fib (6 * 3 ^ k) % 15 = 8) :
    ¬ q - 1 ∣ Nat.fib (6 * 3 ^ k) := by
  intro hd
  have hqpos := hq.two_le
  have hodd : Odd (3 ^ k : ℕ) := (by decide : Odd (3 : ℕ)).pow
  have h16 := (eight_and_not_sixteen hodd).2
  rcases fibonacci_prime_residues hq h2 h5 hf with ⟨hq9, _⟩ | ⟨hq9, _, hn⟩
  · have h3 := (show 3 ∣ q - 1 by omega).trans hd
    omega
  · have h4 : q % 4 ≠ 3 := by
      intro h
      apply hn
      apply five_square_of_three_mod_four hq h ((by decide : Odd (3 : ℕ)).mul hodd)
      rwa [show 2 * (3 * 3 ^ k) = 6 * 3 ^ k by ring]
    have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
    obtain ⟨u, hu⟩ : 4 ∣ q - 1 := by omega
    have hoddRes (d : ℕ) (hdiv : d ∣ Nat.fib (6 * 3 ^ k)) (ho : Odd d) :
        d % 9 = 1 ∨ d % 9 = 8 := by
      apply odd_divisor_residue _ hdiv ho
      intro p hp hp2 hpd
      have hp5 : p ≠ 5 := by rintro rfl; omega
      rcases fibonacci_prime_residues hp hp2 hp5 hpd with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    have hq9' : (q - 1) % 9 = 7 := by omega
    by_cases hou : Odd u
    · have hud := (show u ∣ q - 1 by rw [hu]; exact dvd_mul_left _ _).trans hd
      have h := hoddRes u hud hou
      rw [hu, Nat.mul_mod] at hq9'
      rcases h with h | h <;> rw [h] at hq9' <;> norm_num at hq9'
    · obtain ⟨v, hv⟩ := Nat.not_odd_iff_even.mp hou
      have hqv : q - 1 = 8 * v := by omega
      have hov : Odd v := by
        by_contra h
        obtain ⟨w, hw⟩ := Nat.not_odd_iff_even.mp h
        exact h16 ((show 16 ∣ q - 1 from ⟨w, by omega⟩).trans hd)
      have hvd := (show v ∣ q - 1 by rw [hqv]; exact dvd_mul_left _ _).trans hd
      have h := hoddRes v hvd hov
      rw [hqv, Nat.mul_mod] at hq9'
      rcases h with h | h <;> rw [h] at hq9' <;> norm_num at hq9'

lemma powers_of_eighty_one_are_nontotients (k : ℕ) (hk : 0 < k) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.totient m = Nat.fib (6 * 3 ^ (4 * k)) := by
  rintro ⟨m, hm, heq⟩
  have hmod : 3 ^ (4 * k) % 20 = 1 := by
    rw [pow_mul, Nat.pow_mod (3 ^ 4) k 20]
    norm_num
  have hres := fib_six_residue hmod
  have hpow : 4 * k < (3 : ℕ) ^ (4 * k) := Nat.lt_pow_self (by decide)
  have hbig : 8 < Nat.fib (6 * 3 ^ (4 * k)) := by
    have h := Nat.le_fib_self (n := 6 * 3 ^ (4 * k)) (by omega)
    omega
  apply no_totient_of_residues hm heq hbig
    (eight_and_not_sixteen ((by decide : Odd (3 : ℕ)).pow)).2 hres
  · intro p hp hd
    by_cases h2 : p = 2
    · subst p
      decide
    have h5 : p ≠ 5 := by rintro rfl; omega
    rcases fibonacci_prime_residues hp h2 h5 hd with ⟨_, h | h⟩ | ⟨_, h | h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · intro p hp h2 hd
    have h5 : p ≠ 5 := by rintro rfl; omega
    exact no_consecutive_divisors hp h2 h5 hd hres

end Mo368139

theorem OMA.solution : type_of% @OMA.S_mo_368139.main := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  refine ⟨3 ^ (4 * (B + 1)), Mo368139.powers_of_eighty_one_are_nontotients _ (by omega), ?_⟩
  have h : 4 * (B + 1) < (3 : ℕ) ^ (4 * (B + 1)) := Nat.lt_pow_self (by decide)
  omega
