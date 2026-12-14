import OMAStatements.S_arxiv_2506_01870

namespace Arxiv2506_01870

noncomputable section
open scoped BigOperators
open OMA.S_arxiv_2506_01870

/-! ## Section 1: Character properties for `chiNeg3`, `chiNeg11`, and `chi33` -/

def chi33 (k : ℕ) : ℤ := chiNeg3 k * chiNeg11 k

lemma chiNeg3_mod (k : ℕ) : chiNeg3 (k % 3) = chiNeg3 k := by
  simp [chiNeg3]

lemma chiNeg11_mod (k : ℕ) : chiNeg11 (k % 11) = chiNeg11 k := by
  simp [chiNeg11]

lemma chi33_mod (k : ℕ) : chi33 (k % 33) = chi33 k := by
  unfold chi33
  have h3 : (k % 33) % 3 = k % 3 := Nat.mod_mod_of_dvd k (by norm_num)
  have h11 : (k % 33) % 11 = k % 11 := Nat.mod_mod_of_dvd k (by norm_num)
  simp [chiNeg3, chiNeg11, h3, h11]

lemma chiNeg3_mul (a b : ℕ) : chiNeg3 (a * b) = chiNeg3 a * chiNeg3 b := by
  have ha := Nat.mod_lt a (by norm_num : 0 < 3)
  have hb := Nat.mod_lt b (by norm_num : 0 < 3)
  rw [← chiNeg3_mod (a * b), Nat.mul_mod, ← chiNeg3_mod a, ← chiNeg3_mod b]
  generalize a % 3 = ra at ha ⊢
  generalize b % 3 = rb at hb ⊢
  interval_cases ra <;> interval_cases rb <;> decide

lemma chiNeg11_mul (a b : ℕ) : chiNeg11 (a * b) = chiNeg11 a * chiNeg11 b := by
  have ha := Nat.mod_lt a (by norm_num : 0 < 11)
  have hb := Nat.mod_lt b (by norm_num : 0 < 11)
  rw [← chiNeg11_mod (a * b), Nat.mul_mod, ← chiNeg11_mod a, ← chiNeg11_mod b]
  generalize a % 11 = ra at ha ⊢
  generalize b % 11 = rb at hb ⊢
  interval_cases ra <;> interval_cases rb <;> decide

lemma chi33_mul (a b : ℕ) : chi33 (a * b) = chi33 a * chi33 b := by
  simp only [chi33, chiNeg3_mul, chiNeg11_mul]
  ring

lemma chiNeg3_abs_le_one (k : ℕ) : |(chiNeg3 k : ℝ)| ≤ 1 := by
  unfold chiNeg3
  split_ifs <;> norm_num

lemma chiNeg11_abs_le_one (k : ℕ) : |(chiNeg11 k : ℝ)| ≤ 1 := by
  unfold chiNeg11
  split_ifs <;> norm_num

lemma chi33_abs_le_one (k : ℕ) : |(chi33 k : ℝ)| ≤ 1 := by
  simp only [chi33, Int.cast_mul, abs_mul]
  nlinarith [chiNeg3_abs_le_one k, chiNeg11_abs_le_one k, abs_nonneg (chiNeg3 k : ℝ),
    abs_nonneg (chiNeg11 k : ℝ)]

private lemma zmod11_ne_zero (r : ℕ) (h1 : 1 ≤ r) (h2 : r < 11) : ((r : ℤ) : ZMod 11) ≠ 0 := by
  interval_cases r <;> decide

private lemma zmod11_isSquare_iff (r : ℕ) (h1 : 1 ≤ r) (h2 : r < 11) :
    IsSquare ((r : ℤ) : ZMod 11) ↔ (r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9) := by
  interval_cases r <;> decide

private lemma chiNeg11_eq_legendre11_of_lt [Fact (Nat.Prime 11)] (r : ℕ) (hr : r < 11) :
    chiNeg11 r = legendreSym 11 (r : ℤ) := by
  by_cases hr0 : r = 0
  · subst hr0; simp [chiNeg11]
  · have hpos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hne : ((r : ℤ) : ZMod 11) ≠ 0 := zmod11_ne_zero r hpos hr
    have hsq := zmod11_isSquare_iff r hpos hr
    by_cases h : r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 9
    · have hL : legendreSym 11 (r : ℤ) = 1 := (legendreSym.eq_one_iff 11 hne).mpr (hsq.mpr h)
      rw [hL]; unfold chiNeg11
      have hmod : r % 11 = r := Nat.mod_eq_of_lt hr
      rw [hmod, if_neg hr0, if_pos h]
    · have hL : legendreSym 11 (r : ℤ) = -1 := (legendreSym.eq_neg_one_iff 11).mpr (mt hsq.mp h)
      rw [hL]; unfold chiNeg11
      have hmod : r % 11 = r := Nat.mod_eq_of_lt hr
      rw [hmod, if_neg hr0, if_neg h]

lemma chiNeg11_prime_eq_legendre {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hp11 : p ≠ 11) :
    chiNeg11 p = legendreSym p (-11) := by
  have h11p : Nat.Prime 11 := by norm_num
  have : Fact (Nat.Prime 11) := ⟨h11p⟩
  have hrec := legendreSym.quadratic_reciprocity hp2 (by norm_num : (11 : ℕ) ≠ 2) hp11
  have hneg1 := legendreSym.at_neg_one (p := p) hp2
  have hmul : legendreSym p (-11 : ℤ) = legendreSym p (-1) * legendreSym p 11 := by
    rw [show (-11 : ℤ) = (-1) * 11 by norm_num, legendreSym.mul]
  have h11div2 : (11 : ℕ) / 2 = 5 := by norm_num
  rw [h11div2] at hrec
  push_cast at hrec
  have h4z : (4 : ZMod 4) = 0 := by decide
  have hχ4 : ZMod.χ₄ (p : ZMod 4) = (-1 : ℤ) ^ (p / 2) := by
    have hpodd : p % 2 = 1 := by
      rcases Nat.Prime.odd_of_ne_two (Fact.out) hp2 with ⟨k, hk⟩; omega
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h1 | h3
    · have hdiv : p / 2 % 2 = 0 := by omega
      have hpow : (-1 : ℤ) ^ (p / 2) = 1 := by
        rw [← Nat.div_add_mod (p / 2) 2, hdiv, add_zero, pow_mul]; norm_num
      rw [hpow]
      have hz : (p : ZMod 4) = (1 : ZMod 4) := by
        rw [← Nat.mod_add_div p 4, h1]; push_cast; rw [h4z]; simp
      rw [hz]; decide
    · have hdiv : p / 2 % 2 = 1 := by omega
      have hpow : (-1 : ℤ) ^ (p / 2) = -1 := by
        rw [← Nat.div_add_mod (p / 2) 2, hdiv, pow_add, pow_mul]; norm_num
      rw [hpow]
      have hz : (p : ZMod 4) = (3 : ZMod 4) := by
        rw [← Nat.mod_add_div p 4, h3]; push_cast; rw [h4z]; simp
      rw [hz]; decide
  have hpow5 : ((-1 : ℤ) ^ (p / 2 * 5)) = (-1 : ℤ) ^ (p / 2) := by
    rw [mul_comm, pow_mul]; norm_num
  have hleg_eq : legendreSym p (-11 : ℤ) = legendreSym 11 p := by
    rw [hmul, hneg1, hχ4]
    have h11_sq : legendreSym 11 p * legendreSym 11 p = 1 := by
      have hp11_ndvd : ¬ (11 : ℕ) ∣ p := by
        intro hd
        rcases (Nat.Prime.dvd_iff_eq (Fact.out) (by norm_num : (11 : ℕ) ≠ 1)).mp hd with rfl
        exact hp11 rfl
      have hz0 : ((p : ℤ) : ZMod 11) ≠ 0 := by
        intro hz
        apply hp11_ndvd
        exact (ZMod.natCast_eq_zero_iff p 11).mp (by simpa using hz)
      have hval := legendreSym.eq_one_or_neg_one 11 hz0
      rcases hval with h | h <;> simp [h]
    have hpow_sq : ((-1 : ℤ) ^ (p / 2)) * ((-1 : ℤ) ^ (p / 2)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hpow5] at hrec
    calc ((-1 : ℤ) ^ (p / 2)) * legendreSym p 11
        = ((-1 : ℤ) ^ (p / 2)) * ((legendreSym 11 p * legendreSym 11 p) * legendreSym p 11) := by
          rw [h11_sq, one_mul]
      _ = legendreSym 11 p * (((-1 : ℤ) ^ (p / 2)) * (legendreSym 11 p * legendreSym p 11)) := by ring
      _ = legendreSym 11 p * (((-1 : ℤ) ^ (p / 2)) * ((-1 : ℤ) ^ (p / 2))) := by rw [hrec]
      _ = legendreSym 11 p := by rw [hpow_sq, mul_one]
  rw [hleg_eq]
  have hleg_mod : legendreSym 11 (p : ℤ) = legendreSym 11 ((p % 11 : ℕ) : ℤ) := by
    rw [legendreSym.mod 11 (p : ℤ), Int.natCast_mod]
  rw [← chiNeg11_mod p, hleg_mod]
  exact chiNeg11_eq_legendre11_of_lt (p % 11) (Nat.mod_lt p (by norm_num))

/-! ## Section 2: The Euclidean ring `O11 = ℤ[(1 + √(-11))/2]` and divisor-sum count -/

/-- The ring of integers `ℤ[ω]` of `ℚ(√(-11))`, where `ω² - ω + 3 = 0`. -/
structure O11 where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace O11

lemma ext {x y : O11} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; congr

def conj (x : O11) : O11 := ⟨x.a + x.b, -x.b⟩

def normZ (x : O11) : ℤ := x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2

def norm (x : O11) : ℕ := (normZ x).toNat

instance : Zero O11 := ⟨⟨0, 0⟩⟩
instance : One O11 := ⟨⟨1, 0⟩⟩
instance : Add O11 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg O11 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub O11 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul O11 := ⟨fun x y => ⟨x.a * y.a - 3 * x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩

@[simp] lemma zero_a : (0 : O11).a = 0 := rfl
@[simp] lemma zero_b : (0 : O11).b = 0 := rfl
@[simp] lemma one_a : (1 : O11).a = 1 := rfl
@[simp] lemma one_b : (1 : O11).b = 0 := rfl
@[simp] lemma add_a (x y : O11) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : O11) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : O11) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : O11) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : O11) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : O11) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : O11) : (x * y).a = x.a * y.a - 3 * x.b * y.b := rfl
@[simp] lemma mul_b (x y : O11) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] lemma conj_a (x : O11) : (conj x).a = x.a + x.b := rfl
@[simp] lemma conj_b (x : O11) : (conj x).b = -x.b := rfl

instance : CommRing O11 where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  one := 1
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by apply O11.ext <;> simp <;> ring
  zero_add x := by apply O11.ext <;> simp
  add_zero x := by apply O11.ext <;> simp
  neg_add_cancel x := by apply O11.ext <;> simp
  add_comm x y := by apply O11.ext <;> simp <;> ring
  sub_eq_add_neg x y := by apply O11.ext <;> simp [sub_eq_add_neg]
  mul_assoc x y z := by apply O11.ext <;> simp <;> ring
  one_mul x := by apply O11.ext <;> simp
  mul_one x := by apply O11.ext <;> simp
  left_distrib x y z := by apply O11.ext <;> simp <;> ring
  right_distrib x y z := by apply O11.ext <;> simp <;> ring
  zero_mul x := by apply O11.ext <;> simp
  mul_zero x := by apply O11.ext <;> simp
  mul_comm x y := by apply O11.ext <;> simp <;> ring

@[simp] lemma natCast_a (n : ℕ) : (n : O11).a = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp] lemma natCast_b (n : ℕ) : (n : O11).b = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp] lemma intCast_a (n : ℤ) : (n : O11).a = n := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp; omega

@[simp] lemma intCast_b (n : ℤ) : (n : O11).b = 0 := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp

lemma normZ_nonneg (x : O11) : 0 ≤ normZ x := by
  unfold normZ
  nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]

lemma coe_norm (x : O11) : (norm x : ℤ) = normZ x :=
  Int.toNat_of_nonneg (normZ_nonneg x)

lemma normZ_mul (x y : O11) : normZ (x * y) = normZ x * normZ y := by
  unfold normZ; simp; ring

lemma norm_mul (x y : O11) : norm (x * y) = norm x * norm y := by
  zify; rw [coe_norm, coe_norm, coe_norm, normZ_mul]

lemma norm_pow (x : O11) (k : ℕ) : norm (x ^ k) = norm x ^ k := by
  induction k with
  | zero => simp [norm, normZ]
  | succ k ih => rw [pow_succ, pow_succ, norm_mul, ih]

lemma norm_zero : norm 0 = 0 := by simp [norm, normZ]
lemma norm_one : norm 1 = 1 := by simp [norm, normZ]
lemma norm_neg (x : O11) : norm (-x) = norm x := by
  zify; rw [coe_norm, coe_norm]; unfold normZ; simp

lemma norm_natCast (n : ℕ) : norm (n : O11) = n ^ 2 := by
  zify; rw [coe_norm]; unfold normZ; simp

lemma norm_conj (x : O11) : norm (conj x) = norm x := by
  zify; rw [coe_norm, coe_norm]; unfold normZ; simp; ring

lemma mul_conj (x : O11) : x * conj x = (norm x : O11) := by
  apply O11.ext
  · simp [coe_norm, normZ]; ring
  · simp; ring

lemma conj_conj (x : O11) : conj (conj x) = x := by apply O11.ext <;> simp

lemma conj_mul (x y : O11) : conj (x * y) = conj x * conj y := by apply O11.ext <;> simp <;> ring

lemma conj_natCast (n : ℕ) : conj (n : O11) = n := by apply O11.ext <;> simp

lemma conj_neg (x : O11) : conj (-x) = -conj x := by
  apply O11.ext
  · simp; ring
  · simp

lemma norm_eq_zero_iff (x : O11) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hZ : normZ x = 0 := by rw [← coe_norm, h]; rfl
    unfold normZ at hZ
    have h4 : (2 * x.a + x.b) ^ 2 + 11 * x.b ^ 2 = 0 := by linarith
    have hb : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]
    have ha : x.a = 0 := by nlinarith [sq_nonneg x.a]
    apply O11.ext <;> simp [ha, hb]
  · rintro rfl; exact norm_zero

instance : Nontrivial O11 := ⟨⟨1, 0, by intro h; have := congrArg O11.a h; norm_num at this⟩⟩

instance : NoZeroDivisors O11 where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have h0 : norm x * norm y = 0 := by rw [← norm_mul, hxy, norm_zero]
    rcases mul_eq_zero.mp h0 with hx | hy
    · left; exact (norm_eq_zero_iff x).mp hx
    · right; exact (norm_eq_zero_iff y).mp hy

instance : IsDomain O11 := NoZeroDivisors.to_isDomain O11

lemma norm_eq_one_iff (x : O11) : norm x = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have hZ : normZ x = 1 := by rw [← coe_norm, h]; rfl
    unfold normZ at hZ
    have h4 : (2 * x.a + x.b) ^ 2 + 11 * x.b ^ 2 = 4 := by linarith
    have hb0 : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]
    have ha2 : x.a ^ 2 = 1 := by nlinarith
    have ha : x.a = 1 ∨ x.a = -1 := sq_eq_one_iff.mp ha2
    rcases ha with ha | ha
    · left; apply O11.ext <;> simp [ha, hb0]
    · right; apply O11.ext <;> simp [ha, hb0]
  · rintro (rfl | rfl)
    · exact norm_one
    · rw [norm_neg, norm_one]

/-- Euclidean division in `O11`: remainder norm is at most `(15/16) * norm y < norm y`. -/
lemma exists_euclid_div (x y : O11) (hy : y ≠ 0) :
    ∃ q r : O11, x = q * y + r ∧ norm r < norm y := by
  have hNy : 0 < (norm y : ℤ) := by
    have : norm y ≠ 0 := mt (norm_eq_zero_iff y).mp hy
    omega
  set N : ℤ := (norm y : ℤ)
  set z : O11 := x * conj y
  set u : ℤ := z.a
  set v : ℤ := z.b
  set q2 : ℤ := (2 * v + N) / (2 * N)
  set q1 : ℤ := (2 * u + v - q2 * N + N) / (2 * N)
  set q : O11 := ⟨q1, q2⟩
  refine ⟨q, x - q * y, by ring, ?_⟩
  have h2N : 0 < 2 * N := by omega
  have hmod2 : 0 ≤ (2 * v + N) % (2 * N) ∧ (2 * v + N) % (2 * N) < 2 * N :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h2N⟩
  have hdiv2 : 2 * N * q2 + (2 * v + N) % (2 * N) = 2 * v + N := Int.mul_ediv_add_emod _ _
  have hv_bd : -N ≤ 2 * (v - q2 * N) ∧ 2 * (v - q2 * N) ≤ N := by constructor <;> linarith
  have hmod1 : 0 ≤ (2 * u + v - q2 * N + N) % (2 * N) ∧
      (2 * u + v - q2 * N + N) % (2 * N) < 2 * N :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h2N⟩
  have hdiv1 : 2 * N * q1 + (2 * u + v - q2 * N + N) % (2 * N) = 2 * u + v - q2 * N + N :=
    Int.mul_ediv_add_emod _ _
  have hu_bd : -N ≤ 2 * (u - q1 * N) + (v - q2 * N) ∧
      2 * (u - q1 * N) + (v - q2 * N) ≤ N := by constructor <;> linarith
  have hsq1 : (2 * (u - q1 * N) + (v - q2 * N)) ^ 2 ≤ N ^ 2 := by nlinarith
  have hsq2 : (2 * (v - q2 * N)) ^ 2 ≤ N ^ 2 := by nlinarith
  have hprod : (x - q * y) * conj y = ⟨u - q1 * N, v - q2 * N⟩ := by
    have hmul : (q * y) * conj y = q * (norm y : O11) := by rw [mul_assoc, mul_conj]
    rw [sub_mul, hmul]
    apply O11.ext <;> simp [z, u, v, q, N]
  have hnorm_prod : normZ ((x - q * y) * conj y) = normZ (x - q * y) * N := by
    rw [normZ_mul, ← coe_norm (conj y), norm_conj]
  have h16 : 16 * (normZ (x - q * y) * N) =
      4 * (2 * (u - q1 * N) + (v - q2 * N)) ^ 2 + 11 * (2 * (v - q2 * N)) ^ 2 := by
    rw [← hnorm_prod, hprod]
    unfold normZ; simp; ring
  have hltZ : normZ (x - q * y) < N := by
    nlinarith
  zify
  rw [coe_norm]
  exact hltZ

/-- Euclid's lemma in `O11`: any irreducible (via norm) element is prime. -/
lemma prime_of_norm_irred {π : O11} (hπ1 : 1 < norm π)
    (hirr : ∀ a b : O11, π = a * b → norm a = 1 ∨ norm b = 1) :
    ∀ x y : O11, π ∣ x * y → π ∣ x ∨ π ∣ y := by
  classical
  intro x y hdiv
  by_cases hx : π ∣ x
  · exact Or.inl hx
  · right
    set S : Set ℕ := {n : ℕ | 0 < n ∧ ∃ a b : O11, norm (a * π + b * x) = n}
    have hSne : S.Nonempty := ⟨norm π, by omega, 1, 0, by simp⟩
    have hd_spec := Nat.find_spec hSne
    rcases hd_spec.2 with ⟨a₀, b₀, hd_eq⟩
    set d : O11 := a₀ * π + b₀ * x
    have hd_pos : 0 < norm d := by rw [hd_eq]; exact hd_spec.1
    have hd_ne : d ≠ 0 := by intro h; rw [h, norm_zero] at hd_pos; omega
    have hd_min : ∀ c : O11, (∃ a b : O11, a * π + b * x = c) → c ≠ 0 → norm d ≤ norm c := by
      intro c ⟨a, b, hab⟩ hc
      rw [hd_eq]
      refine Nat.find_min' hSne ⟨?_, a, b, by rw [hab]⟩
      have : norm c ≠ 0 := mt (norm_eq_zero_iff c).mp hc
      omega
    have hd_dvd_comb : ∀ a b : O11, d ∣ a * π + b * x := by
      intro a b
      rcases exists_euclid_div (a * π + b * x) d hd_ne with ⟨q, r, hqr, hlt⟩
      by_cases hr : r = 0
      · exact ⟨q, by rw [hqr, hr, add_zero, mul_comm]⟩
      · exfalso
        have hr_comb : ∃ a' b' : O11, a' * π + b' * x = r :=
          ⟨a - q * a₀, b - q * b₀, by
            have : r = (a * π + b * x) - q * (a₀ * π + b₀ * x) := by
              change r = (a * π + b * x) - q * d
              linear_combination -hqr
            rw [this]; ring⟩
        have := hd_min r hr_comb hr
        omega
    have hd_dvd_π : d ∣ π := by
      have := hd_dvd_comb 1 0; simpa using this
    have hd_dvd_x : d ∣ x := by
      have := hd_dvd_comb 0 1; simpa using this
    rcases hd_dvd_π with ⟨k, hk⟩
    rcases hirr d k hk with hd1 | hk1
    · rcases (norm_eq_one_iff d).mp hd1 with hd_one | hd_neg
      · rcases hdiv with ⟨t, ht⟩
        refine ⟨a₀ * y + b₀ * t, ?_⟩
        have h1 : a₀ * π + b₀ * x = 1 := hd_one
        calc y = 1 * y := (one_mul y).symm
          _ = (a₀ * π + b₀ * x) * y := by rw [h1]
          _ = a₀ * y * π + b₀ * (x * y) := by ring
          _ = a₀ * y * π + b₀ * (π * t) := by rw [ht]
          _ = π * (a₀ * y + b₀ * t) := by ring
      · rcases hdiv with ⟨t, ht⟩
        refine ⟨-(a₀ * y + b₀ * t), ?_⟩
        have h1 : -(a₀ * π + b₀ * x) = 1 := by rw [show a₀ * π + b₀ * x = d from rfl, hd_neg]; ring
        calc y = 1 * y := (one_mul y).symm
          _ = (-(a₀ * π + b₀ * x)) * y := by rw [h1]
          _ = -(a₀ * y * π + b₀ * (x * y)) := by ring
          _ = -(a₀ * y * π + b₀ * (π * t)) := by rw [ht]
          _ = π * -(a₀ * y + b₀ * t) := by ring
    · exfalso
      rcases (norm_eq_one_iff k).mp hk1 with rfl | rfl
      · rw [mul_one] at hk; exact hx (hk ▸ hd_dvd_x)
      · rcases hd_dvd_x with ⟨t, ht⟩
        exact hx ⟨-t, by rw [ht, hk]; ring⟩

lemma prime_of_norm_prime {π : O11} (hp : Nat.Prime (norm π)) :
    ∀ x y : O11, π ∣ x * y → π ∣ x ∨ π ∣ y := by
  refine prime_of_norm_irred hp.one_lt ?_
  intro a b hab
  have hmul : norm π = norm a * norm b := by rw [hab, norm_mul]
  exact hp.eq_one_or_self_of_dvd (norm a) ⟨norm b, hmul⟩ |>.imp id (fun h => by
    rw [h] at hmul
    exact (mul_left_cancel₀ hp.ne_zero (by linarith : norm π * 1 = norm π * norm b)).symm)

lemma norm_ge_of_inert_prime {p : ℕ} (hp : Nat.Prime p) (hchi : chiNeg11 p = -1) :
    ∀ x : O11, norm x ≠ p := by
  intro x hnx
  have h4 : (2 * x.a + x.b) ^ 2 + 11 * x.b ^ 2 = 4 * (p : ℤ) := by
    have hZ : normZ x = p := by rw [← coe_norm, hnx]
    unfold normZ at hZ; linarith
  by_cases hp2 : p = 2
  · subst hp2
    norm_num at h4
    have hb0 : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]
    rw [hb0] at h4
    have ha2 : x.a ^ 2 = 2 := by linarith
    have hlt1 : -1 ≤ x.a := by nlinarith
    have hlt2 : x.a ≤ 1 := by nlinarith
    interval_cases x.a <;> norm_num at ha2
  · have hp11 : p ≠ 11 := by intro h; rw [h] at hchi; norm_num [chiNeg11] at hchi
    have : Fact p.Prime := ⟨hp⟩
    have hleg := chiNeg11_prime_eq_legendre hp2 hp11
    rw [hchi] at hleg
    have hpb : ¬ (p : ℤ) ∣ x.b := by
      intro ⟨k, hk⟩
      have hpa : (p : ℤ) ∣ 2 * x.a + x.b := by
        have hsq : (p : ℤ) ∣ (2 * x.a + x.b) ^ 2 := by
          refine ⟨4 - 11 * p * k ^ 2, ?_⟩
          rw [hk] at h4 ⊢; linarith
        exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hsq
      have h2a : (p : ℤ) ∣ 2 * x.a := by
        have := dvd_sub hpa ⟨k, hk⟩; simpa using this
      have ha : (p : ℤ) ∣ x.a := by
        rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd h2a with h2 | ha
        · exfalso
          have : p ∣ 2 := Int.ofNat_dvd.mp h2
          exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) this) hp.two_le)
        · exact ha
      rcases ha with ⟨j, hj⟩
      have hp2dvd : (p : ℤ) ^ 2 ∣ normZ x := by
        refine ⟨j ^ 2 + j * k + 3 * k ^ 2, ?_⟩
        unfold normZ; rw [hj, hk]; ring
      have hZ : normZ x = p := by rw [← coe_norm, hnx]
      rw [hZ] at hp2dvd
      rcases hp2dvd with ⟨m, hm⟩
      have hne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hpm1 : (p : ℤ) * m = 1 := by
        have h1 : (p : ℤ) * ((p : ℤ) * m) = (p : ℤ) * 1 := by linarith
        exact mul_left_cancel₀ hne h1
      have hp2Z : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      have hm_cases : m ≤ 0 ∨ 1 ≤ m := by omega
      rcases hm_cases with hm0 | hm1 <;> nlinarith
    have hbz : (x.b : ZMod p) ≠ 0 := by
      intro hz; exact hpb ((ZMod.intCast_zmod_eq_zero_iff_dvd x.b p).mp hz)
    have hsq : IsSquare ((-11 : ℤ) : ZMod p) := by
      refine ⟨((2 * x.a + x.b : ℤ) : ZMod p) * ((x.b : ZMod p)⁻¹), ?_⟩
      have hmod : (((2 * x.a + x.b : ℤ) : ZMod p)) ^ 2 + 11 * ((x.b : ZMod p)) ^ 2 = 0 := by
        have hcast := congrArg (Int.cast : ℤ → ZMod p) h4
        push_cast at hcast
        simpa [CharP.cast_eq_zero] using hcast
      have hsq_eq : (((2 * x.a + x.b : ℤ) : ZMod p)) ^ 2 = (-11 : ZMod p) * ((x.b : ZMod p)) ^ 2 := by
        linear_combination hmod
      calc ((-11 : ℤ) : ZMod p)
          = (-11 : ZMod p) * ((x.b : ZMod p) ^ 2 * ((x.b : ZMod p)⁻¹) ^ 2) := by
            push_cast; field_simp [hbz]
        _ = ((-11 : ZMod p) * (x.b : ZMod p) ^ 2) * ((x.b : ZMod p)⁻¹) ^ 2 := by ring
        _ = ((2 * x.a + x.b : ℤ) : ZMod p) ^ 2 * ((x.b : ZMod p)⁻¹) ^ 2 := by rw [← hsq_eq]
        _ = (((2 * x.a + x.b : ℤ) : ZMod p) * (x.b : ZMod p)⁻¹) *
            (((2 * x.a + x.b : ℤ) : ZMod p) * (x.b : ZMod p)⁻¹) := by ring
    have h11z : ((-11 : ℤ) : ZMod p) ≠ 0 := by
      intro hz
      have h11dvd : (p : ℤ) ∣ -11 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-11) p).mp hz
      have : p ∣ 11 := by
        have := Int.natCast_dvd_natCast.mp (by simpa using dvd_neg.mp h11dvd : (p : ℤ) ∣ (11 : ℕ))
        exact this
      exact hp11 ((Nat.Prime.dvd_iff_eq (by norm_num) hp.ne_one).mp this).symm
    have h1 := (legendreSym.eq_one_iff p h11z).mpr hsq
    omega

lemma prime_natCast_of_inert {p : ℕ} (hp : Nat.Prime p) (hchi : chiNeg11 p = -1) :
    ∀ x y : O11, (p : O11) ∣ x * y → (p : O11) ∣ x ∨ (p : O11) ∣ y := by
  refine prime_of_norm_irred ?_ ?_
  · rw [norm_natCast]; nlinarith [hp.two_le]
  · intro a b hab
    have hmul : p ^ 2 = norm a * norm b := by rw [← norm_natCast, hab, norm_mul]
    have ha_dvd : norm a ∣ p ^ 2 := ⟨norm b, hmul⟩
    rw [Nat.dvd_prime_pow hp] at ha_dvd
    rcases ha_dvd with ⟨i, hi, hai⟩
    interval_cases i
    · left; simpa using hai
    · exfalso; exact norm_ge_of_inert_prime hp hchi a (by simpa using hai)
    · right
      rw [hai] at hmul
      have : p ^ 2 * 1 = p ^ 2 * norm b := by linarith
      exact (mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) this).symm

lemma exists_split_prime {p : ℕ} (hp : Nat.Prime p) (hchi : chiNeg11 p = 1) :
    ∃ π : O11, norm π = p ∧ ¬ π ∣ conj π := by
  have hp2 : p ≠ 2 := by intro h; rw [h] at hchi; norm_num [chiNeg11] at hchi
  have hp11 : p ≠ 11 := by intro h; rw [h] at hchi; norm_num [chiNeg11] at hchi
  have : Fact p.Prime := ⟨hp⟩
  have hleg := chiNeg11_prime_eq_legendre hp2 hp11
  rw [hchi] at hleg
  have h11z : ((-11 : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have h11dvd : (p : ℤ) ∣ -11 := (ZMod.intCast_zmod_eq_zero_iff_dvd (-11) p).mp hz
    have : p ∣ 11 := Int.natCast_dvd_natCast.mp (by simpa using dvd_neg.mp h11dvd : (p : ℤ) ∣ (11 : ℕ))
    exact hp11 ((Nat.Prime.dvd_iff_eq (by norm_num) hp.ne_one).mp this).symm
  rcases (legendreSym.eq_one_iff p h11z).mp hleg.symm with ⟨r, hr⟩
  let c0 : ℤ := (r.val : ℤ)
  let c : ℤ := if c0 % 2 = 1 then c0 else c0 + p
  have hpodd : (p : ℤ) % 2 = 1 := by
    rcases Nat.Prime.odd_of_ne_two hp hp2 with ⟨k, hk⟩; omega
  have hc_odd : c % 2 = 1 := by dsimp [c]; split_ifs <;> omega
  have hc_cast : (c : ZMod p) = r := by
    dsimp [c, c0]
    split_ifs <;> simp
  have hpdvd4 : (p : ℤ) ∣ c ^ 2 + 11 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hc_cast, sq, ← hr]
    push_cast; ring
  let a : ℤ := (c - 1) / 2
  have hc_eq : c = 2 * a + 1 := by omega
  have hpdvd_norm : (p : ℤ) ∣ normZ ⟨a, 1⟩ := by
    have h4 : 4 * normZ ⟨a, 1⟩ = c ^ 2 + 11 := by unfold normZ; simp [hc_eq]; ring
    have h4dvd : (p : ℤ) ∣ 4 * normZ ⟨a, 1⟩ := h4 ▸ hpdvd4
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd h4dvd with h4p | hdone
    · exfalso
      have : p ∣ 4 := Int.ofNat_dvd.mp h4p
      have : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using this : p ∣ 2 ^ 2)
      exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) this) hp.two_le)
    · exact hdone
  have hndvd1 : ¬ (p : O11) ∣ ⟨a, 1⟩ := by
    rintro ⟨q, hq⟩
    have hb := congrArg O11.b hq
    simp at hb
    have : (p : ℤ) ∣ 1 := ⟨q.b, hb⟩
    have : p ∣ 1 := Int.ofNat_dvd.mp this
    exact hp.ne_one (Nat.dvd_one.mp this)
  have hndvd2 : ¬ (p : O11) ∣ conj ⟨a, 1⟩ := by
    rintro ⟨q, hq⟩
    have hb := congrArg O11.b hq
    simp at hb
    have : (p : ℤ) ∣ -1 := ⟨q.b, hb⟩
    have : (p : ℤ) ∣ 1 := dvd_neg.mp this
    have : p ∣ 1 := Int.ofNat_dvd.mp this
    exact hp.ne_one (Nat.dvd_one.mp this)
  have hdvd_prod : (p : O11) ∣ ⟨a, 1⟩ * conj ⟨a, 1⟩ := by
    rw [mul_conj]
    rcases hpdvd_norm with ⟨k, hk⟩
    refine ⟨(k : O11), ?_⟩
    apply O11.ext
    · simp [coe_norm, hk]
    · simp
  have hnotirr : ¬ ∀ u v : O11, (p : O11) = u * v → norm u = 1 ∨ norm v = 1 := by
    intro hirr
    have hp_prime := prime_of_norm_irred (by rw [norm_natCast]; nlinarith [hp.two_le]) hirr
    rcases hp_prime ⟨a, 1⟩ (conj ⟨a, 1⟩) hdvd_prod with h1 | h2
    · exact hndvd1 h1
    · exact hndvd2 h2
  push Not at hnotirr
  rcases hnotirr with ⟨π, q, hpq, hπ1, hq1⟩
  have hmul : p ^ 2 = norm π * norm q := by rw [← norm_natCast, hpq, norm_mul]
  have hπ_dvd : norm π ∣ p ^ 2 := ⟨norm q, hmul⟩
  rw [Nat.dvd_prime_pow hp] at hπ_dvd
  rcases hπ_dvd with ⟨i, hi, hπi⟩
  have hnorm_π : norm π = p := by
    interval_cases i
    · exfalso; exact hπ1 (by simpa using hπi)
    · simpa using hπi
    · exfalso
      rw [hπi] at hmul
      have : p ^ 2 * 1 = p ^ 2 * norm q := by linarith
      exact hq1 (mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) this).symm
  refine ⟨π, hnorm_π, ?_⟩
  rintro ⟨u, hu⟩
  have hu1 : norm u = 1 := by
    have : p = p * norm u := by
      calc p = norm π := hnorm_π.symm
        _ = norm (conj π) := (norm_conj π).symm
        _ = norm (π * u) := by rw [hu]
        _ = norm π * norm u := norm_mul π u
        _ = p * norm u := by rw [hnorm_π]
    exact (mul_left_cancel₀ hp.ne_zero (by linarith : p * 1 = p * norm u)).symm
  rcases (norm_eq_one_iff u).mp hu1 with rfl | rfl
  · rw [mul_one] at hu
    have hb : π.b = 0 := by have := congrArg O11.b hu; simp at this; omega
    have hZ : normZ π = p := by rw [← coe_norm, hnorm_π]
    unfold normZ at hZ; rw [hb] at hZ
    have hsq : π.a.natAbs ^ 2 = p := by zify; rw [sq_abs]; linarith
    have hdvd : π.a.natAbs ∣ p := ⟨π.a.natAbs, by linarith⟩
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · rw [h1] at hsq; exact hp.ne_one hsq.symm
    · rw [hp'] at hsq; nlinarith [hp.two_le]
  · have ha : 2 * π.a + π.b = 0 := by
      have := congrArg O11.a hu; simp at this; omega
    have hZ : normZ π = p := by rw [← coe_norm, hnorm_π]
    have h4 : (2 * π.a + π.b) ^ 2 + 11 * π.b ^ 2 = 4 * (p : ℤ) := by unfold normZ at hZ; linarith
    rw [ha] at h4
    have h11 : (11 : ℤ) ∣ 4 * (p : ℤ) := ⟨π.b ^ 2, by linarith⟩
    have h11' : 11 ∣ 4 * p := Int.ofNat_dvd.mp h11
    have h11p : 11 ∣ p := (Nat.Prime.dvd_mul (by norm_num)).mp h11' |>.resolve_left (by norm_num)
    exact hp11 ((Nat.Prime.dvd_iff_eq hp (by norm_num)).mp h11p)

/-- The finite set of all elements in `O11` of norm `n`. -/
def sols (n : ℕ) : Finset O11 :=
  (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).image
    (fun p => (⟨p.1, p.2⟩ : O11)) |>.filter (fun x => norm x = n)

lemma mem_sols_iff {n : ℕ} {x : O11} : x ∈ sols n ↔ norm x = n := by
  unfold sols
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hnx
  refine ⟨(x.a, x.b), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
  all_goals
    have hZ : normZ x = n := by rw [← coe_norm, hnx]
    have h4 : (2 * x.a + x.b) ^ 2 + 11 * x.b ^ 2 = 4 * (n : ℤ) := by unfold normZ at hZ; linarith
    have hb_bd : -(n : ℤ) ≤ x.b ∧ x.b ≤ (n : ℤ) := by
      constructor <;> nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]
    have h2ab_bd : -(2 * (n : ℤ)) ≤ 2 * x.a + x.b ∧ 2 * x.a + x.b ≤ 2 * (n : ℤ) := by
      constructor <;> nlinarith [sq_nonneg (2 * x.a + x.b), sq_nonneg x.b]
    omega

lemma sols_one_card : (sols 1).card = 2 := by
  have hset : sols 1 = {1, -1} := by
    ext x
    simp [mem_sols_iff, norm_eq_one_iff]
  rw [hset, Finset.card_pair]
  intro h
  have := congrArg O11.a h
  norm_num at this

/-- Divisor sum `h11 n = ∑_{d ∣ n} chiNeg11 d`. -/
def h11 (n : ℕ) : ℤ := ∑ d ∈ n.divisors, chiNeg11 d

lemma h11_one : h11 1 = 1 := by decide

lemma h11_mul_coprime {a b : ℕ} (hab : Nat.Coprime a b) : h11 (a * b) = h11 a * h11 b := by
  unfold h11
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Nat.mem_divisors] at hp ⊢
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hp.1.2 hp.2.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
    have hcop : Nat.Coprime p₁.1 p₂.2 := hab.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1
    have hcop2 : Nat.Coprime p₂.1 p₁.2 := hab.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1
    have hd1 : p₁.1 ∣ p₂.1 := hcop.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
    have hd2 : p₂.1 ∣ p₁.1 := hcop2.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
    have h1 : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
    have hne : p₁.1 ≠ 0 := by intro h0; rw [h0] at hp₁; exact hp₁.1.2 (zero_dvd_iff.mp hp₁.1.1)
    have h2 : p₁.2 = p₂.2 := mul_left_cancel₀ hne (h1 ▸ heq)
    exact Prod.ext h1 h2
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hd.2
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hd.2
    refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha0⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb0⟩⟩, ?_⟩
    have hcop_g : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
      hab.coprime_dvd_left (Nat.gcd_dvd_right d a) |>.coprime_dvd_right (Nat.gcd_dvd_right d b)
    have h1 : Nat.gcd d a * Nat.gcd d b ∣ d := hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
    have h2 : d ∣ Nat.gcd d a * Nat.gcd d b := by
      have hmul_eq : Nat.gcd d a * Nat.gcd d b = Nat.gcd d (a * b) := (Nat.Coprime.gcd_mul d hab).symm
      rw [hmul_eq, Nat.gcd_eq_left hd.1]
    exact Nat.dvd_antisymm h1 h2
  · intro p _; exact (chiNeg11_mul p.1 p.2).symm

lemma h11_prime_pow {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    h11 (p ^ k) = ∑ j ∈ Finset.range (k + 1), chiNeg11 p ^ j := by
  have hpow : ∀ j : ℕ, chiNeg11 (p ^ j) = chiNeg11 p ^ j := by
    intro j
    induction j with
    | zero => simp [chiNeg11]
    | succ j ih => rw [pow_succ, pow_succ, chiNeg11_mul, ih]
  unfold h11
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact hpow j

/-- Core representation-number theorem: `#{x ∈ O11 : norm x = n} = 2 * ∑_{d ∣ n} chiNeg11 d`. -/
theorem card_sols_eq (n : ℕ) (hn : 0 < n) : ((sols n).card : ℤ) = 2 * h11 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn1 : n = 1
    · subst hn1; rw [sols_one_card, h11_one]; norm_num
    · have hgt1 : 1 < n := by omega
      set p := n.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      set k := n.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd (by omega) hpdvd
      set m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hn_eq; omega
        · exact hpos
      have hp_ndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
      have hcop : Nat.Coprime (p ^ k) m :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left k
      have hm_lt : m < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        nlinarith
      have hchi_cases : chiNeg11 p = 0 ∨ chiNeg11 p = 1 ∨ chiNeg11 p = -1 := by
        unfold chiNeg11; split_ifs <;> simp
      rcases hchi_cases with h0 | h1 | hm1
      · -- Case `chiNeg11 p = 0`, so `p = 11` (ramified).
        have hp11 : p = 11 := by
          have hmod0 : p % 11 = 0 := by unfold chiNeg11 at h0; split_ifs at h0 with h <;> first | exact h | omega
          exact (Nat.Prime.dvd_iff_eq hp (by norm_num)).mp (Nat.dvd_of_mod_eq_zero hmod0)
        have h11dvd : 11 ∣ n := hp11 ▸ hpdvd
        set π : O11 := ⟨1, -2⟩
        have hπ_norm : norm π = 11 := by decide
        have hπ_conj : conj π = -π := by apply O11.ext <;> decide
        have hπ_prime : ∀ x y : O11, π ∣ x * y → π ∣ x ∨ π ∣ y :=
          prime_of_norm_prime (by rw [hπ_norm]; norm_num)
        have hπ_dvd_all : ∀ x ∈ sols n, π ∣ x := by
          intro x hx
          have hnx : norm x = n := mem_sols_iff.mp hx
          have hdvd : π ∣ x * conj x := by
            rw [mul_conj, hnx]
            refine ⟨(-π) * ((n / 11 : ℕ) : O11), ?_⟩
            have hπ2 : π * (-π) = ((11 : ℕ) : O11) := by apply O11.ext <;> decide
            have h11n : 11 * (n / 11) = n := Nat.mul_div_cancel' h11dvd
            rw [← mul_assoc, hπ2, ← Nat.cast_mul, h11n]
          rcases hπ_prime x (conj x) hdvd with h | h
          · exact h
          · rcases h with ⟨u, hu⟩
            refine ⟨-conj u, ?_⟩
            have := congrArg conj hu
            rw [conj_conj, conj_mul, hπ_conj] at this
            linear_combination this
        have hcard : (sols (n / 11)).card = (sols n).card := by
          refine Finset.card_bij (fun y _ => π * y) ?_ ?_ ?_
          · intro y hy
            rw [mem_sols_iff] at hy ⊢
            rw [norm_mul, hπ_norm, hy, Nat.mul_div_cancel' h11dvd]
          · intro y₁ _ y₂ _ heq
            have hπne : π ≠ 0 := by intro h; rw [h, norm_zero] at hπ_norm; omega
            exact mul_left_cancel₀ hπne heq
          · intro x hx
            rcases hπ_dvd_all x hx with ⟨y, rfl⟩
            refine ⟨y, ?_, rfl⟩
            rw [mem_sols_iff] at hx ⊢
            rw [norm_mul, hπ_norm] at hx
            have h11n : 11 * (n / 11) = n := Nat.mul_div_cancel' h11dvd
            omega
        have hn11_pos : 0 < n / 11 := Nat.div_pos (Nat.le_of_dvd hn h11dvd) (by norm_num)
        have hn11_lt : n / 11 < n := Nat.div_lt_self hn (by norm_num)
        rw [← hcard, ih (n / 11) hn11_lt hn11_pos]
        have hdiv_eq : n / 11 = 11 ^ (k - 1) * m := by
          have hk1 : 11 ^ k = 11 * 11 ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          rw [hn_eq, hp11, hk1, mul_assoc]
          exact Nat.mul_div_right _ (by norm_num)
        have hcop' : Nat.Coprime (11 ^ (k - 1)) m := by
          have := (hp.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left (k - 1)
          rwa [hp11] at this
        have hcop11 : Nat.Coprime (11 ^ k) m := hp11 ▸ hcop
        have h11p : Nat.Prime 11 := by norm_num
        have hh11 : ∀ j : ℕ, h11 (11 ^ j) = 1 := by
          intro j
          rw [h11_prime_pow h11p j, Finset.sum_range_succ']
          simp [hp11 ▸ h0]
        rw [hdiv_eq, hn_eq, hp11, h11_mul_coprime hcop', h11_mul_coprime hcop11, hh11, hh11]
      · -- Case `chiNeg11 p = 1` (split).
        rcases exists_split_prime hp h1 with ⟨π, hπ_norm, hπ_ndvd_conj⟩
        have hπ_prime : ∀ x y : O11, π ∣ x * y → π ∣ x ∨ π ∣ y :=
          prime_of_norm_prime (hπ_norm.symm ▸ hp)
        have hcπ_prime : ∀ x y : O11, conj π ∣ x * y → conj π ∣ x ∨ conj π ∣ y :=
          prime_of_norm_prime ((norm_conj π).trans hπ_norm |>.symm ▸ hp)
        have hπ_ne : π ≠ 0 := by intro h; rw [h, norm_zero] at hπ_norm; exact hp.ne_zero hπ_norm.symm
        have hcπ_ne : conj π ≠ 0 := by
          intro h
          have h0 := congrArg norm h
          rw [norm_conj, hπ_norm, norm_zero] at h0
          exact hp.ne_zero h0
        have hπ_dvd_pow_conj : ∀ r : ℕ, ¬ π ∣ conj π ^ r → ¬ π ∣ conj π ^ (r + 1) := by
          intro r hr h
          rw [pow_succ] at h
          rcases hπ_prime _ _ h with h1 | h2
          · exact hr h1
          · exact hπ_ndvd_conj h2
        have hπ_ndvd_pow : ∀ r : ℕ, ¬ π ∣ conj π ^ r := by
          intro r
          induction r with
          | zero =>
            intro ⟨u, hu⟩
            have hnu := congrArg norm hu
            rw [pow_zero, norm_one, norm_mul, hπ_norm] at hnu
            have hupos : 1 ≤ norm u := by
              cases hu0 : norm u with
              | zero => rw [hu0, mul_zero] at hnu; omega
              | succ _ => omega
            nlinarith [hp.two_le]
          | succ r ihr => exact hπ_dvd_pow_conj r ihr
        have hsurj : ∀ j : ℕ, ∀ x : O11, norm x = p ^ j * m →
            ∃ i ≤ j, ∃ y ∈ sols m, x = π ^ i * conj π ^ (j - i) * y := by
          intro j
          induction j with
          | zero =>
            intro x hx
            exact ⟨0, le_refl 0, x, mem_sols_iff.mpr (by simpa using hx), by simp⟩
          | succ j ihj =>
            intro x hx
            have hpdvd_x : (p : O11) ∣ x * conj x := by
              rw [mul_conj, hx]
              refine ⟨((p ^ j * m : ℕ) : O11), ?_⟩
              rw [← Nat.cast_mul, pow_succ', mul_assoc]
            have hπ_dvd_p : π ∣ (p : O11) := ⟨conj π, by rw [mul_conj, hπ_norm]⟩
            have hπ_dvd_xcx : π ∣ x * conj x := dvd_trans hπ_dvd_p hpdvd_x
            rcases hπ_prime x (conj x) hπ_dvd_xcx with ⟨x', hx'⟩ | ⟨x', hx'⟩
            · have hnx' : norm x' = p ^ j * m := by
                have h1 := congrArg norm hx'
                rw [hx, norm_mul, hπ_norm, pow_succ', mul_assoc] at h1
                exact mul_left_cancel₀ hp.ne_zero h1.symm
              rcases ihj x' hnx' with ⟨i, hi, y, hy, rfl⟩
              refine ⟨i + 1, by omega, y, hy, ?_⟩
              have hsub : j + 1 - (i + 1) = j - i := by omega
              rw [hsub, hx', pow_succ']
              ring
            · have hx_eq : x = conj π * conj x' := by
                have := congrArg conj hx'
                rw [conj_conj, conj_mul] at this
                exact this
              have hnx' : norm (conj x') = p ^ j * m := by
                have h1 := congrArg norm hx_eq
                rw [hx, norm_mul, norm_conj, hπ_norm, pow_succ', mul_assoc] at h1
                exact mul_left_cancel₀ hp.ne_zero h1.symm
              rcases ihj (conj x') hnx' with ⟨i, hi, y, hy, hy_eq⟩
              refine ⟨i, by omega, y, hy, ?_⟩
              have hsub : j + 1 - i = (j - i) + 1 := by omega
              rw [hsub, hx_eq, hy_eq, pow_succ']
              ring
        have hcard : ((Finset.range (k + 1)) ×ˢ sols m).card = (sols n).card := by
          refine Finset.card_bij (fun q _ => π ^ q.1 * conj π ^ (k - q.1) * q.2) ?_ ?_ ?_
          · intro q hq
            simp only [Finset.mem_product, Finset.mem_range, mem_sols_iff] at hq ⊢
            rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_conj, hπ_norm, hq.2, ← pow_add,
              Nat.add_sub_cancel' (by omega : q.1 ≤ k), hn_eq]
          · intro q₁ hq₁ q₂ hq₂ heq
            simp only [Finset.mem_product, Finset.mem_range, mem_sols_iff] at hq₁ hq₂
            have hidx_eq : q₁.1 = q₂.1 := by
              by_contra hne
              wlog hlt : q₁.1 < q₂.1 generalizing q₁ q₂
              · exact this q₂ q₁ heq.symm hq₂ hq₁ (Ne.symm hne) (by omega)
              have hcancel : conj π ^ (q₂.1 - q₁.1) * q₁.2 = π ^ (q₂.1 - q₁.1) * q₂.2 := by
                have hfac1 : π ^ q₁.1 * conj π ^ (k - q₁.1) =
                    (π ^ q₁.1 * conj π ^ (k - q₂.1)) * conj π ^ (q₂.1 - q₁.1) := by
                  rw [mul_assoc, ← pow_add]
                  congr 2; omega
                have hfac2 : π ^ q₂.1 * conj π ^ (k - q₂.1) =
                    (π ^ q₁.1 * conj π ^ (k - q₂.1)) * π ^ (q₂.1 - q₁.1) := by
                  have : π ^ q₂.1 = π ^ q₁.1 * π ^ (q₂.1 - q₁.1) := by
                    rw [← pow_add]; congr 1; omega
                  rw [this]; ring
                have hne0 : π ^ q₁.1 * conj π ^ (k - q₂.1) ≠ 0 :=
                  mul_ne_zero (pow_ne_zero _ hπ_ne) (pow_ne_zero _ hcπ_ne)
                apply mul_left_cancel₀ hne0
                calc (π ^ q₁.1 * conj π ^ (k - q₂.1)) * (conj π ^ (q₂.1 - q₁.1) * q₁.2)
                    = π ^ q₁.1 * conj π ^ (k - q₁.1) * q₁.2 := by rw [← mul_assoc, ← hfac1]
                  _ = π ^ q₂.1 * conj π ^ (k - q₂.1) * q₂.2 := heq
                  _ = (π ^ q₁.1 * conj π ^ (k - q₂.1)) * (π ^ (q₂.1 - q₁.1) * q₂.2) := by
                      rw [← mul_assoc, ← hfac2]
              have hπ_dvd : π ∣ conj π ^ (q₂.1 - q₁.1) * q₁.2 := by
                rw [hcancel]
                have hd : 1 ≤ q₂.1 - q₁.1 := by omega
                have hpow : π ^ (q₂.1 - q₁.1) = π * π ^ (q₂.1 - q₁.1 - 1) := by
                  conv_lhs => rw [show q₂.1 - q₁.1 = (q₂.1 - q₁.1 - 1) + 1 by omega, pow_succ']
                rw [hpow, mul_assoc]
                exact dvd_mul_right π _
              rcases hπ_prime _ _ hπ_dvd with hbad | hπq1
              · exact hπ_ndvd_pow (q₂.1 - q₁.1) hbad
              · rcases hπq1 with ⟨u, hu⟩
                have hpm : p ∣ m := ⟨norm u, by rw [← hq₁.2, hu, norm_mul, hπ_norm]⟩
                exact hp_ndvd_m hpm
            have h2 : q₁.2 = q₂.2 := by
              rw [hidx_eq] at heq
              exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hπ_ne) (pow_ne_zero _ hcπ_ne)) heq
            exact Prod.ext hidx_eq h2
          · intro x hx
            rw [mem_sols_iff, hn_eq] at hx
            rcases hsurj k x hx with ⟨i, hi, y, hy, rfl⟩
            exact ⟨(i, y), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hy⟩, rfl⟩
        rw [Finset.card_product, Finset.card_range] at hcard
        rw [← hcard, Nat.cast_mul, ih m hm_lt hm_pos, hn_eq, h11_mul_coprime hcop,
          h11_prime_pow hp k]
        simp only [h1, one_pow, Finset.sum_const, Finset.card_range]
        push_cast; ring
      · -- Case `chiNeg11 p = -1` (inert).
        have hp_prime : ∀ x y : O11, (p : O11) ∣ x * y → (p : O11) ∣ x ∨ (p : O11) ∣ y :=
          prime_natCast_of_inert hp hm1
        have hp_dvd_all : ∀ x ∈ sols n, (p : O11) ∣ x := by
          intro x hx
          have hnx : norm x = n := mem_sols_iff.mp hx
          have hdvd : (p : O11) ∣ x * conj x := by
            rw [mul_conj, hnx]
            refine ⟨((n / p : ℕ) : O11), ?_⟩
            rw [← Nat.cast_mul, Nat.mul_div_cancel' hpdvd]
          rcases hp_prime x (conj x) hdvd with h | ⟨u, hu⟩
          · exact h
          · refine ⟨conj u, ?_⟩
            have := congrArg conj hu
            rw [conj_conj, conj_mul, conj_natCast] at this
            exact this
        by_cases hk1 : k = 1
        · have hempty : sols n = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rcases hp_dvd_all x hx with ⟨u, rfl⟩
            have hnx : norm ((p : O11) * u) = n := mem_sols_iff.mp hx
            rw [norm_mul, norm_natCast, hn_eq, hk1, pow_one] at hnx
            have hpm : p ∣ m := ⟨norm u, by
              have : p * (p * norm u) = p * m := by linarith
              exact (mul_left_cancel₀ hp.ne_zero this).symm⟩
            exact hp_ndvd_m hpm
          rw [hempty, Finset.card_empty, hn_eq, h11_mul_coprime hcop, hk1, h11_prime_pow hp 1]
          simp [hm1]
        · have hk2 : 2 ≤ k := by omega
          set n' := p ^ (k - 2) * m
          have hn'_eq : n = p ^ 2 * n' := by
            rw [hn_eq]; dsimp [n']; rw [← mul_assoc, ← pow_add]; congr 2; omega
          have hn'_pos : 0 < n' := Nat.mul_pos (pow_pos hp.pos _) hm_pos
          have hn'_lt : n' < n := by
            have hp2gt : 1 < p ^ 2 := by nlinarith [hp.two_le]
            nlinarith
          have hp_ne : (p : O11) ≠ 0 := by
            intro h; have := congrArg norm h; rw [norm_natCast, norm_zero] at this
            exact hp.ne_zero (eq_zero_of_pow_eq_zero this)
          have hcard : (sols n').card = (sols n).card := by
            refine Finset.card_bij (fun y _ => (p : O11) * y) ?_ ?_ ?_
            · intro y hy
              rw [mem_sols_iff] at hy ⊢
              rw [norm_mul, norm_natCast, hy, hn'_eq]
            · intro y₁ _ y₂ _ heq; exact mul_left_cancel₀ hp_ne heq
            · intro x hx
              rcases hp_dvd_all x hx with ⟨y, rfl⟩
              refine ⟨y, ?_, rfl⟩
              rw [mem_sols_iff] at hx ⊢
              rw [norm_mul, norm_natCast, hn'_eq] at hx
              exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) hx
          have hcop' : Nat.Coprime (p ^ (k - 2)) m :=
            (hp.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left (k - 2)
          have hh_step : h11 (p ^ k) = h11 (p ^ (k - 2)) := by
            rw [h11_prime_pow hp k, h11_prime_pow hp (k - 2)]
            have hk_eq : k + 1 = (k - 2 + 1) + 2 := by omega
            rw [hk_eq, Finset.sum_range_succ, Finset.sum_range_succ, hm1]
            have : (-1 : ℤ) ^ (k - 2 + 1) + (-1 : ℤ) ^ (k - 2 + 1 + 1) = 0 := by
              rw [pow_succ]; ring
            linarith
          rw [← hcard, ih n' hn'_lt hn'_pos]
          dsimp [n']
          rw [hn_eq, h11_mul_coprime hcop', h11_mul_coprime hcop, hh_step]

end O11

/-! ## Section 3: Exact evaluation `L33 = 8 * π^2 / (11 * √33)` -/

def L33 : ℝ := ∑' k : ℕ, (chi33 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2

lemma summable_one_div_sq_nat : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  have h := (hasSum_zeta_two).summable
  rw [← summable_nat_add_iff 1] at h
  simpa using h

lemma hasSum_one_div_sq_nat : HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := hasSum_zeta_two
  rw [← hasSum_nat_add_iff' 1] at h
  simpa using h

lemma summable_chiNeg3_div_sq : Summable (fun k : ℕ => (chiNeg3 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2)
    summable_one_div_sq_nat fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2)]
  exact div_le_div_of_nonneg_right (chiNeg3_abs_le_one (k + 1)) (by positivity)

lemma summable_chiNeg11_div_sq : Summable (fun k : ℕ => (chiNeg11 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2)
    summable_one_div_sq_nat fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2)]
  exact div_le_div_of_nonneg_right (chiNeg11_abs_le_one (k + 1)) (by positivity)

lemma summable_chi33_div_sq : Summable (fun k : ℕ => (chi33 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2)
    summable_one_div_sq_nat fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2)]
  exact div_le_div_of_nonneg_right (chi33_abs_le_one (k + 1)) (by positivity)

private def gaussSum33 (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range 33, (chi33 j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / 33)

private lemma cexp_33_periodic (a b : ℕ) (h : a % 33 = b % 33) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / 33) =
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) / 33) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨((a : ℤ) - (b : ℤ)) / 33, ?_⟩
  have hdvd : (33 : ℤ) ∣ (a : ℤ) - (b : ℤ) := by omega
  have hcast : (((a : ℤ) - (b : ℤ)) / 33 : ℤ) * (33 : ℤ) = (a : ℤ) - (b : ℤ) :=
    Int.ediv_mul_cancel hdvd
  have hcastC : ((((a : ℤ) - (b : ℤ)) / 33 : ℤ) : ℂ) * 33 = (a : ℂ) - (b : ℂ) := by
    exact_mod_cast hcast
  calc 2 * ↑Real.pi * Complex.I * ↑a / 33
      = 2 * ↑Real.pi * Complex.I * ↑b / 33 +
        2 * ↑Real.pi * Complex.I * ((a : ℂ) - (b : ℂ)) / 33 := by ring
    _ = 2 * ↑Real.pi * Complex.I * ↑b / 33 +
        ((((a : ℤ) - (b : ℤ)) / 33 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        rw [← hcastC]; ring

private lemma gaussSum33_eq_chi33_mul (n : ℕ) :
    gaussSum33 n = (chi33 n : ℂ) * gaussSum33 1 := by
  have hmod : gaussSum33 n = gaussSum33 (n % 33) := by
    unfold gaussSum33
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h1 : 2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / 33 =
        2 * ↑Real.pi * Complex.I * ((n * j : ℕ) : ℂ) / 33 := by push_cast; ring
    have h2 : 2 * ↑Real.pi * Complex.I * ((n % 33 : ℕ) : ℂ) * (j : ℂ) / 33 =
        2 * ↑Real.pi * Complex.I * (((n % 33) * j : ℕ) : ℂ) / 33 := by push_cast; ring
    rw [h1, h2]
    exact cexp_33_periodic (n * j) ((n % 33) * j) (by simp [Nat.mul_mod])
  rw [hmod, ← chi33_mod n]
  generalize n % 33 = r
  by_cases hcop : Nat.Coprime r 33
  · have hchi_sq : (chi33 r : ℂ) * (chi33 r : ℂ) = 1 := by
      have : chi33 r = 1 ∨ chi33 r = -1 := by
        have h3 : r % 3 ≠ 0 := by
          intro h
          have h3d : 3 ∣ Nat.gcd r 33 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by norm_num)
          rw [hcop.gcd_eq_one] at h3d; exact absurd h3d (by norm_num)
        have h11 : r % 11 ≠ 0 := by
          intro h
          have h11d : 11 ∣ Nat.gcd r 33 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (by norm_num)
          rw [hcop.gcd_eq_one] at h11d; exact absurd h11d (by norm_num)
        unfold chi33 chiNeg3 chiNeg11
        split_ifs <;> omega
      rcases this with h | h <;> simp [h]
    calc gaussSum33 r
        = (chi33 r : ℂ) * ((chi33 r : ℂ) * gaussSum33 r) := by rw [← mul_assoc, hchi_sq, one_mul]
      _ = (chi33 r : ℂ) * ∑ j ∈ Finset.range 33,
            (chi33 (r * j % 33) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * ((r * j % 33 : ℕ) : ℂ) / 33) := by
          congr 1
          unfold gaussSum33
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hchi_eq : (chi33 r : ℂ) * (chi33 j : ℂ) = (chi33 (r * j % 33) : ℂ) := by
            rw [chi33_mod, chi33_mul, Int.cast_mul]
          have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / 33) =
              Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) * ((r * j % 33 : ℕ) : ℂ) / 33) := by
            have h1 : 2 * ↑Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / 33 =
                2 * ↑Real.pi * Complex.I * ((r * j : ℕ) : ℂ) / 33 := by push_cast; ring
            have h2 : 2 * ↑Real.pi * Complex.I * (1 : ℂ) * ((r * j % 33 : ℕ) : ℂ) / 33 =
                2 * ↑Real.pi * Complex.I * ((r * j % 33 : ℕ) : ℂ) / 33 := by ring
            rw [h1, h2]
            exact cexp_33_periodic (r * j) (r * j % 33) (by rw [Nat.mod_mod])
          rw [← mul_assoc, hchi_eq, hexp_eq]
      _ = (chi33 r : ℂ) * gaussSum33 1 := by
          congr 1
          unfold gaussSum33
          refine Finset.sum_bij (fun j _ => r * j % 33) ?_ ?_ ?_ ?_
          · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))
          · intro j₁ hj₁ j₂ hj₂ heq
            simp only [Finset.mem_range] at hj₁ hj₂
            have h33 : (33 : ℤ) ∣ (r : ℤ) * ((j₁ : ℤ) - (j₂ : ℤ)) := by
              have : ((r * j₁ : ℕ) : ℤ) % 33 = ((r * j₂ : ℕ) : ℤ) % 33 := by exact_mod_cast heq
              have hd : (33 : ℤ) ∣ ((r * j₁ : ℕ) : ℤ) - ((r * j₂ : ℕ) : ℤ) := by omega
              simpa [mul_sub] using hd
            have hcopZ : IsCoprime (r : ℤ) (33 : ℤ) := by exact_mod_cast hcop.isCoprime
            have hd2 : (33 : ℤ) ∣ (j₁ : ℤ) - (j₂ : ℤ) := hcopZ.symm.dvd_of_dvd_mul_left h33
            omega
          · intro b hb
            simp only [Finset.mem_range] at hb
            have hbez : (1 : ℤ) = (r : ℤ) * Nat.gcdA r 33 + 33 * Nat.gcdB r 33 := by
              have := Nat.gcd_eq_gcd_ab r 33; rw [hcop.gcd_eq_one] at this; simpa using this
            let j0 : ℤ := (Nat.gcdA r 33 * (b : ℤ)) % 33
            have hj0_nn : 0 ≤ j0 := Int.emod_nonneg _ (by norm_num)
            have hj0_lt : j0 < 33 := Int.emod_lt_of_pos _ (by norm_num)
            refine ⟨j0.toNat, Finset.mem_range.mpr (by omega), ?_⟩
            zify
            rw [Int.toNat_of_nonneg hj0_nn]
            have hcongr : (r : ℤ) * j0 ≡ (b : ℤ) [ZMOD 33] := by
              calc (r : ℤ) * j0 ≡ (r : ℤ) * (Nat.gcdA r 33 * (b : ℤ)) [ZMOD 33] :=
                    Int.ModEq.mul_left _ (Int.mod_modEq _ _)
                _ = ((r : ℤ) * Nat.gcdA r 33) * (b : ℤ) := by ring
                _ = (1 - 33 * Nat.gcdB r 33) * (b : ℤ) := by
                    rw [show (r : ℤ) * Nat.gcdA r 33 = 1 - 33 * Nat.gcdB r 33 by linarith]
                _ ≡ (b : ℤ) [ZMOD 33] := by
                    rw [Int.modEq_iff_dvd]; exact ⟨Nat.gcdB r 33 * (b : ℤ), by ring⟩
            have hmod_eq : ((r : ℤ) * j0) % 33 = (b : ℤ) % 33 := hcongr
            have hb_mod : (b : ℤ) % 33 = (b : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
            rw [hb_mod] at hmod_eq
            exact hmod_eq
          · intro _ _; simp
  · have hdiv : 3 ∣ r ∨ 11 ∣ r := by
      have hg : Nat.gcd r 33 ≠ 1 := hcop
      have hdvd33 : Nat.gcd r 33 ∣ 33 := Nat.gcd_dvd_right r 33
      have hle : Nat.gcd r 33 ≤ 33 := Nat.le_of_dvd (by norm_num) hdvd33
      have hdivr : Nat.gcd r 33 ∣ r := Nat.gcd_dvd_left r 33
      interval_cases h : Nat.gcd r 33 <;> try contradiction
      · left; exact dvd_trans (by norm_num : 3 ∣ 3) (h ▸ hdivr)
      · right; exact dvd_trans (by norm_num : 11 ∣ 11) (h ▸ hdivr)
      · left; exact dvd_trans (by norm_num : 3 ∣ 33) (h ▸ hdivr)
    have hchi0 : chi33 r = 0 := by
      rcases hdiv with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · simp [chi33, chiNeg3]
      · simp [chi33, chiNeg11]
    rw [hchi0, Int.cast_zero, zero_mul]
    unfold gaussSum33
    rcases hdiv with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · -- Group `j = j0 + 11 * t` (`j0 < 11`, `t < 3`): `cexp` is independent of `t`, `∑_t chi33 = 0`.
      have hbij : ∑ j ∈ Finset.range 33,
          (chi33 j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (3 * q : ℕ) * j / 33) =
          ∑ p ∈ Finset.range 11 ×ˢ Finset.range 3,
            (chi33 (p.1 + 11 * p.2) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (3 * q : ℕ) * (p.1 + 11 * p.2 : ℕ) / 33) := by
        symm
        refine Finset.sum_bij (fun p _ => p.1 + 11 * p.2) ?_ ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
          exact Prod.ext (by omega) (by omega)
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨(j % 11, j / 11), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij, Finset.sum_product]
      refine Finset.sum_eq_zero fun j0 hj0 => ?_
      have hindep : ∀ t ∈ Finset.range 3,
          Complex.exp (2 * Real.pi * Complex.I * ((3 * q : ℕ) : ℂ) * ((j0 + 11 * t : ℕ) : ℂ) / 33) =
            Complex.exp (2 * Real.pi * Complex.I * ((3 * q : ℕ) : ℂ) * (j0 : ℂ) / 33) := by
        intro t _
        have h1 : 2 * ↑Real.pi * Complex.I * ((3 * q : ℕ) : ℂ) * ((j0 + 11 * t : ℕ) : ℂ) / 33 =
            2 * ↑Real.pi * Complex.I * ((3 * q * (j0 + 11 * t) : ℕ) : ℂ) / 33 := by push_cast; ring
        have h2 : 2 * ↑Real.pi * Complex.I * ((3 * q : ℕ) : ℂ) * (j0 : ℂ) / 33 =
            2 * ↑Real.pi * Complex.I * ((3 * q * j0 : ℕ) : ℂ) / 33 := by push_cast; ring
        rw [h1, h2]
        exact cexp_33_periodic (3 * q * (j0 + 11 * t)) (3 * q * j0) (by
          have : 3 * q * (j0 + 11 * t) = 3 * q * j0 + 33 * (q * t) := by ring
          rw [this, Nat.add_mul_mod_self_left])
      rw [Finset.sum_congr rfl fun t ht => by rw [hindep t ht], ← Finset.sum_mul]
      have hzero : ∑ t ∈ Finset.range 3, (chi33 (j0 + 11 * t) : ℂ) = 0 := by
        have hZ : ∑ t ∈ Finset.range 3, chi33 (j0 + 11 * t) = 0 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          simp only [chi33, ← chiNeg11_mod (j0 + 11 * 0), ← chiNeg11_mod (j0 + 11 * 1),
            ← chiNeg11_mod (j0 + 11 * 2)]
          have hm1 : (j0 + 11 * 0) % 11 = j0 % 11 := by omega
          have hm2 : (j0 + 11 * 1) % 11 = j0 % 11 := by omega
          have hm3 : (j0 + 11 * 2) % 11 = j0 % 11 := by omega
          rw [hm1, hm2, hm3]
          have hsum3 : chiNeg3 (j0 + 11 * 0) + chiNeg3 (j0 + 11 * 1) + chiNeg3 (j0 + 11 * 2) = 0 := by
            rw [← chiNeg3_mod (j0 + 11 * 0), ← chiNeg3_mod (j0 + 11 * 1), ← chiNeg3_mod (j0 + 11 * 2)]
            have hlt := Nat.mod_lt j0 (by norm_num : 0 < 3)
            have : j0 % 3 = 0 ∨ j0 % 3 = 1 ∨ j0 % 3 = 2 := by omega
            rcases this with h | h | h
            · have a0 : (j0 + 11 * 0) % 3 = 0 := by omega
              have a1 : (j0 + 11 * 1) % 3 = 2 := by omega
              have a2 : (j0 + 11 * 2) % 3 = 1 := by omega
              rw [a0, a1, a2]; decide
            · have a0 : (j0 + 11 * 0) % 3 = 1 := by omega
              have a1 : (j0 + 11 * 1) % 3 = 0 := by omega
              have a2 : (j0 + 11 * 2) % 3 = 2 := by omega
              rw [a0, a1, a2]; decide
            · have a0 : (j0 + 11 * 0) % 3 = 2 := by omega
              have a1 : (j0 + 11 * 1) % 3 = 1 := by omega
              have a2 : (j0 + 11 * 2) % 3 = 0 := by omega
              rw [a0, a1, a2]; decide
          have hfac : chiNeg3 (j0 + 11 * 0) * chiNeg11 (j0 % 11) +
              chiNeg3 (j0 + 11 * 1) * chiNeg11 (j0 % 11) +
              chiNeg3 (j0 + 11 * 2) * chiNeg11 (j0 % 11) =
              (chiNeg3 (j0 + 11 * 0) + chiNeg3 (j0 + 11 * 1) + chiNeg3 (j0 + 11 * 2)) *
                chiNeg11 (j0 % 11) := by ring
          rw [hfac, hsum3, zero_mul]
        exact_mod_cast hZ
      rw [hzero, zero_mul]
    · -- Group `j = j0 + 3 * t` (`j0 < 3`, `t < 11`): `cexp` is independent of `t`, `∑_t chi33 = 0`.
      have hbij : ∑ j ∈ Finset.range 33,
          (chi33 j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (11 * q : ℕ) * j / 33) =
          ∑ p ∈ Finset.range 3 ×ˢ Finset.range 11,
            (chi33 (p.1 + 3 * p.2) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (11 * q : ℕ) * (p.1 + 3 * p.2 : ℕ) / 33) := by
        symm
        refine Finset.sum_bij (fun p _ => p.1 + 3 * p.2) ?_ ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
          exact Prod.ext (by omega) (by omega)
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨(j % 3, j / 3), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij, Finset.sum_product]
      refine Finset.sum_eq_zero fun j0 hj0 => ?_
      have hindep : ∀ t ∈ Finset.range 11,
          Complex.exp (2 * Real.pi * Complex.I * ((11 * q : ℕ) : ℂ) * ((j0 + 3 * t : ℕ) : ℂ) / 33) =
            Complex.exp (2 * Real.pi * Complex.I * ((11 * q : ℕ) : ℂ) * (j0 : ℂ) / 33) := by
        intro t _
        have h1 : 2 * ↑Real.pi * Complex.I * ((11 * q : ℕ) : ℂ) * ((j0 + 3 * t : ℕ) : ℂ) / 33 =
            2 * ↑Real.pi * Complex.I * ((11 * q * (j0 + 3 * t) : ℕ) : ℂ) / 33 := by push_cast; ring
        have h2 : 2 * ↑Real.pi * Complex.I * ((11 * q : ℕ) : ℂ) * (j0 : ℂ) / 33 =
            2 * ↑Real.pi * Complex.I * ((11 * q * j0 : ℕ) : ℂ) / 33 := by push_cast; ring
        rw [h1, h2]
        exact cexp_33_periodic (11 * q * (j0 + 3 * t)) (11 * q * j0) (by
          have : 11 * q * (j0 + 3 * t) = 11 * q * j0 + 33 * (q * t) := by ring
          rw [this, Nat.add_mul_mod_self_left])
      rw [Finset.sum_congr rfl fun t ht => by rw [hindep t ht], ← Finset.sum_mul]
      have hzero : ∑ t ∈ Finset.range 11, (chi33 (j0 + 3 * t) : ℂ) = 0 := by
        have hZ : ∑ t ∈ Finset.range 11, chi33 (j0 + 3 * t) = 0 := by
          simp only [Finset.mem_range] at hj0
          interval_cases j0 <;> decide
        exact_mod_cast hZ
      rw [hzero, zero_mul]

private lemma gaussSum33_one_real :
    gaussSum33 1 = ((∑ j ∈ Finset.Ico 1 33, (chi33 j : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / 33) : ℝ) : ℂ) := by
  have h0 : chi33 0 = 0 := by decide
  have hpair : ∀ j ∈ Finset.Ico 1 33, chi33 (33 - j) = chi33 j := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hj2⟩
    interval_cases j <;> decide
  have hsum_Ico : gaussSum33 1 =
      ∑ j ∈ Finset.Ico 1 33, (chi33 j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 33) := by
    unfold gaussSum33
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 33)]
    simp [h0]
  have hrev : gaussSum33 1 =
      ∑ j ∈ Finset.Ico 1 33, (chi33 j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / 33)) := by
    rw [hsum_Ico]
    refine Finset.sum_bij (fun j _ => 33 - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj
      exact ⟨33 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [hpair j hj]
      congr 1
      have hle : j ≤ 33 := by simp only [Finset.mem_Ico] at hj; omega
      have hcast : ((33 - j : ℕ) : ℂ) = 33 - (j : ℂ) := Nat.cast_sub hle
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨1, ?_⟩
      rw [hcast]; ring
  have h2 : 2 * gaussSum33 1 =
      2 * ((∑ j ∈ Finset.Ico 1 33, (chi33 j : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / 33) : ℝ) : ℂ) := by
    calc 2 * gaussSum33 1
        = gaussSum33 1 + gaussSum33 1 := by ring
      _ = (∑ j ∈ Finset.Ico 1 33, (chi33 j : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 33)) +
          (∑ j ∈ Finset.Ico 1 33, (chi33 j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / 33))) := by
            rw [← hsum_Ico, ← hrev]
      _ = ∑ j ∈ Finset.Ico 1 33, (chi33 j : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 33) +
             Complex.exp (-(2 * Real.pi * Complex.I * (j : ℂ) / 33))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = 2 * ((∑ j ∈ Finset.Ico 1 33, (chi33 j : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / 33) : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_cos, Complex.cos]
            have harg1 : (↑(2 * Real.pi * (j : ℝ) / 33) : ℂ) * Complex.I =
                2 * Real.pi * Complex.I * (j : ℂ) / 33 := by push_cast; ring
            have harg2 : -(↑(2 * Real.pi * (j : ℝ) / 33) : ℂ) * Complex.I =
                -(2 * Real.pi * Complex.I * (j : ℂ) / 33) := by push_cast; ring
            rw [harg1, harg2]
            ring
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2

private lemma gaussSum33_one_sq :
    (∑ j ∈ Finset.Ico 1 33, (chi33 j : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / 33)) ^ 2 = 33 := by
  set G : ℝ := ∑ j ∈ Finset.Ico 1 33, (chi33 j : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / 33)
  have hG : gaussSum33 1 = (G : ℂ) := gaussSum33_one_real
  have hsum_chi2 : ∑ n ∈ Finset.range 33, (chi33 n : ℂ) ^ 2 = 20 := by
    have : ∑ n ∈ Finset.range 33, chi33 n ^ 2 = 20 := by decide
    exact_mod_cast this
  have hLHS : ∑ n ∈ Finset.range 33, gaussSum33 n * starRingEnd ℂ (gaussSum33 n) =
      20 * (G : ℂ) ^ 2 := by
    have hterm : ∀ n ∈ Finset.range 33,
        gaussSum33 n * starRingEnd ℂ (gaussSum33 n) = (chi33 n : ℂ) ^ 2 * (G : ℂ) ^ 2 := by
      intro n _
      rw [gaussSum33_eq_chi33_mul n, hG, map_mul, Complex.conj_ofReal, map_intCast]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_chi2]
  have hRHS : ∑ n ∈ Finset.range 33, gaussSum33 n * starRingEnd ℂ (gaussSum33 n) = 33 * 20 := by
    have hconj : ∀ n : ℕ, starRingEnd ℂ (gaussSum33 n) =
        ∑ k ∈ Finset.range 33, (chi33 k : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (k : ℂ) / 33)) := by
      intro n
      unfold gaussSum33
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_intCast, ← Complex.exp_conj]
      congr 2
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    have hexpand : ∑ n ∈ Finset.range 33, gaussSum33 n * starRingEnd ℂ (gaussSum33 n) =
        ∑ j ∈ Finset.range 33, ∑ k ∈ Finset.range 33, (chi33 j : ℂ) * (chi33 k : ℂ) *
          ∑ n ∈ Finset.range 33,
            (Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) / 33)) ^ n := by
      calc ∑ n ∈ Finset.range 33, gaussSum33 n * starRingEnd ℂ (gaussSum33 n)
          = ∑ n ∈ Finset.range 33, ∑ j ∈ Finset.range 33, ∑ k ∈ Finset.range 33,
              (chi33 j : ℂ) * (chi33 k : ℂ) *
                (Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) / 33)) ^ n := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [hconj n]
              unfold gaussSum33
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Complex.exp_nat_mul]
              have hmul : Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑j / 33) *
                  Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑n * ↑k / 33)) =
                  Complex.exp ((n : ℂ) * (2 * ↑Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) / 33)) := by
                rw [← Complex.exp_add]; congr 1; ring
              calc (chi33 j : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑j / 33) *
                    ((chi33 k : ℂ) * Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑n * ↑k / 33)))
                  = (chi33 j : ℂ) * (chi33 k : ℂ) *
                    (Complex.exp (2 * ↑Real.pi * Complex.I * ↑n * ↑j / 33) *
                     Complex.exp (-(2 * ↑Real.pi * Complex.I * ↑n * ↑k / 33))) := by ring
                _ = _ := by rw [hmul]
        _ = ∑ j ∈ Finset.range 33, ∑ n ∈ Finset.range 33, ∑ k ∈ Finset.range 33,
              (chi33 j : ℂ) * (chi33 k : ℂ) *
                (Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) / 33)) ^ n :=
              Finset.sum_comm
        _ = ∑ j ∈ Finset.range 33, ∑ k ∈ Finset.range 33, ∑ n ∈ Finset.range 33,
              (chi33 j : ℂ) * (chi33 k : ℂ) *
                (Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) / 33)) ^ n := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
    rw [hexpand]
    have horth : ∀ j ∈ Finset.range 33, ∀ k ∈ Finset.range 33,
        ∑ n ∈ Finset.range 33,
          (Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) / 33)) ^ n =
        if j = k then (33 : ℂ) else 0 := by
      intro j hj k hk
      simp only [Finset.mem_range] at hj hk
      split_ifs with hjk
      · subst hjk; simp
      · set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) / 33)
        have hζ1 : ζ ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          rcases h1 with ⟨m, hm⟩
          have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hdiv : ((j : ℂ) - (k : ℂ)) / 33 = (m : ℂ) := by
            apply mul_left_cancel₀ hpi
            calc 2 * ↑Real.pi * Complex.I * (((j : ℂ) - (k : ℂ)) / 33)
                = 2 * ↑Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) / 33 := by ring
              _ = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := hm
              _ = 2 * ↑Real.pi * Complex.I * (m : ℂ) := by ring
          have hZ : (j : ℤ) - (k : ℤ) = 33 * m := by
            have hC : (j : ℂ) - (k : ℂ) = 33 * (m : ℂ) := by linear_combination 33 * hdiv
            exact_mod_cast hC
          omega
        have hζ33 : ζ ^ 33 = 1 := by
          dsimp [ζ]
          rw [← Complex.exp_nat_mul]
          rw [Complex.exp_eq_one_iff]
          refine ⟨(j : ℤ) - (k : ℤ), ?_⟩
          push_cast; ring
        rw [geom_sum_eq hζ1, hζ33, sub_self, zero_div]
    have hdiag : ∑ j ∈ Finset.range 33, ∑ k ∈ Finset.range 33, (chi33 j : ℂ) * (chi33 k : ℂ) *
        (if j = k then (33 : ℂ) else 0) = 33 * 20 := by
      calc ∑ j ∈ Finset.range 33, ∑ k ∈ Finset.range 33, (chi33 j : ℂ) * (chi33 k : ℂ) *
            (if j = k then (33 : ℂ) else 0)
          = ∑ j ∈ Finset.range 33, 33 * (chi33 j : ℂ) ^ 2 := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.sum_eq_single j]
              · simp; ring
              · intro k _ hkj; simp [Ne.symm hkj]
              · intro h; exact absurd hj h
        _ = 33 * ∑ j ∈ Finset.range 33, (chi33 j : ℂ) ^ 2 := by rw [Finset.mul_sum]
        _ = 33 * 20 := by rw [hsum_chi2]
    rw [← hdiag]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
    rw [horth j hj k hk]
  have hC : (G : ℂ) ^ 2 = 33 := by
    have h20 : 20 * (G : ℂ) ^ 2 = 33 * 20 := hLHS.symm.trans hRHS
    linear_combination h20 / 20
  exact_mod_cast hC

private lemma gaussSum33_cos_eq (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 33, (chi33 j : ℝ) * Real.cos (2 * Real.pi * (n : ℝ) * ((j : ℝ) / 33)) =
      (chi33 n : ℝ) * ∑ j ∈ Finset.Ico 1 33, (chi33 j : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / 33) := by
  have h0 : chi33 0 = 0 := by decide
  have hre := congrArg Complex.re (gaussSum33_eq_chi33_mul n)
  rw [gaussSum33_one_real] at hre
  have hL : (gaussSum33 n).re =
      ∑ j ∈ Finset.Ico 1 33, (chi33 j : ℝ) * Real.cos (2 * Real.pi * (n : ℝ) * ((j : ℝ) / 33)) := by
    unfold gaussSum33
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 33)]
    simp only [h0, Int.cast_zero, zero_mul, zero_add, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_intCast, Complex.re_ofReal_mul]
    congr 1
    have harg : 2 * ↑Real.pi * Complex.I * (n : ℂ) * (j : ℂ) / 33 =
        ((2 * Real.pi * (n : ℝ) * ((j : ℝ) / 33) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [hL, ← Complex.ofReal_intCast, Complex.re_ofReal_mul, Complex.ofReal_re] at hre
  exact hre

lemma L33_pos : 0 < L33 := by
  have hsum : HasSum (fun k : ℕ => (chi33 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) L33 :=
    summable_chi33_div_sq.hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, div_one] at hshift
  have hchi1 : (chi33 1 : ℝ) = 1 := by norm_num [chi33, chiNeg3, chiNeg11]
  rw [hchi1] at hshift
  have htail_sum := (hasSum_nat_add_iff' 1).mpr hasSum_one_div_sq_nat
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, div_one] at htail_sum
  have hneg : HasSum (fun k : ℕ => -(1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2)) (-(Real.pi ^ 2 / 6 - 1)) := by
    simpa using htail_sum.neg
  have hle : ∀ k : ℕ, -(1 / (((k + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
      (chi33 (k + 1 + 1) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
    intro k
    have hpos : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
    have hge : (-1 : ℝ) ≤ (chi33 (k + 1 + 1) : ℝ) := neg_le_of_abs_le (chi33_abs_le_one _)
    rw [← neg_div]
    exact div_le_div_of_nonneg_right hge hpos.le
  have hbound : -(Real.pi ^ 2 / 6 - 1) ≤ L33 - 1 := hasSum_le hle hneg (by simpa using hshift)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  nlinarith

theorem L33_eq : L33 = 8 * Real.pi ^ 2 / (11 * Real.sqrt 33) := by
  set G : ℝ := ∑ j ∈ Finset.Ico 1 33, (chi33 j : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / 33)
  have hbernoulli : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * x))
        (Real.pi ^ 2 * (x ^ 2 - x + 1 / 6)) := by
    intro x hx
    have h0 := hasSum_one_div_nat_pow_mul_cos (k := 1) (by norm_num) hx
    rw [← hasSum_nat_add_iff' 1] at h0
    have hB2 : Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)) =
        x ^ 2 - x + 1 / 6 := by
      rw [Polynomial.bernoulli_def 2]
      simp [Finset.sum_range_succ, bernoulli_zero, bernoulli_one, bernoulli_two,
        Polynomial.eval_add, Polynomial.eval_monomial]
      ring
    have hsimp : (-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ↑(2 * 1).factorial *
        Polynomial.eval x (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))) -
        ∑ i ∈ Finset.range 1, 1 / (i : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * (i : ℝ) * x) =
        Real.pi ^ 2 * (x ^ 2 - x + 1 / 6) := by
      simp only [mul_one, Finset.sum_range_one, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0),
        div_zero, zero_mul, sub_zero, Nat.factorial_two, Nat.cast_ofNat]
      rw [hB2]; ring
    rw [hsimp] at h0
    refine h0.congr_fun fun k => ?_
    push_cast; ring
  have hsum_j : HasSum
      (fun k : ℕ => ∑ j ∈ Finset.Ico 1 33,
        (chi33 j : ℝ) * (1 / ((k : ℝ) + 1) ^ 2 * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * ((j : ℝ) / 33))))
      (∑ j ∈ Finset.Ico 1 33,
        (chi33 j : ℝ) * (Real.pi ^ 2 * (((j : ℝ) / 33) ^ 2 - ((j : ℝ) / 33) + 1 / 6))) := by
    refine hasSum_sum fun j hj => ?_
    simp only [Finset.mem_Ico] at hj
    have hx : ((j : ℝ) / 33) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_le_one (by norm_num)]; exact_mod_cast (by omega : j ≤ 33)⟩
    exact (hbernoulli ((j : ℝ) / 33) hx).mul_left (chi33 j : ℝ)
  have hRHS_val : ∑ j ∈ Finset.Ico 1 33,
      (chi33 j : ℝ) * (Real.pi ^ 2 * (((j : ℝ) / 33) ^ 2 - ((j : ℝ) / 33) + 1 / 6)) =
      8 / 11 * Real.pi ^ 2 := by
    have hnum : ∑ j ∈ Finset.Ico 1 33, chi33 j * (6 * (j : ℤ) ^ 2 - 6 * 33 * (j : ℤ) + 33 ^ 2) = 4752 := by
      decide
    have hnumR : ∑ j ∈ Finset.Ico 1 33,
        (chi33 j : ℝ) * (6 * (j : ℝ) ^ 2 - 6 * 33 * (j : ℝ) + 33 ^ 2) = 4752 := by
      exact_mod_cast hnum
    calc ∑ j ∈ Finset.Ico 1 33,
          (chi33 j : ℝ) * (Real.pi ^ 2 * (((j : ℝ) / 33) ^ 2 - ((j : ℝ) / 33) + 1 / 6))
        = (Real.pi ^ 2 / (6 * 33 ^ 2)) *
          ∑ j ∈ Finset.Ico 1 33,
            (chi33 j : ℝ) * (6 * (j : ℝ) ^ 2 - 6 * 33 * (j : ℝ) + 33 ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (Real.pi ^ 2 / (6 * 33 ^ 2)) * 4752 := by rw [hnumR]
      _ = 8 / 11 * Real.pi ^ 2 := by ring
  have hLHS_eq : HasSum (fun k : ℕ => ((chi33 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) * G)
      (8 / 11 * Real.pi ^ 2) := by
    rw [hRHS_val] at hsum_j
    refine hsum_j.congr_fun fun k => ?_
    symm
    have hcos := gaussSum33_cos_eq (k + 1)
    push_cast at hcos
    calc ∑ j ∈ Finset.Ico 1 33,
          (chi33 j : ℝ) * (1 / ((k : ℝ) + 1) ^ 2 * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * ((j : ℝ) / 33)))
        = (1 / ((k : ℝ) + 1) ^ 2) *
          ∑ j ∈ Finset.Ico 1 33, (chi33 j : ℝ) * Real.cos (2 * Real.pi * ((k : ℝ) + 1) * ((j : ℝ) / 33)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = (1 / ((k : ℝ) + 1) ^ 2) * ((chi33 (k + 1) : ℝ) * G) := by rw [hcos]
      _ = ((chi33 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) * G := by ring
  have hprod : L33 * G = 8 / 11 * Real.pi ^ 2 :=
    (summable_chi33_div_sq.hasSum.mul_right G).unique hLHS_eq
  have hG_sq : G ^ 2 = 33 := gaussSum33_one_sq
  have hG_pos : 0 < G := by
    have hpos : 0 < L33 * G := by rw [hprod]; positivity
    nlinarith [L33_pos]
  have hG_eq : G = Real.sqrt 33 := by
    rw [← Real.sqrt_sq hG_pos.le, hG_sq]
  rw [hG_eq] at hprod
  have hsqne : Real.sqrt 33 ≠ 0 := by positivity
  field_simp [hsqne]
  linarith

/-! ## Section 4: Epstein zeta function and exact evaluations at `y = √11 / 2` and `y = √11 / 6` -/

def epsteinTerm (y : ℝ) (p : ℤ × ℤ) : ℝ :=
  if p = 0 then 0 else (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y * (p.2 : ℝ)) ^ 2)⁻¹ ^ 2

def epsteinS (y : ℝ) : ℝ := ∑' p : ℤ × ℤ, epsteinTerm y p

lemma epsteinTerm_nonneg (y : ℝ) (p : ℤ × ℤ) : 0 ≤ epsteinTerm y p := by
  unfold epsteinTerm; split_ifs <;> positivity

lemma tsum_fiberwise_eq {α β : Type*} {f : α → ℝ} (hf : Summable f) (g : α → β) :
    Summable (fun b : β => ∑' x : {x : α // g x = b}, f x.1) ∧
    (∑' x : α, f x) = ∑' b : β, ∑' x : {x : α // g x = b}, f x.1 := by
  have hsig : Summable (fun p : (b : β) × {x : α // g x = b} => f p.2.1) :=
    (Equiv.sigmaFiberEquiv g).summable_iff.mpr hf
  exact ⟨hsig.sigma, ((Equiv.sigmaFiberEquiv g).tsum_eq f).symm.trans hsig.tsum_sigma⟩

lemma summable_dirichlet_conv_sq {f g : ℕ → ℝ}
    (hf : Summable (fun k : ℕ => |f (k + 1)| / ((k : ℝ) + 1) ^ 2))
    (hg : Summable (fun k : ℕ => |g (k + 1)| / ((k : ℝ) + 1) ^ 2)) :
    Summable (fun n : ℕ => (∑ d ∈ (n + 1).divisors, f d * g ((n + 1) / d)) / ((n : ℝ) + 1) ^ 2) ∧
    (∑' k : ℕ, f (k + 1) / ((k : ℝ) + 1) ^ 2) * (∑' k : ℕ, g (k + 1) / ((k : ℝ) + 1) ^ 2) =
      ∑' n : ℕ, (∑ d ∈ (n + 1).divisors, f d * g ((n + 1) / d)) / ((n : ℝ) + 1) ^ 2 := by
  have hf' : Summable (fun k : ℕ => f (k + 1) / ((k : ℝ) + 1) ^ 2) :=
    Summable.of_norm (by
      refine hf.congr fun k => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2)])
  have hg' : Summable (fun k : ℕ => g (k + 1) / ((k : ℝ) + 1) ^ 2) :=
    Summable.of_norm (by
      refine hg.congr fun k => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2)])
  have hprod_norm : Summable (fun p : ℕ × ℕ =>
      ‖f (p.1 + 1) / ((p.1 : ℝ) + 1) ^ 2 * (g (p.2 + 1) / ((p.2 : ℝ) + 1) ^ 2)‖) := by
    have hmul := hf.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity)
    refine hmul.congr fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < ((p.1 : ℝ) + 1) ^ 2),
      abs_of_pos (by positivity : (0 : ℝ) < ((p.2 : ℝ) + 1) ^ 2)]
  have hprod : Summable (fun p : ℕ × ℕ =>
      f (p.1 + 1) / ((p.1 : ℝ) + 1) ^ 2 * (g (p.2 + 1) / ((p.2 : ℝ) + 1) ^ 2)) :=
    Summable.of_norm hprod_norm
  have hfiber_eq : ∀ n : ℕ,
      ∑' p : {p : ℕ × ℕ // (p.1 + 1) * (p.2 + 1) - 1 = n},
        (f (p.1.1 + 1) / ((p.1.1 : ℝ) + 1) ^ 2 * (g (p.1.2 + 1) / ((p.1.2 : ℝ) + 1) ^ 2)) =
      (∑ d ∈ (n + 1).divisors, f d * g ((n + 1) / d)) / ((n : ℝ) + 1) ^ 2 := by
    intro n
    let e : {p : ℕ × ℕ // (p.1 + 1) * (p.2 + 1) - 1 = n} ≃ {d : ℕ // d ∈ (n + 1).divisors} :=
      { toFun := fun p => ⟨p.1.1 + 1, Nat.mem_divisors.mpr ⟨⟨p.1.2 + 1, by
          have hpos : 0 < (p.1.1 + 1) * (p.1.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega⟩, Nat.succ_ne_zero n⟩⟩
        invFun := fun d => ⟨(d.1 - 1, (n + 1) / d.1 - 1), by
          have hd := Nat.mem_divisors.mp d.2
          have hdpos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd.1 (Nat.succ_pos n)
          have hqpos : 0 < (n + 1) / d.1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd.1) hdpos
          rw [Nat.sub_add_cancel hdpos, Nat.sub_add_cancel hqpos, Nat.mul_div_cancel' hd.1]; omega⟩
        left_inv := fun p => by
          ext
          · simp
          · have hpos : 0 < (p.1.1 + 1) * (p.1.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            have heq : (p.1.1 + 1) * (p.1.2 + 1) = n + 1 := by omega
            simp [← heq, Nat.mul_div_cancel_left _ (Nat.succ_pos p.1.1)]
        right_inv := fun d => by
          ext
          have hd := Nat.mem_divisors.mp d.2
          exact Nat.sub_add_cancel (Nat.pos_of_dvd_of_pos hd.1 (Nat.succ_pos n)) }
    rw [← Equiv.tsum_eq e.symm, tsum_fintype, Finset.sum_div, ← Finset.sum_coe_sort (n + 1).divisors]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd := Nat.mem_divisors.mp d.2
    have hdpos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd.1 (Nat.succ_pos n)
    have hqpos : 0 < (n + 1) / d.1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hd.1) hdpos
    have h1 : d.1 - 1 + 1 = d.1 := Nat.sub_add_cancel hdpos
    have h2 : (n + 1) / d.1 - 1 + 1 = (n + 1) / d.1 := Nat.sub_add_cancel hqpos
    have hmul : (d.1 : ℝ) * (((n + 1) / d.1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
      exact_mod_cast Nat.mul_div_cancel' hd.1
    dsimp [e]
    have h1R : ((d.1 - 1 : ℕ) : ℝ) + 1 = (d.1 : ℝ) := by exact_mod_cast h1
    have h2R : (((n + 1) / d.1 - 1 : ℕ) : ℝ) + 1 = (((n + 1) / d.1 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [h1, h2, h1R, h2R, ← hmul]
    ring
  have hfib := tsum_fiberwise_eq hprod (fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1) - 1)
  refine ⟨hfib.1.congr hfiber_eq, ?_⟩
  rw [hf'.tsum_mul_tsum hg' hprod, hfib.2]
  exact tsum_congr hfiber_eq

lemma summable_o11_inv_norm_sq :
    Summable (fun x : O11 => if x = 0 then (0 : ℝ) else ((O11.norm x : ℝ) ^ 2)⁻¹) := by
  have hdiv_sum : Summable (fun n : ℕ => ((n + 1).divisors.card : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h1 := (summable_dirichlet_conv_sq (f := fun _ => (1 : ℝ)) (g := fun _ => (1 : ℝ))
      (by simpa using summable_one_div_sq_nat) (by simpa using summable_one_div_sq_nat)).1
    refine h1.congr fun n => by simp
  have hsols_sum : Summable (fun n : ℕ => ((O11.sols (n + 1)).card : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hdiv_sum.mul_left 2)
    have hZ := O11.card_sols_eq (n + 1) (Nat.succ_pos n)
    have hle : O11.h11 (n + 1) ≤ ((n + 1).divisors.card : ℤ) := by
      unfold O11.h11
      calc ∑ d ∈ (n + 1).divisors, chiNeg11 d
          ≤ ∑ _d ∈ (n + 1).divisors, (1 : ℤ) := Finset.sum_le_sum fun d _ => by
            unfold chiNeg11; split_ifs <;> omega
        _ = ((n + 1).divisors.card : ℤ) := by simp
    have hcardR : ((O11.sols (n + 1)).card : ℝ) ≤ 2 * ((n + 1).divisors.card : ℝ) := by
      exact_mod_cast (by linarith : ((O11.sols (n + 1)).card : ℤ) ≤ 2 * ((n + 1).divisors.card : ℤ))
    calc ((O11.sols (n + 1)).card : ℝ) / ((n : ℝ) + 1) ^ 2
        ≤ (2 * ((n + 1).divisors.card : ℝ)) / ((n : ℝ) + 1) ^ 2 :=
          div_le_div_of_nonneg_right hcardR (by positivity)
      _ = 2 * (((n + 1).divisors.card : ℝ) / ((n : ℝ) + 1) ^ 2) := by ring
  refine summable_of_sum_le (c := ∑' n : ℕ, ((O11.sols (n + 1)).card : ℝ) / ((n : ℝ) + 1) ^ 2)
    (fun x => by split_ifs <;> positivity) fun s => ?_
  set N : ℕ := (s.image O11.norm).sup id
  have hsub : s.filter (fun x => x ≠ 0) ⊆ (Finset.range N).biUnion (fun n => O11.sols (n + 1)) := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    rw [Finset.mem_biUnion]
    have hpos : 0 < O11.norm x := by
      have : O11.norm x ≠ 0 := mt (O11.norm_eq_zero_iff x).mp hx.2
      omega
    have hle : O11.norm x ≤ N := Finset.le_sup (f := id) (Finset.mem_image_of_mem O11.norm hx.1)
    refine ⟨O11.norm x - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [O11.mem_sols_iff]; omega
  calc ∑ x ∈ s, (if x = 0 then (0 : ℝ) else ((O11.norm x : ℝ) ^ 2)⁻¹)
      = ∑ x ∈ s.filter (fun x => x ≠ 0), ((O11.norm x : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => by
          by_cases hx : x = 0 <;> simp [hx]
    _ ≤ ∑ x ∈ (Finset.range N).biUnion (fun n => O11.sols (n + 1)), ((O11.norm x : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ n ∈ Finset.range N, ∑ x ∈ O11.sols (n + 1), ((O11.norm x : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_biUnion]
        intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun x hxa hxb => by
          rw [O11.mem_sols_iff] at hxa hxb; omega
    _ = ∑ n ∈ Finset.range N, ((O11.sols (n + 1)).card : ℝ) / ((n : ℝ) + 1) ^ 2 := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hconst : ∀ x ∈ O11.sols (n + 1), ((O11.norm x : ℝ) ^ 2)⁻¹ = (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
          intro x hx
          rw [O11.mem_sols_iff.mp hx]; push_cast; ring
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑' n : ℕ, ((O11.sols (n + 1)).card : ℝ) / ((n : ℝ) + 1) ^ 2 :=
        hsols_sum.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)

lemma summable_epsteinTerm {y : ℝ} (hy : 0 < y) : Summable (epsteinTerm y) := by
  have h1 : 0 < min (1 : ℝ) (4 * y ^ 2 / 11) := lt_min one_pos (by positivity)
  set c : ℝ := min (1 : ℝ) (4 * y ^ 2 / 11)
  have hc_pos : 0 < c := h1
  have hdom : Summable (fun p : ℤ × ℤ =>
      c⁻¹ ^ 2 * (if (⟨p.1, p.2⟩ : O11) = 0 then (0 : ℝ) else ((O11.norm ⟨p.1, p.2⟩ : ℝ) ^ 2)⁻¹)) := by
    let e : ℤ × ℤ ≃ O11 :=
      { toFun := fun p => ⟨p.1, p.2⟩
        invFun := fun x => (x.a, x.b)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (summable_o11_inv_norm_sq.comp_injective e.injective).mul_left (c⁻¹ ^ 2)
  refine Summable.of_nonneg_of_le (epsteinTerm_nonneg y) (fun p => ?_) hdom
  by_cases hp : p = 0
  · subst hp; simp [epsteinTerm]; rfl
  · have hxne : (⟨p.1, p.2⟩ : O11) ≠ 0 := by
      intro h; apply hp; ext
      · exact congrArg O11.a h
      · exact congrArg O11.b h
    simp only [epsteinTerm, if_neg hp, if_neg hxne]
    have hnormR : (O11.norm ⟨p.1, p.2⟩ : ℝ) = ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + 11 / 4 * (p.2 : ℝ) ^ 2 := by
      have hZ : (O11.norm ⟨p.1, p.2⟩ : ℤ) = O11.normZ ⟨p.1, p.2⟩ := O11.coe_norm ⟨p.1, p.2⟩
      have hR : (O11.norm ⟨p.1, p.2⟩ : ℝ) = (O11.normZ ⟨p.1, p.2⟩ : ℝ) := by exact_mod_cast hZ
      rw [hR]; unfold O11.normZ; push_cast; ring
    have hnorm_pos : 0 < (O11.norm ⟨p.1, p.2⟩ : ℝ) := by
      have : O11.norm ⟨p.1, p.2⟩ ≠ 0 := mt (O11.norm_eq_zero_iff _).mp hxne
      exact_mod_cast Nat.pos_of_ne_zero this
    have hge : c * (O11.norm ⟨p.1, p.2⟩ : ℝ) ≤ ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y * (p.2 : ℝ)) ^ 2 := by
      rw [hnormR]
      have hc1 : c ≤ 1 := min_le_left _ _
      have hc2 : c ≤ 4 * y ^ 2 / 11 := min_le_right _ _
      have hA : c * ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 ≤ ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hc1
      have hB : c * (11 / 4 * (p.2 : ℝ) ^ 2) ≤ (y * (p.2 : ℝ)) ^ 2 := by
        have h11 : c * (11 / 4) ≤ y ^ 2 := by linarith
        nlinarith [sq_nonneg (p.2 : ℝ)]
      linarith
    have hinv : (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y * (p.2 : ℝ)) ^ 2)⁻¹ ≤
        (c * (O11.norm ⟨p.1, p.2⟩ : ℝ))⁻¹ :=
      inv_anti₀ (mul_pos hc_pos hnorm_pos) hge
    have hsq : (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y * (p.2 : ℝ)) ^ 2)⁻¹ ^ 2 ≤
        (c * (O11.norm ⟨p.1, p.2⟩ : ℝ))⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    calc (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y * (p.2 : ℝ)) ^ 2)⁻¹ ^ 2
        ≤ (c * (O11.norm ⟨p.1, p.2⟩ : ℝ))⁻¹ ^ 2 := hsq
      _ = c⁻¹ ^ 2 * ((O11.norm ⟨p.1, p.2⟩ : ℝ) ^ 2)⁻¹ := by ring

/-- Group a norm-dependent sum over `O11 \ {0}` by `n = O11.norm x`. -/
lemma tsum_o11_weighted (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) :
    ∑' x : O11, (if x = 0 then (0 : ℝ) else w (O11.norm x) / (O11.norm x : ℝ) ^ 2) =
      2 * ∑' n : ℕ, w (n + 1) * (O11.h11 (n + 1) : ℝ) / ((n : ℝ) + 1) ^ 2 := by
  have hsum : Summable (fun x : O11 => if x = 0 then (0 : ℝ) else w (O11.norm x) / (O11.norm x : ℝ) ^ 2) := by
    refine Summable.of_norm_bounded summable_o11_inv_norm_sq fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    · simp only [if_neg hx, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (sq_nonneg (O11.norm x : ℝ))]
      rw [div_eq_mul_inv]
      simpa using mul_le_mul_of_nonneg_right (hw (O11.norm x)) (by positivity : (0 : ℝ) ≤ ((O11.norm x : ℝ) ^ 2)⁻¹)
  have hfib := tsum_fiberwise_eq hsum O11.norm
  rw [hfib.2, hfib.1.tsum_eq_zero_add]
  have h0 : ∑' x : {x : O11 // O11.norm x = 0},
      (if x.1 = 0 then (0 : ℝ) else w (O11.norm x.1) / (O11.norm x.1 : ℝ) ^ 2) = 0 := by
    have hz : ∀ x : {x : O11 // O11.norm x = 0},
        (if x.1 = 0 then (0 : ℝ) else w (O11.norm x.1) / (O11.norm x.1 : ℝ) ^ 2) = 0 := fun x =>
      if_pos ((O11.norm_eq_zero_iff x.1).mp x.2)
    simp [hz]
  rw [h0, zero_add, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  let e : {x : O11 // O11.norm x = n + 1} ≃ {x : O11 // x ∈ O11.sols (n + 1)} :=
    { toFun := fun x => ⟨x.1, O11.mem_sols_iff.mpr x.2⟩
      invFun := fun x => ⟨x.1, O11.mem_sols_iff.mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.tsum_eq e.symm, tsum_fintype]
  have hterm : ∀ x : {x : O11 // x ∈ O11.sols (n + 1)},
      (if (e.symm x).1 = 0 then (0 : ℝ) else w (O11.norm (e.symm x).1) / (O11.norm (e.symm x).1 : ℝ) ^ 2) =
        w (n + 1) / ((n : ℝ) + 1) ^ 2 := by
    intro x
    have hnx : O11.norm x.1 = n + 1 := O11.mem_sols_iff.mp x.2
    have hne : x.1 ≠ 0 := by intro h; rw [h, O11.norm_zero] at hnx; omega
    change (if x.1 = 0 then (0 : ℝ) else w (O11.norm x.1) / (O11.norm x.1 : ℝ) ^ 2) = _
    rw [if_neg hne, hnx]; push_cast; rfl
  simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
  have hcard : ((O11.sols (n + 1)).card : ℝ) = 2 * (O11.h11 (n + 1) : ℝ) := by
    exact_mod_cast O11.card_sols_eq (n + 1) (Nat.succ_pos n)
  rw [hcard]; ring

lemma tsum_o11_all :
    ∑' x : O11, (if x = 0 then (0 : ℝ) else ((O11.norm x : ℝ) ^ 2)⁻¹) =
      2 * (Real.pi ^ 2 / 6) * LNeg11 := by
  have h1 := tsum_o11_weighted (fun _ => (1 : ℝ)) (fun _ => by norm_num)
  have hL : ∑' x : O11, (if x = 0 then (0 : ℝ) else ((O11.norm x : ℝ) ^ 2)⁻¹) =
      ∑' x : O11, (if x = 0 then (0 : ℝ) else (1 : ℝ) / (O11.norm x : ℝ) ^ 2) := by
    refine tsum_congr fun x => by split_ifs <;> simp
  rw [hL, h1]
  have hconv := (summable_dirichlet_conv_sq
    (f := fun k => (chiNeg11 k : ℝ)) (g := fun _ => (1 : ℝ))
    (by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) summable_one_div_sq_nat
      exact div_le_div_of_nonneg_right (chiNeg11_abs_le_one (k + 1)) (by positivity))
    (by simpa using summable_one_div_sq_nat)).2
  have hsum_h11 : ∀ n : ℕ, (∑ d ∈ (n + 1).divisors, (chiNeg11 d : ℝ) * (1 : ℝ)) = (O11.h11 (n + 1) : ℝ) := by
    intro n; unfold O11.h11; simp
  simp_rw [hsum_h11] at hconv
  have h1_sum : (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 2) = Real.pi ^ 2 / 6 := hasSum_one_div_sq_nat.tsum_eq
  have hchi_sum : (∑' k : ℕ, (chiNeg11 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) = LNeg11 := rfl
  rw [h1_sum, hchi_sum] at hconv
  have htsum : ∑' n : ℕ, (1 : ℝ) * (O11.h11 (n + 1) : ℝ) / ((n : ℝ) + 1) ^ 2 = LNeg11 * (Real.pi ^ 2 / 6) := by
    simpa [one_mul] using hconv.symm
  rw [htsum]; ring

lemma epsteinS_sqrt11_div_two :
    epsteinS (Real.sqrt 11 / 2) = Real.pi ^ 2 / 3 * LNeg11 := by
  let e : ℤ × ℤ ≃ O11 :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.a, x.b)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have heq : epsteinS (Real.sqrt 11 / 2) =
      ∑' x : O11, (if x = 0 then (0 : ℝ) else ((O11.norm x : ℝ) ^ 2)⁻¹) := by
    unfold epsteinS
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun p => ?_
    have h0 : p = 0 ↔ e p = 0 := by
      constructor
      · rintro rfl; rfl
      · intro h; ext
        · exact congrArg O11.a h
        · exact congrArg O11.b h
    by_cases hp : p = 0
    · rw [epsteinTerm, if_pos hp, if_pos (h0.mp hp)]
    · simp only [epsteinTerm, if_neg hp, if_neg (mt h0.mpr hp)]
      have hnormR : (O11.norm (e p) : ℝ) = ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (Real.sqrt 11 / 2 * (p.2 : ℝ)) ^ 2 := by
        have hZ : (O11.norm (e p) : ℤ) = O11.normZ (e p) := O11.coe_norm (e p)
        have hR : (O11.norm (e p) : ℝ) = (O11.normZ (e p) : ℝ) := by exact_mod_cast hZ
        rw [hR]; unfold O11.normZ; dsimp [e]; push_cast
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
        ring
      rw [hnormR, inv_pow]
  rw [heq, tsum_o11_all]; ring

lemma tsum_not_dvd_three {f : ℕ → ℝ} (hf1 : f 3 = 1) (hfmul : ∀ a b, f (a * b) = f a * f b)
    (hsum : Summable (fun k : ℕ => f (k + 1) / ((k : ℝ) + 1) ^ 2)) :
    ∑' k : ℕ, (if 3 ∣ (k + 1) then (0 : ℝ) else f (k + 1) / ((k : ℝ) + 1) ^ 2) =
      8 / 9 * ∑' k : ℕ, f (k + 1) / ((k : ℝ) + 1) ^ 2 := by
  have hsum_dvd : Summable (fun k : ℕ => if 3 ∣ (k + 1) then f (k + 1) / ((k : ℝ) + 1) ^ 2 else 0) :=
    (hsum.indicator {k : ℕ | 3 ∣ (k + 1)}).congr fun k => by
      by_cases h : 3 ∣ (k + 1) <;> simp [Set.indicator, h]
  have hsum_not : Summable (fun k : ℕ => if 3 ∣ (k + 1) then (0 : ℝ) else f (k + 1) / ((k : ℝ) + 1) ^ 2) :=
    (hsum.sub hsum_dvd).congr fun k => by by_cases h : 3 ∣ (k + 1) <;> simp [h]
  have hsplit : (∑' k : ℕ, if 3 ∣ (k + 1) then (0 : ℝ) else f (k + 1) / ((k : ℝ) + 1) ^ 2) +
      (∑' k : ℕ, if 3 ∣ (k + 1) then f (k + 1) / ((k : ℝ) + 1) ^ 2 else 0) =
      ∑' k : ℕ, f (k + 1) / ((k : ℝ) + 1) ^ 2 := by
    rw [← hsum_not.tsum_add hsum_dvd]
    refine tsum_congr fun k => by by_cases h : 3 ∣ (k + 1) <;> simp [h]
  have hdvd_eq : (∑' k : ℕ, if 3 ∣ (k + 1) then f (k + 1) / ((k : ℝ) + 1) ^ 2 else 0) =
      1 / 9 * ∑' k : ℕ, f (k + 1) / ((k : ℝ) + 1) ^ 2 := by
    have htsum_eq : ∑' k : ℕ, (if 3 ∣ (k + 1) then f (k + 1) / ((k : ℝ) + 1) ^ 2 else 0) =
        ∑' m : ℕ, f (3 * (m + 1)) / ((3 * (m + 1) : ℕ) : ℝ) ^ 2 := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun m => 3 * (m.1 + 1) - 1) ?_ ?_ ?_
      · intro m₁ m₂ h; exact Subtype.ext (by dsimp at h; omega)
      · intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        have hd : 3 ∣ (k + 1) := by by_contra h; simp [h] at hk
        rcases hd with ⟨q, hq⟩
        have hqpos : 0 < q := by omega
        have h3q : 3 * (q - 1 + 1) = k + 1 := by omega
        refine ⟨⟨q - 1, ?_⟩, by dsimp; omega⟩
        simp only [Function.mem_support, ne_eq, h3q]
        have hhk := hk
        rw [if_pos ⟨q, hq⟩] at hhk
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        exact hhk
      · intro m
        have h3 : 3 * (m.1 + 1) - 1 + 1 = 3 * (m.1 + 1) := by omega
        have hd : 3 ∣ (3 * (m.1 + 1) - 1 + 1) := by rw [h3]; exact dvd_mul_right 3 _
        simp only [if_pos hd]
        have h3R : ((3 * (m.1 + 1) - 1 : ℕ) : ℝ) + 1 = ((3 * (m.1 + 1) : ℕ) : ℝ) := by exact_mod_cast h3
        rw [h3, h3R]
    rw [htsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [hfmul 3 (m + 1), hf1, one_mul]
    push_cast; field_simp; ring
  linarith

private lemma mod3_sublattice_identities (ra rb : ℕ) (hra : ra < 3) (hrb : rb < 3) :
    ((if rb = 0 then (1 : ℤ) else 0) + (if ra = rb then 1 else 0) =
      (if (ra ^ 2 + ra * rb) % 3 ≠ 0 then 1 else 0) +
        2 * (if ra = 0 ∧ rb = 0 then 1 else 0)) ∧
    ((if rb = 0 then (1 : ℤ) else 0) - (if ra = rb then 1 else 0) =
      chiNeg3 ((ra ^ 2 + ra * rb) % 3)) := by
  interval_cases ra <;> interval_cases rb <;> decide

lemma epsteinS_sqrt11_div_six :
    epsteinS (Real.sqrt 11 / 6) =
      81 * (22 / 27 * (Real.pi ^ 2 / 6) * LNeg11 - LNeg3 * (8 * Real.pi ^ 2 / (11 * Real.sqrt 33))) := by
  let fAll : O11 → ℝ := fun x => if x = 0 then 0 else ((O11.norm x : ℝ) ^ 2)⁻¹
  let fL1 : O11 → ℝ := fun x => if (3 : ℤ) ∣ x.b then fAll x else 0
  let fL2 : O11 → ℝ := fun x => if (3 : ℤ) ∣ (x.a - x.b) then fAll x else 0
  let fNot3 : O11 → ℝ := fun x => if ¬ (3 ∣ O11.norm x) then fAll x else 0
  let fDiv3 : O11 → ℝ := fun x => if (3 : ℤ) ∣ x.a ∧ (3 : ℤ) ∣ x.b then fAll x else 0
  let fChi3 : O11 → ℝ := fun x => (chiNeg3 (O11.norm x) : ℝ) * fAll x
  have hAll_sum : Summable fAll := summable_o11_inv_norm_sq
  have hL1_sum : Summable fL1 :=
    (hAll_sum.indicator {x : O11 | (3 : ℤ) ∣ x.b}).congr fun x => by
      by_cases h : (3 : ℤ) ∣ x.b <;> simp [Set.indicator, fL1, h]
  have hL2_sum : Summable fL2 :=
    (hAll_sum.indicator {x : O11 | (3 : ℤ) ∣ (x.a - x.b)}).congr fun x => by
      by_cases h : (3 : ℤ) ∣ (x.a - x.b) <;> simp [Set.indicator, fL2, h]
  have hNot3_sum : Summable fNot3 :=
    (hAll_sum.indicator {x : O11 | ¬ (3 ∣ O11.norm x)}).congr fun x => by
      by_cases h : ¬ (3 ∣ O11.norm x) <;> simp [Set.indicator, fNot3, h]
  have hDiv3_sum : Summable fDiv3 :=
    (hAll_sum.indicator {x : O11 | (3 : ℤ) ∣ x.a ∧ (3 : ℤ) ∣ x.b}).congr fun x => by
      by_cases h : (3 : ℤ) ∣ x.a ∧ (3 : ℤ) ∣ x.b <;> simp [Set.indicator, fDiv3, h]
  have hChi3_sum : Summable fChi3 := by
    refine Summable.of_norm_bounded hAll_sum fun x => ?_
    dsimp [fChi3, fAll]
    by_cases hx : x = 0
    · simp [hx]
    · simp only [if_neg hx, abs_mul, abs_inv, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (O11.norm x))]
      simpa [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (chiNeg3_abs_le_one (O11.norm x))
        (by positivity : (0 : ℝ) ≤ ((O11.norm x : ℝ) ^ 2)⁻¹)
  have hS_L2 : epsteinS (Real.sqrt 11 / 6) = 81 * ∑' x : O11, fL2 x := by
    unfold epsteinS
    rw [← tsum_mul_left]
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun p => (⟨3 * p.1.1 + 2 * p.1.2, -p.1.2⟩ : O11)) ?_ ?_ ?_
    · intro p₁ p₂ h
      have hb : -p₁.1.2 = -p₂.1.2 := congrArg O11.b h
      have ha : 3 * p₁.1.1 + 2 * p₁.1.2 = 3 * p₂.1.1 + 2 * p₂.1.2 := congrArg O11.a h
      exact Subtype.ext (Prod.ext (by omega) (by omega))
    · intro x hx
      simp only [Function.mem_support, ne_eq] at hx
      have hdvd : (3 : ℤ) ∣ (x.a - x.b) := by by_contra h; simp [fL2, h] at hx
      have hxne : x ≠ 0 := by intro h; subst h; simp [fL2, fAll] at hx
      let n : ℤ := -x.b
      let m : ℤ := (x.a + 2 * x.b) / 3
      have hm_eq : 3 * m = x.a + 2 * x.b := by
        have : (3 : ℤ) ∣ (x.a + 2 * x.b) := by
          rcases hdvd with ⟨k, hk⟩; exact ⟨k + x.b, by linarith⟩
        exact Int.mul_ediv_cancel' this
      have hp_eq : (⟨3 * m + 2 * n, -n⟩ : O11) = x := by apply O11.ext <;> dsimp [m, n] <;> omega
      have hp_ne : (m, n) ≠ 0 := by
        intro h
        have hm0 : m = 0 := congrArg Prod.fst h
        have hn0 : n = 0 := congrArg Prod.snd h
        rw [hm0, hn0] at hp_eq
        exact hxne hp_eq.symm
      refine ⟨⟨(m, n), ?_⟩, hp_eq⟩
      simp only [Function.mem_support, ne_eq, epsteinTerm, if_neg hp_ne]
      have hpos : 0 < ((m : ℝ) + (n : ℝ) / 2) ^ 2 + (Real.sqrt 11 / 6 * (n : ℝ)) ^ 2 := by
        by_cases hn : n = 0
        · have hm : m ≠ 0 := fun h => hp_ne (Prod.ext h hn)
          have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
          rw [hn]; simp; positivity
        · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
          have h2 : 0 < (Real.sqrt 11 / 6 * (n : ℝ)) ^ 2 := by positivity
          linarith [sq_nonneg ((m : ℝ) + (n : ℝ) / 2)]
      positivity
    · intro p
      have hp := p.2
      simp only [Function.mem_support, ne_eq] at hp
      have hp_ne : p.1 ≠ 0 := by intro h; rw [h] at hp; simp [epsteinTerm] at hp
      have hx_ne : (⟨3 * p.1.1 + 2 * p.1.2, -p.1.2⟩ : O11) ≠ 0 := by
        intro h
        have hb : -p.1.2 = 0 := congrArg O11.b h
        have ha : 3 * p.1.1 + 2 * p.1.2 = 0 := congrArg O11.a h
        apply hp_ne; exact show p.1 = (0, 0) from Prod.ext (by omega) (by omega)
      have hdvd : (3 : ℤ) ∣ ((3 * p.1.1 + 2 * p.1.2) - (-p.1.2)) := ⟨p.1.1 + p.1.2, by ring⟩
      simp only [fL2, fAll, if_pos hdvd, if_neg hx_ne, epsteinTerm, if_neg hp_ne]
      have hnormR : (O11.norm ⟨3 * p.1.1 + 2 * p.1.2, -p.1.2⟩ : ℝ) =
          9 * (((p.1.1 : ℝ) + (p.1.2 : ℝ) / 2) ^ 2 + (Real.sqrt 11 / 6 * (p.1.2 : ℝ)) ^ 2) := by
        have hZ : (O11.norm ⟨3 * p.1.1 + 2 * p.1.2, -p.1.2⟩ : ℤ) = O11.normZ ⟨3 * p.1.1 + 2 * p.1.2, -p.1.2⟩ :=
          O11.coe_norm _
        have hR : (O11.norm ⟨3 * p.1.1 + 2 * p.1.2, -p.1.2⟩ : ℝ) = (O11.normZ ⟨3 * p.1.1 + 2 * p.1.2, -p.1.2⟩ : ℝ) := by
          exact_mod_cast hZ
        rw [hR]; unfold O11.normZ; push_cast
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
        ring
      rw [hnormR, mul_pow, mul_inv, inv_pow]; ring
  have hpt_both : ∀ x : O11,
      (fL1 x + fL2 x = fNot3 x + 2 * fDiv3 x) ∧ (fL1 x - fL2 x = fChi3 x) := by
    intro x
    set ra : ℕ := (x.a % 3).toNat
    set rb : ℕ := (x.b % 3).toNat
    have ha_nn : 0 ≤ x.a % 3 := Int.emod_nonneg x.a (by norm_num)
    have hb_nn : 0 ≤ x.b % 3 := Int.emod_nonneg x.b (by norm_num)
    have ha_lt : x.a % 3 < 3 := Int.emod_lt_of_pos x.a (by norm_num)
    have hb_lt : x.b % 3 < 3 := Int.emod_lt_of_pos x.b (by norm_num)
    have hra : ra < 3 := by omega
    have hrb : rb < 3 := by omega
    have hraZ : (ra : ℤ) = x.a % 3 := Int.toNat_of_nonneg ha_nn
    have hrbZ : (rb : ℤ) = x.b % 3 := Int.toNat_of_nonneg hb_nn
    have h_a : (3 : ℤ) ∣ x.a ↔ ra = 0 := by rw [Int.dvd_iff_emod_eq_zero]; omega
    have h_b : (3 : ℤ) ∣ x.b ↔ rb = 0 := by rw [Int.dvd_iff_emod_eq_zero]; omega
    have h_ab : (3 : ℤ) ∣ (x.a - x.b) ↔ ra = rb := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]; omega
    have h_nmod : O11.norm x % 3 = (ra ^ 2 + ra * rb) % 3 := by
      have hZ : (O11.norm x : ℤ) = x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2 := O11.coe_norm x
      have hmodZ : (O11.norm x : ℤ) % 3 = ((ra : ℤ) ^ 2 + (ra : ℤ) * (rb : ℤ)) % 3 := by
        rw [hZ, hraZ, hrbZ]
        have h1 : (x.a ^ 2 + x.a * x.b + 3 * x.b ^ 2) % 3 = (x.a ^ 2 + x.a * x.b) % 3 := by
          rw [Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod]
        rw [h1, Int.add_emod, sq, Int.mul_emod x.a x.a, Int.mul_emod x.a x.b, ← sq, ← Int.add_emod]
      zify
      exact hmodZ
    have h_n3 : ¬ (3 ∣ O11.norm x) ↔ (ra ^ 2 + ra * rb) % 3 ≠ 0 := by
      rw [Nat.dvd_iff_mod_eq_zero, h_nmod]
    have hids := mod3_sublattice_identities ra rb hra hrb
    have h1R : ((if rb = 0 then (1 : ℝ) else 0) + (if ra = rb then 1 else 0)) =
        (if (ra ^ 2 + ra * rb) % 3 ≠ 0 then 1 else 0) + 2 * (if ra = 0 ∧ rb = 0 then 1 else 0) := by
      have := congrArg (Int.cast : ℤ → ℝ) hids.1
      simpa using this
    have h2R : ((if rb = 0 then (1 : ℝ) else 0) - (if ra = rb then 1 else 0)) =
        (chiNeg3 ((ra ^ 2 + ra * rb) % 3) : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) hids.2
      simpa using this
    have hchi_eq : chiNeg3 (O11.norm x) = chiNeg3 ((ra ^ 2 + ra * rb) % 3) := by
      rw [← chiNeg3_mod (O11.norm x), h_nmod]
    simp only [fL1, fL2, fNot3, fDiv3, fChi3, h_a, h_b, h_ab, h_n3, hchi_eq]
    constructor
    · calc (if rb = 0 then fAll x else 0) + (if ra = rb then fAll x else 0)
          = ((if rb = 0 then (1 : ℝ) else 0) + (if ra = rb then 1 else 0)) * fAll x := by
              split_ifs <;> ring
        _ = ((if (ra ^ 2 + ra * rb) % 3 ≠ 0 then (1 : ℝ) else 0) +
              2 * (if ra = 0 ∧ rb = 0 then 1 else 0)) * fAll x := by rw [h1R]
        _ = (if (ra ^ 2 + ra * rb) % 3 ≠ 0 then fAll x else 0) +
              2 * (if ra = 0 ∧ rb = 0 then fAll x else 0) := by split_ifs <;> ring
    · calc (if rb = 0 then fAll x else 0) - (if ra = rb then fAll x else 0)
          = ((if rb = 0 then (1 : ℝ) else 0) - (if ra = rb then 1 else 0)) * fAll x := by
              split_ifs <;> ring
        _ = (chiNeg3 ((ra ^ 2 + ra * rb) % 3) : ℝ) * fAll x := by rw [h2R]
  have hpt_add : ∀ x : O11, fL1 x + fL2 x = fNot3 x + 2 * fDiv3 x := fun x => (hpt_both x).1
  have hpt_sub : ∀ x : O11, fL1 x - fL2 x = fChi3 x := fun x => (hpt_both x).2
  have hDiv3_eq : ∑' x : O11, fDiv3 x = (1 / 81 : ℝ) * (2 * (Real.pi ^ 2 / 6) * LNeg11) := by
    rw [← tsum_o11_all, ← tsum_mul_left]
    have h3_def : (3 : O11) = ⟨3, 0⟩ := rfl
    refine tsum_eq_tsum_of_ne_zero_bij (fun x => (3 : O11) * x.1) ?_ ?_ ?_
    · intro x₁ x₂ h
      have h3ne : (3 : O11) ≠ 0 := by intro h0; have := congrArg O11.a h0; rw [h3_def] at this; norm_num at this
      exact Subtype.ext (mul_left_cancel₀ h3ne h)
    · intro x hx
      simp only [Function.mem_support, ne_eq] at hx
      have h3ab : (3 : ℤ) ∣ x.a ∧ (3 : ℤ) ∣ x.b := by by_contra h; simp [fDiv3, h] at hx
      have hxne : x ≠ 0 := by intro h; subst h; simp [fDiv3, fAll] at hx
      rcases h3ab.1 with ⟨a', ha'⟩
      rcases h3ab.2 with ⟨b', hb'⟩
      have hy_eq : (3 : O11) * ⟨a', b'⟩ = x := by rw [h3_def]; apply O11.ext <;> simp [ha', hb']
      have hy_ne : (⟨a', b'⟩ : O11) ≠ 0 := by intro h; rw [h, mul_zero] at hy_eq; exact hxne hy_eq.symm
      refine ⟨⟨⟨a', b'⟩, ?_⟩, hy_eq⟩
      simp only [Function.mem_support, ne_eq, if_neg hy_ne]
      have hpos : 0 < (O11.norm ⟨a', b'⟩ : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (mt (O11.norm_eq_zero_iff _).mp hy_ne)
      positivity
    · intro x
      have hx := x.2
      simp only [Function.mem_support, ne_eq] at hx
      have hxne : x.1 ≠ 0 := by intro h; rw [h] at hx; simp at hx
      have h3ne : (3 : O11) ≠ 0 := by intro h0; have := congrArg O11.a h0; rw [h3_def] at this; norm_num at this
      have h3xne : (3 : O11) * x.1 ≠ 0 := mul_ne_zero h3ne hxne
      have hdvd : (3 : ℤ) ∣ ((3 : O11) * x.1).a ∧ (3 : ℤ) ∣ ((3 : O11) * x.1).b := by
        rw [h3_def]; simp [dvd_mul_right]
      simp only [fDiv3, fAll, if_pos hdvd, if_neg h3xne, if_neg hxne]
      rw [O11.norm_mul, show O11.norm (3 : O11) = 9 by rw [h3_def]; decide]
      push_cast; ring
  have hNot3_eq : ∑' x : O11, fNot3 x = (64 / 81 : ℝ) * (2 * (Real.pi ^ 2 / 6) * LNeg11) := by
    let w : ℕ → ℝ := fun n => if 3 ∣ n then 0 else 1
    have hw : ∀ n, |w n| ≤ 1 := fun n => by dsimp [w]; split_ifs <;> norm_num
    have h1 := tsum_o11_weighted w hw
    have hL : ∑' x : O11, fNot3 x =
        ∑' x : O11, (if x = 0 then (0 : ℝ) else w (O11.norm x) / (O11.norm x : ℝ) ^ 2) := by
      refine tsum_congr fun x => by dsimp [fNot3, fAll, w]; split_ifs <;> simp
    rw [hL, h1]
    have hconv := (summable_dirichlet_conv_sq
      (f := fun k => if 3 ∣ k then (0 : ℝ) else (chiNeg11 k : ℝ))
      (g := fun k => if 3 ∣ k then (0 : ℝ) else (1 : ℝ))
      (by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) summable_one_div_sq_nat
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        split_ifs <;> [norm_num; exact chiNeg11_abs_le_one (k + 1)])
      (by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) summable_one_div_sq_nat
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        split_ifs <;> norm_num)).2
    have hterm_eq : ∀ n : ℕ,
        (∑ d ∈ (n + 1).divisors,
          (if 3 ∣ d then (0 : ℝ) else (chiNeg11 d : ℝ)) * (if 3 ∣ (n + 1) / d then (0 : ℝ) else 1)) =
        w (n + 1) * (O11.h11 (n + 1) : ℝ) := by
      intro n
      dsimp [w]
      by_cases h3 : 3 ∣ (n + 1)
      · rw [if_pos h3, zero_mul]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hdvd := (Nat.mem_divisors.mp hd).1
        have h3mul : 3 ∣ d * ((n + 1) / d) := by rwa [Nat.mul_div_cancel' hdvd]
        rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3mul with h3d | h3q
        · simp [h3d]
        · simp [h3q]
      · rw [if_neg h3, one_mul]
        unfold O11.h11; rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdvd := (Nat.mem_divisors.mp hd).1
        have h3d : ¬ 3 ∣ d := fun h => h3 (dvd_trans h hdvd)
        have h3q : ¬ 3 ∣ (n + 1) / d := fun h => h3 (dvd_trans h (Nat.div_dvd_of_dvd hdvd))
        simp [h3d, h3q]
    simp_rw [hterm_eq] at hconv
    have hL11_not3 : ∑' k : ℕ, (if 3 ∣ (k + 1) then (0 : ℝ) else (chiNeg11 (k + 1) : ℝ)) / ((k : ℝ) + 1) ^ 2 =
        8 / 9 * LNeg11 := by
      have h0 := tsum_not_dvd_three (f := fun k => (chiNeg11 k : ℝ))
        (by norm_num [chiNeg11]) (fun a b => by exact_mod_cast chiNeg11_mul a b) summable_chiNeg11_div_sq
      refine (tsum_congr fun k => by split_ifs <;> simp).trans h0
    have hZ2_not3 : ∑' k : ℕ, (if 3 ∣ (k + 1) then (0 : ℝ) else (1 : ℝ)) / ((k : ℝ) + 1) ^ 2 =
        8 / 9 * (Real.pi ^ 2 / 6) := by
      have h0 := tsum_not_dvd_three (f := fun _ => (1 : ℝ))
        rfl (fun _ _ => by ring) summable_one_div_sq_nat
      rw [hasSum_one_div_sq_nat.tsum_eq] at h0
      refine (tsum_congr fun k => by split_ifs <;> simp).trans h0
    rw [hL11_not3, hZ2_not3] at hconv
    rw [← hconv]; ring
  have hChi3_eq : ∑' x : O11, fChi3 x = 2 * LNeg3 * L33 := by
    have h1 := tsum_o11_weighted (fun n => (chiNeg3 n : ℝ)) chiNeg3_abs_le_one
    have hL : ∑' x : O11, fChi3 x =
        ∑' x : O11, (if x = 0 then (0 : ℝ) else (chiNeg3 (O11.norm x) : ℝ) / (O11.norm x : ℝ) ^ 2) := by
      refine tsum_congr fun x => by dsimp [fChi3, fAll]; split_ifs <;> ring
    rw [hL, h1]
    have hconv := (summable_dirichlet_conv_sq
      (f := fun k => (chi33 k : ℝ)) (g := fun k => (chiNeg3 k : ℝ))
      (by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) summable_one_div_sq_nat
        exact div_le_div_of_nonneg_right (chi33_abs_le_one (k + 1)) (by positivity))
      (by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) summable_one_div_sq_nat
        exact div_le_div_of_nonneg_right (chiNeg3_abs_le_one (k + 1)) (by positivity))).2
    have hterm_eq : ∀ n : ℕ,
        (∑ d ∈ (n + 1).divisors, (chi33 d : ℝ) * (chiNeg3 ((n + 1) / d) : ℝ)) =
        (chiNeg3 (n + 1) : ℝ) * (O11.h11 (n + 1) : ℝ) := by
      intro n
      unfold O11.h11; rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hmul : chiNeg3 (n + 1) = chiNeg3 d * chiNeg3 ((n + 1) / d) := by
        rw [← chiNeg3_mul, Nat.mul_div_cancel' hdvd]
      have hmulR : (chiNeg3 (n + 1) : ℝ) = (chiNeg3 d : ℝ) * (chiNeg3 ((n + 1) / d) : ℝ) := by
        exact_mod_cast hmul
      rw [hmulR]; simp only [chi33, Int.cast_mul]; ring
    simp_rw [hterm_eq] at hconv
    have hL33_def : (∑' k : ℕ, (chi33 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) = L33 := rfl
    have hL3_def : (∑' k : ℕ, (chiNeg3 (k + 1) : ℝ) / ((k : ℝ) + 1) ^ 2) = LNeg3 := rfl
    rw [hL33_def, hL3_def] at hconv
    rw [← hconv]; ring
  have hsum_add : (∑' x : O11, fL1 x) + (∑' x : O11, fL2 x) =
      (∑' x : O11, fNot3 x) + 2 * (∑' x : O11, fDiv3 x) := by
    rw [← hL1_sum.tsum_add hL2_sum, ← tsum_mul_left, ← hNot3_sum.tsum_add (hDiv3_sum.mul_left 2)]
    exact tsum_congr hpt_add
  have hsum_sub : (∑' x : O11, fL1 x) - (∑' x : O11, fL2 x) = ∑' x : O11, fChi3 x := by
    rw [← hL1_sum.tsum_sub hL2_sum]
    exact tsum_congr hpt_sub
  rw [hS_L2, hNot3_eq, hDiv3_eq] at *
  rw [hChi3_eq, L33_eq] at hsum_sub
  linarith
end

noncomputable section
open scoped BigOperators
open OMA.S_arxiv_2506_01870

/-! ## Section 1: Geometric power-moment sums and `q`-series definitions -/

def qOfY (y : ℝ) : ℝ := -Real.exp (-2 * Real.pi * y)

lemma qOfY_neg {y : ℝ} : qOfY y < 0 := by
  unfold qOfY; linarith [Real.exp_pos (-2 * Real.pi * y)]

lemma abs_qOfY (y : ℝ) : |qOfY y| = Real.exp (-2 * Real.pi * y) := by
  unfold qOfY; rw [abs_neg, abs_of_pos (Real.exp_pos _)]

lemma abs_qOfY_lt_one {y : ℝ} (hy : 0 < y) : |qOfY y| < 1 := by
  rw [abs_qOfY, Real.exp_lt_one_iff]
  have := Real.pi_pos
  nlinarith

lemma hasDerivAt_qOfY (y : ℝ) : HasDerivAt qOfY (-2 * Real.pi * qOfY y) y := by
  have h1 : HasDerivAt (fun t : ℝ => -2 * Real.pi * t) (-2 * Real.pi) y := by
    simpa using (hasDerivAt_id y).const_mul (-2 * Real.pi)
  have h2 := h1.exp.neg
  refine h2.congr_deriv ?_
  unfold qOfY; ring

lemma summable_geom_poly {r : ℝ} (hr : |r| < 1) (k : ℕ) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) ^ k * r ^ m) := by
  have h0 : Summable (fun m : ℕ => (m : ℝ) ^ k * |r| ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_eq_abs] using hr)
  have hshift : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ k * |r| ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr h0
  by_cases hr0 : r = 0
  · subst hr0
    refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
    simp only [Finset.mem_singleton] at hm
    simp [zero_pow hm]
  · have hpos : 0 < |r| := abs_pos.mpr hr0
    have hdiv : Summable (fun m : ℕ => (((m : ℝ) + 1) ^ k * |r| ^ (m + 1)) / |r|) := by
      simpa [Nat.cast_add, Nat.cast_one] using hshift.div_const |r|
    refine Summable.of_norm_bounded hdiv fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1),
      pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hpos.ne']

lemma tsum_geom_shift {f : ℕ → ℝ} {r : ℝ}
    (hf : Summable (fun m : ℕ => f m * r ^ m))
    (hf1 : Summable (fun m : ℕ => f (m + 1) * r ^ m)) :
    (1 - r) * (∑' m : ℕ, f m * r ^ m) = f 0 + r * (∑' m : ℕ, (f (m + 1) - f m) * r ^ m) := by
  have hstep := hf.tsum_eq_zero_add
  have hr_mul : r * (∑' m : ℕ, f (m + 1) * r ^ m) = ∑' m : ℕ, f (m + 1) * r ^ (m + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun m => by rw [pow_succ]; ring
  calc (1 - r) * (∑' m : ℕ, f m * r ^ m)
      = (∑' m : ℕ, f m * r ^ m) - r * (∑' m : ℕ, f m * r ^ m) := by ring
    _ = (f 0 * r ^ 0 + ∑' m : ℕ, f (m + 1) * r ^ (m + 1)) - r * (∑' m : ℕ, f m * r ^ m) := by
        rw [hstep]
    _ = f 0 + r * (∑' m : ℕ, f (m + 1) * r ^ m) - r * (∑' m : ℕ, f m * r ^ m) := by
        rw [pow_zero, mul_one, hr_mul]
    _ = f 0 + r * ((∑' m : ℕ, f (m + 1) * r ^ m) - (∑' m : ℕ, f m * r ^ m)) := by ring
    _ = f 0 + r * (∑' m : ℕ, (f (m + 1) - f m) * r ^ m) := by
        rw [← hf1.tsum_sub hf]
        congr 2; exact tsum_congr fun m => by ring

lemma tsum_m1_geom {r : ℝ} (hr : |r| < 1) :
    ∑' m : ℕ, ((m : ℝ) + 1) * r ^ (m + 1) = r / (1 - r) ^ 2 := by
  have h1r : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  have hS0 : ∑' m : ℕ, (1 : ℝ) * r ^ m = (1 - r)⁻¹ := by
    simpa using (hasSum_geometric_of_abs_lt_one hr).tsum_eq
  have hf : Summable (fun m : ℕ => ((m : ℝ) + 1) * r ^ m) := by simpa using summable_geom_poly hr 1
  have hf1 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) + 1) * r ^ m) := by
    have := (summable_geom_poly hr 1).add (summable_geom_poly hr 0)
    refine this.congr fun m => by push_cast; ring
  have hsh := tsum_geom_shift (f := fun m => (m : ℝ) + 1) hf hf1
  have hdiff : ∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) + 1) - ((m : ℝ) + 1)) * r ^ m = (1 - r)⁻¹ := by
    rw [← hS0]; refine tsum_congr fun m => by push_cast; ring
  rw [hdiff] at hsh
  have hS1 : ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m = ((1 - r) ^ 2)⁻¹ := by
    have h1 : (1 - r) * (∑' m : ℕ, ((m : ℝ) + 1) * r ^ m) = (1 - r)⁻¹ := by
      rw [hsh]; push_cast; field_simp [h1r]; ring
    apply mul_left_cancel₀ h1r
    rw [h1]; field_simp [h1r]
  have hmul : ∑' m : ℕ, ((m : ℝ) + 1) * r ^ (m + 1) = r * ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m := by
    rw [← tsum_mul_left]; refine tsum_congr fun m => by rw [pow_succ]; ring
  rw [hmul, hS1]; field_simp [h1r]

lemma tsum_m1_geom_complex {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' m : ℕ, ((m : ℂ) + 1) * q ^ (m + 1) = q / (1 - q) ^ 2 := by
  have h1q : 1 - q ≠ 0 := by
    intro h
    have : q = 1 := by linear_combination -h
    rw [this, norm_one] at hq
    exact lt_irrefl 1 hq
  have hS0 : Summable (fun m : ℕ => q ^ m) := summable_geometric_of_norm_lt_one hq
  have hS0_val : ∑' m : ℕ, q ^ m = (1 - q)⁻¹ := tsum_geometric_of_norm_lt_one hq
  have hS1 : Summable (fun m : ℕ => ((m : ℂ) + 1) * q ^ m) := by
    have hnorm := summable_geom_poly (r := ‖q‖) (by simpa [abs_of_nonneg (norm_nonneg q)] using hq) 1
    refine Summable.of_norm_bounded hnorm fun m => ?_
    rw [norm_mul, norm_pow, show ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 by
      rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]]
    simp
  have hS1_shift : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℂ) + 1) * q ^ m) := by
    have := hS1.add hS0
    refine this.congr fun m => by push_cast; ring
  have hstep := hS1.tsum_eq_zero_add
  have hqmul : q * (∑' m : ℕ, (((m + 1 : ℕ) : ℂ) + 1) * q ^ m) =
      ∑' m : ℕ, (((m + 1 : ℕ) : ℂ) + 1) * q ^ (m + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun m => by rw [pow_succ]; ring
  have hrel : (1 - q) * (∑' m : ℕ, ((m : ℂ) + 1) * q ^ m) = (1 - q)⁻¹ := by
    calc (1 - q) * (∑' m : ℕ, ((m : ℂ) + 1) * q ^ m)
        = (∑' m : ℕ, ((m : ℂ) + 1) * q ^ m) - q * (∑' m : ℕ, ((m : ℂ) + 1) * q ^ m) := by ring
      _ = (((0 : ℕ) : ℂ) + 1) * q ^ 0 + (∑' m : ℕ, (((m + 1 : ℕ) : ℂ) + 1) * q ^ (m + 1)) -
            q * (∑' m : ℕ, ((m : ℂ) + 1) * q ^ m) := by rw [hstep]
      _ = 1 + q * ((∑' m : ℕ, (((m + 1 : ℕ) : ℂ) + 1) * q ^ m) -
            (∑' m : ℕ, ((m : ℂ) + 1) * q ^ m)) := by rw [← hqmul]; simp; ring
      _ = 1 + q * (∑' m : ℕ, q ^ m) := by
            rw [← hS1_shift.tsum_sub hS1]
            congr 2; exact tsum_congr fun m => by push_cast; ring
      _ = 1 + q * (1 - q)⁻¹ := by rw [hS0_val]
      _ = (1 - q)⁻¹ := by field_simp [h1q]; ring
  have hS1_val : ∑' m : ℕ, ((m : ℂ) + 1) * q ^ m = ((1 - q) ^ 2)⁻¹ := by
    apply mul_left_cancel₀ h1q
    rw [hrel]; field_simp [h1q]
  have hmul : ∑' m : ℕ, ((m : ℂ) + 1) * q ^ (m + 1) = q * ∑' m : ℕ, ((m : ℂ) + 1) * q ^ m := by
    rw [← tsum_mul_left]; refine tsum_congr fun m => by rw [pow_succ]; ring
  rw [hmul, hS1_val]; field_simp [h1q]

lemma tsum_m3_geom {r : ℝ} (hr : |r| < 1) :
    ∑' m : ℕ, ((m : ℝ) + 1) ^ 3 * r ^ (m + 1) = r * (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 := by
  have h1r : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  have hS0 : ∑' m : ℕ, ((m : ℝ) + 1) ^ 0 * r ^ m = (1 - r)⁻¹ := by
    simpa using (hasSum_geometric_of_abs_lt_one hr).tsum_eq
  have hS1 : ∑' m : ℕ, ((m : ℝ) + 1) ^ 1 * r ^ m = ((1 - r) ^ 2)⁻¹ := by
    have h1 := tsum_m1_geom hr
    by_cases hr0 : r = 0
    · subst hr0
      have hts : ∑' m : ℕ, ((m : ℝ) + 1) ^ 1 * (0 : ℝ) ^ m = 1 := by
        rw [tsum_eq_single 0]
        · simp
        · intro m hm; simp [zero_pow hm]
      simpa using hts
    · have hmul : ∑' m : ℕ, ((m : ℝ) + 1) * r ^ (m + 1) = r * ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m := by
        rw [← tsum_mul_left]; refine tsum_congr fun m => by rw [pow_succ]; ring
      rw [hmul] at h1
      have : ∑' m : ℕ, ((m : ℝ) + 1) * r ^ m = ((1 - r) ^ 2)⁻¹ := by
        apply mul_left_cancel₀ hr0; rw [h1]; field_simp [h1r, hr0]
      simpa using this
  have hS2 : ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * r ^ m = (1 + r) / (1 - r) ^ 3 := by
    have hf := summable_geom_poly hr 2
    have hf1 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * r ^ m) := by
      have := ((summable_geom_poly hr 2).add ((summable_geom_poly hr 1).mul_left 2)).add
        (summable_geom_poly hr 0)
      refine this.congr fun m => by push_cast; ring
    have hsh := tsum_geom_shift (f := fun m => ((m : ℝ) + 1) ^ 2) hf hf1
    have hdiff : ∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 - ((m : ℝ) + 1) ^ 2) * r ^ m =
        2 * ((1 - r) ^ 2)⁻¹ + (1 - r)⁻¹ := by
      have h1 := ((summable_geom_poly hr 1).mul_left 2).tsum_add (summable_geom_poly hr 0)
      rw [tsum_mul_left, hS1, hS0] at h1
      rw [← h1]; refine tsum_congr fun m => by push_cast; ring
    rw [hdiff] at hsh
    apply mul_left_cancel₀ h1r
    rw [hsh]; field_simp [h1r]; ring
  have hS3 : ∑' m : ℕ, ((m : ℝ) + 1) ^ 3 * r ^ m = (1 + 4 * r + r ^ 2) / (1 - r) ^ 4 := by
    have hf := summable_geom_poly hr 3
    have hf1 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) + 1) ^ 3 * r ^ m) := by
      have := (((summable_geom_poly hr 3).add ((summable_geom_poly hr 2).mul_left 3)).add
        ((summable_geom_poly hr 1).mul_left 3)).add (summable_geom_poly hr 0)
      refine this.congr fun m => by push_cast; ring
    have hsh := tsum_geom_shift (f := fun m => ((m : ℝ) + 1) ^ 3) hf hf1
    have hdiff : ∑' m : ℕ, ((((m + 1 : ℕ) : ℝ) + 1) ^ 3 - ((m : ℝ) + 1) ^ 3) * r ^ m =
        3 * ((1 + r) / (1 - r) ^ 3) + 3 * ((1 - r) ^ 2)⁻¹ + (1 - r)⁻¹ := by
      have h1 := (((summable_geom_poly hr 2).mul_left 3).add
        ((summable_geom_poly hr 1).mul_left 3)).tsum_add (summable_geom_poly hr 0)
      have h2 := ((summable_geom_poly hr 2).mul_left 3).tsum_add ((summable_geom_poly hr 1).mul_left 3)
      rw [h2, tsum_mul_left, tsum_mul_left, hS2, hS1, hS0] at h1
      rw [← h1]; refine tsum_congr fun m => by push_cast; ring
    rw [hdiff] at hsh
    apply mul_left_cancel₀ h1r
    rw [hsh]; field_simp [h1r]; ring
  have hmul : ∑' m : ℕ, ((m : ℝ) + 1) ^ 3 * r ^ (m + 1) = r * ∑' m : ℕ, ((m : ℝ) + 1) ^ 3 * r ^ m := by
    rw [← tsum_mul_left]; refine tsum_congr fun m => by rw [pow_succ]; ring
  rw [hmul, hS3]; ring

def psiSeries (r : ℝ) : ℝ :=
  ∑' n : ℕ, r ^ (n + 1) / (((n : ℝ) + 1) ^ 3 * (1 - r ^ (n + 1)))

def dpsiSeries (r : ℝ) : ℝ :=
  ∑' n : ℕ, r ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (1 - r ^ (n + 1)) ^ 2)

def d2psiSeries (r : ℝ) : ℝ :=
  ∑' n : ℕ, r ^ (n + 1) * (1 + r ^ (n + 1)) / (((n : ℝ) + 1) * (1 - r ^ (n + 1)) ^ 3)

def d3psiSeries (r : ℝ) : ℝ :=
  ∑' n : ℕ, r ^ (n + 1) * (1 + 4 * r ^ (n + 1) + r ^ (2 * (n + 1))) / (1 - r ^ (n + 1)) ^ 4

def zeta3 : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3

def Psi (y : ℝ) : ℝ :=
  -4 * Real.pi ^ 3 / 3 * y ^ 3 - 10 * zeta3 - 30 * psiSeries (qOfY y) + 10 * psiSeries (qOfY (3 * y))

def dPsi (y : ℝ) : ℝ :=
  -4 * Real.pi ^ 3 * y ^ 2 + 60 * Real.pi * dpsiSeries (qOfY y) - 60 * Real.pi * dpsiSeries (qOfY (3 * y))

def d2Psi (y : ℝ) : ℝ :=
  -8 * Real.pi ^ 3 * y - 120 * Real.pi ^ 2 * d2psiSeries (qOfY y) + 360 * Real.pi ^ 2 * d2psiSeries (qOfY (3 * y))

def d3Psi (y : ℝ) : ℝ :=
  -8 * Real.pi ^ 3 + 240 * Real.pi ^ 3 * d3psiSeries (qOfY y) - 2160 * Real.pi ^ 3 * d3psiSeries (qOfY (3 * y))

def LPsi (y : ℝ) : ℝ := Psi y - y * dPsi y

lemma summable_zeta3 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) summable_one_div_sq_nat
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

lemma summable_psiSeries_of_abs_lt_one {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ => r ^ (n + 1) / (((n : ℝ) + 1) ^ 3 * (1 - r ^ (n + 1)))) := by
  have h1r : 0 < 1 - |r| := by linarith
  have hgeom : Summable (fun n : ℕ => |r| ^ (n + 1) / (1 - |r|)) :=
    ((summable_geometric_of_lt_one (abs_nonneg r) hr).comp_injective Nat.succ_injective).div_const (1 - |r|)
  refine Summable.of_norm_bounded hgeom fun n => ?_
  have hpow_le : |r| ^ (n + 1) ≤ |r| := by
    calc |r| ^ (n + 1) = |r| * |r| ^ n := by rw [pow_succ']
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg r) hr.le) (abs_nonneg r)
      _ = |r| := mul_one _
  have hden_ge : 1 - |r| ≤ |1 - r ^ (n + 1)| := by
    have := abs_sub_abs_le_abs_sub (1 : ℝ) (r ^ (n + 1))
    rw [abs_one, abs_pow] at this; linarith
  have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 3)]
  have hden_prod : 1 - |r| ≤ ((n : ℝ) + 1) ^ 3 * |1 - r ^ (n + 1)| := by nlinarith
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg r) _) h1r hden_prod

lemma summable_dpsiSeries_of_abs_lt_one {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ => r ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (1 - r ^ (n + 1)) ^ 2)) := by
  have h1r : 0 < (1 - |r|) ^ 2 := by nlinarith
  have hgeom : Summable (fun n : ℕ => |r| ^ (n + 1) / (1 - |r|) ^ 2) :=
    ((summable_geometric_of_lt_one (abs_nonneg r) hr).comp_injective Nat.succ_injective).div_const _
  refine Summable.of_norm_bounded hgeom fun n => ?_
  have hpow_le : |r| ^ (n + 1) ≤ |r| := by
    calc |r| ^ (n + 1) = |r| * |r| ^ n := by rw [pow_succ']
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg r) hr.le) (abs_nonneg r)
      _ = |r| := mul_one _
  have hden_ge : 1 - |r| ≤ |1 - r ^ (n + 1)| := by
    have := abs_sub_abs_le_abs_sub (1 : ℝ) (r ^ (n + 1))
    rw [abs_one, abs_pow] at this; linarith
  have hden_sq : (1 - |r|) ^ 2 ≤ (1 - r ^ (n + 1)) ^ 2 := by
    rw [← sq_abs (1 - r ^ (n + 1))]; nlinarith [abs_nonneg (1 - r ^ (n + 1))]
  have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2),
    abs_of_nonneg (sq_nonneg (1 - r ^ (n + 1)))]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg r) _) h1r (by nlinarith)

lemma summable_d2psiSeries_of_abs_lt_one {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ => r ^ (n + 1) * (1 + r ^ (n + 1)) / (((n : ℝ) + 1) * (1 - r ^ (n + 1)) ^ 3)) := by
  have h1r : 0 < (1 - |r|) ^ 3 := pow_pos (by linarith) 3
  have hgeom : Summable (fun n : ℕ => 2 * |r| ^ (n + 1) / (1 - |r|) ^ 3) :=
    (((summable_geometric_of_lt_one (abs_nonneg r) hr).comp_injective Nat.succ_injective).mul_left 2).div_const _
  refine Summable.of_norm_bounded hgeom fun n => ?_
  have hpow_le : |r| ^ (n + 1) ≤ |r| := by
    calc |r| ^ (n + 1) = |r| * |r| ^ n := by rw [pow_succ']
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg r) hr.le) (abs_nonneg r)
      _ = |r| := mul_one _
  have hden_ge : 1 - |r| ≤ |1 - r ^ (n + 1)| := by
    have := abs_sub_abs_le_abs_sub (1 : ℝ) (r ^ (n + 1))
    rw [abs_one, abs_pow] at this; linarith
  have hnum : |1 + r ^ (n + 1)| ≤ 2 := by
    calc |1 + r ^ (n + 1)| ≤ |1| + |r ^ (n + 1)| := abs_add_le _ _
      _ = 1 + |r| ^ (n + 1) := by rw [abs_one, abs_pow]
      _ ≤ 2 := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hden3 : (1 - |r|) ^ 3 ≤ ((n : ℝ) + 1) * |1 - r ^ (n + 1)| ^ 3 := by
    have hpow3 : (1 - |r|) ^ 3 ≤ |1 - r ^ (n + 1)| ^ 3 := pow_le_pow_left₀ (by linarith) hden_ge 3
    nlinarith
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  calc |r| ^ (n + 1) * |1 + r ^ (n + 1)| / (((n : ℝ) + 1) * |1 - r ^ (n + 1)| ^ 3)
      ≤ |r| ^ (n + 1) * 2 / (1 - |r|) ^ 3 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (pow_nonneg (abs_nonneg r) _)) h1r hden3
    _ = 2 * |r| ^ (n + 1) / (1 - |r|) ^ 3 := by ring

lemma summable_d3psiSeries_of_abs_lt_one {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ =>
      r ^ (n + 1) * (1 + 4 * r ^ (n + 1) + r ^ (2 * (n + 1))) / (1 - r ^ (n + 1)) ^ 4) := by
  have h1r : 0 < (1 - |r|) ^ 4 := pow_pos (by linarith) 4
  have hgeom : Summable (fun n : ℕ => 6 * |r| ^ (n + 1) / (1 - |r|) ^ 4) :=
    (((summable_geometric_of_lt_one (abs_nonneg r) hr).comp_injective Nat.succ_injective).mul_left 6).div_const _
  refine Summable.of_norm_bounded hgeom fun n => ?_
  have hpow_le : |r| ^ (n + 1) ≤ |r| := by
    calc |r| ^ (n + 1) = |r| * |r| ^ n := by rw [pow_succ']
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg r) hr.le) (abs_nonneg r)
      _ = |r| := mul_one _
  have hpow2_le : |r| ^ (2 * (n + 1)) ≤ 1 := pow_le_one₀ (abs_nonneg r) hr.le
  have hden_ge : 1 - |r| ≤ |1 - r ^ (n + 1)| := by
    have := abs_sub_abs_le_abs_sub (1 : ℝ) (r ^ (n + 1))
    rw [abs_one, abs_pow] at this; linarith
  have hnum : |1 + 4 * r ^ (n + 1) + r ^ (2 * (n + 1))| ≤ 6 := by
    calc |1 + 4 * r ^ (n + 1) + r ^ (2 * (n + 1))|
        ≤ |1 + 4 * r ^ (n + 1)| + |r ^ (2 * (n + 1))| := abs_add_le _ _
      _ ≤ |1| + |4 * r ^ (n + 1)| + |r ^ (2 * (n + 1))| := by linarith [abs_add_le (1 : ℝ) (4 * r ^ (n + 1))]
      _ = 1 + 4 * |r| ^ (n + 1) + |r| ^ (2 * (n + 1)) := by
          rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow, abs_pow]
      _ ≤ 6 := by linarith
  have hden4 : (1 - |r|) ^ 4 ≤ |1 - r ^ (n + 1)| ^ 4 := pow_le_pow_left₀ (by linarith) hden_ge 4
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow]
  calc |r| ^ (n + 1) * |1 + 4 * r ^ (n + 1) + r ^ (2 * (n + 1))| / |1 - r ^ (n + 1)| ^ 4
      ≤ |r| ^ (n + 1) * 6 / (1 - |r|) ^ 4 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (pow_nonneg (abs_nonneg r) _)) h1r hden4
    _ = 6 * |r| ^ (n + 1) / (1 - |r|) ^ 4 := by ring

/-! ## Section 2: First three derivatives of `psiSeries (qOfY y)` and `Psi` -/

private lemma hasDerivAt_qOfY_comp_pow (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => qOfY (c * s) ^ (n + 1))
      (-2 * Real.pi * c * ((n : ℝ) + 1) * qOfY (c * t) ^ (n + 1)) t := by
  have hqt : HasDerivAt (fun s => qOfY (c * s)) (-2 * Real.pi * c * qOfY (c * t)) t := by
    have h1 : HasDerivAt (fun s => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    exact ((hasDerivAt_qOfY (c * t)).comp t h1).congr_deriv (by ring)
  exact (hqt.pow (n + 1)).congr_deriv (by rw [pow_succ]; push_cast; ring)

lemma hasDerivAt_psiSeries_comp {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (fun t => psiSeries (qOfY (c * t)))
      (-2 * Real.pi * c * dpsiSeries (qOfY (c * y))) y := by
  set r0 : ℝ := Real.exp (-2 * Real.pi * c * (y / 2))
  have hr0_lt : r0 < 1 := by
    rw [Real.exp_lt_one_iff]; have hcy : 0 < c * y := mul_pos hc hy; nlinarith [Real.pi_pos]
  have hr0_pos : 0 < r0 := Real.exp_pos _
  have h1r0 : 0 < (1 - r0) ^ 2 := by nlinarith
  have hu : Summable (fun n : ℕ => 2 * Real.pi * c * (r0 ^ (n + 1) / (1 - r0) ^ 2)) :=
    (((summable_geometric_of_lt_one hr0_pos.le hr0_lt).comp_injective Nat.succ_injective).div_const _).mul_left _
  have htsum := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (y / 2) (2 * y)) (y₀ := y) (y := y)
    hu isOpen_Ioo isPreconnected_Ioo
    (g := fun (n : ℕ) s => qOfY (c * s) ^ (n + 1) / (((n : ℝ) + 1) ^ 3 * (1 - qOfY (c * s) ^ (n + 1))))
    (g' := fun (n : ℕ) s => -2 * Real.pi * c * (qOfY (c * s) ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (1 - qOfY (c * s) ^ (n + 1)) ^ 2)))
    (fun n t ht => by
      have hpow := hasDerivAt_qOfY_comp_pow c n t
      have hden : HasDerivAt (fun s => 1 - qOfY (c * s) ^ (n + 1))
          (2 * Real.pi * c * ((n : ℝ) + 1) * qOfY (c * t) ^ (n + 1)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub hpow).congr_deriv (by ring)
      have hne : 1 - qOfY (c * t) ^ (n + 1) ≠ 0 := by
        have hlt : |qOfY (c * t)| < 1 := abs_qOfY_lt_one (mul_pos hc (by linarith [ht.1]))
        have hpow_lt : |qOfY (c * t) ^ (n + 1)| < 1 := by
          rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hlt (Nat.succ_ne_zero n)
        linarith [(abs_lt.mp hpow_lt).2]
      have hq := (hpow.div hden hne).div_const (((n : ℝ) + 1) ^ 3)
      have hfun : (fun s => qOfY (c * s) ^ (n + 1) / (((n : ℝ) + 1) ^ 3 * (1 - qOfY (c * s) ^ (n + 1)))) =
          (fun s => (qOfY (c * s) ^ (n + 1) / (1 - qOfY (c * s) ^ (n + 1))) / ((n : ℝ) + 1) ^ 3) := by
        funext s; rw [div_div]; congr 1; ring
      rw [hfun]
      have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
      exact hq.congr_deriv (by field_simp [hne, hn0]; ring))
    (fun n t ht => by
      have hqt_le : |qOfY (c * t)| ≤ r0 := by
        rw [abs_qOfY]; apply Real.exp_le_exp.mpr
        have hct : c * (y / 2) ≤ c * t := mul_le_mul_of_nonneg_left ht.1.le hc.le
        nlinarith [Real.pi_pos]
      have hpow_le : |qOfY (c * t)| ^ (n + 1) ≤ r0 ^ (n + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hqt_le (n + 1)
      have hpow_r0 : |qOfY (c * t)| ^ (n + 1) ≤ r0 := by
        calc |qOfY (c * t)| ^ (n + 1) ≤ r0 ^ (n + 1) := hpow_le
          _ = r0 * r0 ^ n := by rw [pow_succ']
          _ ≤ r0 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0_pos.le hr0_lt.le) hr0_pos.le
          _ = r0 := mul_one _
      have hden_ge : 1 - r0 ≤ |1 - qOfY (c * t) ^ (n + 1)| := by
        have := abs_sub_abs_le_abs_sub (1 : ℝ) (qOfY (c * t) ^ (n + 1))
        rw [abs_one, abs_pow] at this; linarith
      have hden_sq : (1 - r0) ^ 2 ≤ (1 - qOfY (c * t) ^ (n + 1)) ^ 2 := by
        rw [← sq_abs (1 - qOfY (c * t) ^ (n + 1))]; nlinarith [abs_nonneg (1 - qOfY (c * t) ^ (n + 1))]
      have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hc,
        abs_div, abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2),
        abs_of_nonneg (sq_nonneg (1 - qOfY (c * t) ^ (n + 1)))]
      have hdiv_le : |qOfY (c * t)| ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (1 - qOfY (c * t) ^ (n + 1)) ^ 2) ≤
          r0 ^ (n + 1) / (1 - r0) ^ 2 :=
        div_le_div₀ (by positivity) hpow_le h1r0 (by nlinarith)
      exact mul_le_mul_of_nonneg_left hdiv_le (by positivity))
    ⟨by linarith, by linarith⟩
    (summable_psiSeries_of_abs_lt_one (abs_qOfY_lt_one (mul_pos hc hy)))
    ⟨by linarith, by linarith⟩
  exact htsum.congr_deriv (by unfold dpsiSeries; rw [tsum_mul_left])

lemma hasDerivAt_dpsiSeries_comp {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (fun t => dpsiSeries (qOfY (c * t)))
      (-2 * Real.pi * c * d2psiSeries (qOfY (c * y))) y := by
  set r0 : ℝ := Real.exp (-2 * Real.pi * c * (y / 2))
  have hr0_lt : r0 < 1 := by
    rw [Real.exp_lt_one_iff]; have hcy : 0 < c * y := mul_pos hc hy; nlinarith [Real.pi_pos]
  have hr0_pos : 0 < r0 := Real.exp_pos _
  have h1r0 : 0 < (1 - r0) ^ 3 := pow_pos (by linarith) 3
  have hu : Summable (fun n : ℕ => 4 * Real.pi * c * (r0 ^ (n + 1) / (1 - r0) ^ 3)) :=
    (((summable_geometric_of_lt_one hr0_pos.le hr0_lt).comp_injective Nat.succ_injective).div_const _).mul_left _
  have htsum := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (y / 2) (2 * y)) (y₀ := y) (y := y)
    hu isOpen_Ioo isPreconnected_Ioo
    (g := fun (n : ℕ) s => qOfY (c * s) ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (1 - qOfY (c * s) ^ (n + 1)) ^ 2))
    (g' := fun (n : ℕ) s => -2 * Real.pi * c *
      (qOfY (c * s) ^ (n + 1) * (1 + qOfY (c * s) ^ (n + 1)) /
        (((n : ℝ) + 1) * (1 - qOfY (c * s) ^ (n + 1)) ^ 3)))
    (fun n t ht => by
      have hpow := hasDerivAt_qOfY_comp_pow c n t
      have hden1 : HasDerivAt (fun s => 1 - qOfY (c * s) ^ (n + 1))
          (2 * Real.pi * c * ((n : ℝ) + 1) * qOfY (c * t) ^ (n + 1)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub hpow).congr_deriv (by ring)
      have hden2 := (hden1.pow 2).congr_deriv (by norm_num; ring :
        ((2 : ℕ) : ℝ) * (1 - qOfY (c * t) ^ (n + 1)) ^ (2 - 1) *
          (2 * Real.pi * c * ((n : ℝ) + 1) * qOfY (c * t) ^ (n + 1)) =
        4 * Real.pi * c * ((n : ℝ) + 1) * (1 - qOfY (c * t) ^ (n + 1)) * qOfY (c * t) ^ (n + 1))
      have hne : 1 - qOfY (c * t) ^ (n + 1) ≠ 0 := by
        have hlt : |qOfY (c * t)| < 1 := abs_qOfY_lt_one (mul_pos hc (by linarith [ht.1]))
        have hpow_lt : |qOfY (c * t) ^ (n + 1)| < 1 := by
          rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hlt (Nat.succ_ne_zero n)
        linarith [(abs_lt.mp hpow_lt).2]
      have hq := (hpow.div hden2 (pow_ne_zero 2 hne)).div_const (((n : ℝ) + 1) ^ 2)
      have hfun : (fun s => qOfY (c * s) ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (1 - qOfY (c * s) ^ (n + 1)) ^ 2)) =
          (fun s => (qOfY (c * s) ^ (n + 1) / (1 - qOfY (c * s) ^ (n + 1)) ^ 2) / ((n : ℝ) + 1) ^ 2) := by
        funext s; rw [div_div]; congr 1; ring
      rw [hfun]
      have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
      exact hq.congr_deriv (by dsimp only [Pi.pow_apply]; field_simp [hne, hn0]; ring))
    (fun n t ht => by
      have hqt_le : |qOfY (c * t)| ≤ r0 := by
        rw [abs_qOfY]; apply Real.exp_le_exp.mpr
        have hct : c * (y / 2) ≤ c * t := mul_le_mul_of_nonneg_left ht.1.le hc.le
        nlinarith [Real.pi_pos]
      have hpow_le : |qOfY (c * t)| ^ (n + 1) ≤ r0 ^ (n + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hqt_le (n + 1)
      have hpow_r0 : |qOfY (c * t)| ^ (n + 1) ≤ r0 := by
        calc |qOfY (c * t)| ^ (n + 1) ≤ r0 ^ (n + 1) := hpow_le
          _ = r0 * r0 ^ n := by rw [pow_succ']
          _ ≤ r0 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0_pos.le hr0_lt.le) hr0_pos.le
          _ = r0 := mul_one _
      have hden_ge : 1 - r0 ≤ |1 - qOfY (c * t) ^ (n + 1)| := by
        have := abs_sub_abs_le_abs_sub (1 : ℝ) (qOfY (c * t) ^ (n + 1))
        rw [abs_one, abs_pow] at this; linarith
      have hnum : |1 + qOfY (c * t) ^ (n + 1)| ≤ 2 := by
        calc |1 + qOfY (c * t) ^ (n + 1)| ≤ |1| + |qOfY (c * t) ^ (n + 1)| := abs_add_le _ _
          _ = 1 + |qOfY (c * t)| ^ (n + 1) := by rw [abs_one, abs_pow]
          _ ≤ 2 := by linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hden3 : (1 - r0) ^ 3 ≤ ((n : ℝ) + 1) * |1 - qOfY (c * t) ^ (n + 1)| ^ 3 := by
        have hp3 := pow_le_pow_left₀ (by linarith) hden_ge 3
        nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hc,
        abs_div, abs_mul, abs_pow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), abs_pow]
      have hdiv_le : |qOfY (c * t)| ^ (n + 1) * |1 + qOfY (c * t) ^ (n + 1)| /
            (((n : ℝ) + 1) * |1 - qOfY (c * t) ^ (n + 1)| ^ 3) ≤
          2 * r0 ^ (n + 1) / (1 - r0) ^ 3 := by
        calc |qOfY (c * t)| ^ (n + 1) * |1 + qOfY (c * t) ^ (n + 1)| /
              (((n : ℝ) + 1) * |1 - qOfY (c * t) ^ (n + 1)| ^ 3)
            ≤ (r0 ^ (n + 1) * 2) / (1 - r0) ^ 3 :=
              div_le_div₀ (by positivity)
                (mul_le_mul hpow_le hnum (abs_nonneg _) (pow_nonneg hr0_pos.le _)) h1r0 hden3
          _ = 2 * r0 ^ (n + 1) / (1 - r0) ^ 3 := by ring
      calc 2 * Real.pi * c *
            (|qOfY (c * t)| ^ (n + 1) * |1 + qOfY (c * t) ^ (n + 1)| /
              (((n : ℝ) + 1) * |1 - qOfY (c * t) ^ (n + 1)| ^ 3))
          ≤ 2 * Real.pi * c * (2 * r0 ^ (n + 1) / (1 - r0) ^ 3) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = 4 * Real.pi * c * (r0 ^ (n + 1) / (1 - r0) ^ 3) := by ring)
    ⟨by linarith, by linarith⟩
    (summable_dpsiSeries_of_abs_lt_one (abs_qOfY_lt_one (mul_pos hc hy)))
    ⟨by linarith, by linarith⟩
  exact htsum.congr_deriv (by unfold d2psiSeries; rw [tsum_mul_left])

lemma hasDerivAt_d2psiSeries_comp {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasDerivAt (fun t => d2psiSeries (qOfY (c * t)))
      (-2 * Real.pi * c * d3psiSeries (qOfY (c * y))) y := by
  set r0 : ℝ := Real.exp (-2 * Real.pi * c * (y / 2))
  have hr0_lt : r0 < 1 := by
    rw [Real.exp_lt_one_iff]; have hcy : 0 < c * y := mul_pos hc hy; nlinarith [Real.pi_pos]
  have hr0_pos : 0 < r0 := Real.exp_pos _
  have h1r0 : 0 < (1 - r0) ^ 4 := pow_pos (by linarith) 4
  have hu : Summable (fun n : ℕ => 12 * Real.pi * c * (r0 ^ (n + 1) / (1 - r0) ^ 4)) :=
    (((summable_geometric_of_lt_one hr0_pos.le hr0_lt).comp_injective Nat.succ_injective).div_const _).mul_left _
  have htsum := hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (y / 2) (2 * y)) (y₀ := y) (y := y)
    hu isOpen_Ioo isPreconnected_Ioo
    (g := fun (n : ℕ) s => qOfY (c * s) ^ (n + 1) * (1 + qOfY (c * s) ^ (n + 1)) /
      (((n : ℝ) + 1) * (1 - qOfY (c * s) ^ (n + 1)) ^ 3))
    (g' := fun (n : ℕ) s => -2 * Real.pi * c *
      (qOfY (c * s) ^ (n + 1) * (1 + 4 * qOfY (c * s) ^ (n + 1) + qOfY (c * s) ^ (2 * (n + 1))) /
        (1 - qOfY (c * s) ^ (n + 1)) ^ 4))
    (fun n t ht => by
      have hpow := hasDerivAt_qOfY_comp_pow c n t
      have hnum : HasDerivAt (fun s => qOfY (c * s) ^ (n + 1) * (1 + qOfY (c * s) ^ (n + 1)))
          ((-2 * Real.pi * c * ((n : ℝ) + 1) * qOfY (c * t) ^ (n + 1)) * (1 + 2 * qOfY (c * t) ^ (n + 1))) t :=
        (hpow.mul ((hasDerivAt_const t (1 : ℝ)).add hpow)).congr_deriv (by dsimp only [Pi.add_apply]; ring)
      have hden1 : HasDerivAt (fun s => 1 - qOfY (c * s) ^ (n + 1))
          (2 * Real.pi * c * ((n : ℝ) + 1) * qOfY (c * t) ^ (n + 1)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub hpow).congr_deriv (by ring)
      have hden3 : HasDerivAt (fun s => (1 - qOfY (c * s) ^ (n + 1)) ^ 3)
          (3 * (1 - qOfY (c * t) ^ (n + 1)) ^ 2 *
            (2 * Real.pi * c * ((n : ℝ) + 1) * qOfY (c * t) ^ (n + 1))) t :=
        (hden1.pow 3).congr_deriv (by norm_num)
      have hne : 1 - qOfY (c * t) ^ (n + 1) ≠ 0 := by
        have hlt : |qOfY (c * t)| < 1 := abs_qOfY_lt_one (mul_pos hc (by linarith [ht.1]))
        have hpow_lt : |qOfY (c * t) ^ (n + 1)| < 1 := by
          rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hlt (Nat.succ_ne_zero n)
        linarith [(abs_lt.mp hpow_lt).2]
      have hq := (hnum.div hden3 (pow_ne_zero 3 hne)).div_const ((n : ℝ) + 1)
      have hfun : (fun s => qOfY (c * s) ^ (n + 1) * (1 + qOfY (c * s) ^ (n + 1)) /
            (((n : ℝ) + 1) * (1 - qOfY (c * s) ^ (n + 1)) ^ 3)) =
          (fun s => (qOfY (c * s) ^ (n + 1) * (1 + qOfY (c * s) ^ (n + 1)) /
            (1 - qOfY (c * s) ^ (n + 1)) ^ 3) / ((n : ℝ) + 1)) := by
        funext s; rw [div_div]; congr 1; ring
      rw [hfun]
      have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hpow2 : qOfY (c * t) ^ (2 * (n + 1)) = (qOfY (c * t) ^ (n + 1)) ^ 2 := by
        rw [show 2 * (n + 1) = (n + 1) * 2 by ring, pow_mul]
      exact hq.congr_deriv (by rw [hpow2]; field_simp [hne, hn0]; ring))
    (fun n t ht => by
      have hqt_le : |qOfY (c * t)| ≤ r0 := by
        rw [abs_qOfY]; apply Real.exp_le_exp.mpr
        have hct : c * (y / 2) ≤ c * t := mul_le_mul_of_nonneg_left ht.1.le hc.le
        nlinarith [Real.pi_pos]
      have hpow_le : |qOfY (c * t)| ^ (n + 1) ≤ r0 ^ (n + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) hqt_le (n + 1)
      have hpow_r0 : |qOfY (c * t)| ^ (n + 1) ≤ r0 := by
        calc |qOfY (c * t)| ^ (n + 1) ≤ r0 ^ (n + 1) := hpow_le
          _ = r0 * r0 ^ n := by rw [pow_succ']
          _ ≤ r0 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0_pos.le hr0_lt.le) hr0_pos.le
          _ = r0 := mul_one _
      have hpow2_le : |qOfY (c * t)| ^ (2 * (n + 1)) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (le_trans hqt_le hr0_lt.le)
      have hden_ge : 1 - r0 ≤ |1 - qOfY (c * t) ^ (n + 1)| := by
        have := abs_sub_abs_le_abs_sub (1 : ℝ) (qOfY (c * t) ^ (n + 1))
        rw [abs_one, abs_pow] at this; linarith
      have hnum : |1 + 4 * qOfY (c * t) ^ (n + 1) + qOfY (c * t) ^ (2 * (n + 1))| ≤ 6 := by
        calc |1 + 4 * qOfY (c * t) ^ (n + 1) + qOfY (c * t) ^ (2 * (n + 1))|
            ≤ |1 + 4 * qOfY (c * t) ^ (n + 1)| + |qOfY (c * t) ^ (2 * (n + 1))| := abs_add_le _ _
          _ ≤ |1| + |4 * qOfY (c * t) ^ (n + 1)| + |qOfY (c * t) ^ (2 * (n + 1))| := by
              linarith [abs_add_le (1 : ℝ) (4 * qOfY (c * t) ^ (n + 1))]
          _ = 1 + 4 * |qOfY (c * t)| ^ (n + 1) + |qOfY (c * t)| ^ (2 * (n + 1)) := by
              rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow, abs_pow]
          _ ≤ 6 := by linarith
      have hden4 : (1 - r0) ^ 4 ≤ |1 - qOfY (c * t) ^ (n + 1)| ^ 4 :=
        pow_le_pow_left₀ (by linarith) hden_ge 4
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos hc,
        abs_div, abs_mul, abs_pow, abs_pow]
      have hdiv_le : |qOfY (c * t)| ^ (n + 1) * |1 + 4 * qOfY (c * t) ^ (n + 1) + qOfY (c * t) ^ (2 * (n + 1))| /
            |1 - qOfY (c * t) ^ (n + 1)| ^ 4 ≤
          6 * r0 ^ (n + 1) / (1 - r0) ^ 4 := by
        calc |qOfY (c * t)| ^ (n + 1) * |1 + 4 * qOfY (c * t) ^ (n + 1) + qOfY (c * t) ^ (2 * (n + 1))| /
              |1 - qOfY (c * t) ^ (n + 1)| ^ 4
            ≤ (r0 ^ (n + 1) * 6) / (1 - r0) ^ 4 :=
              div_le_div₀ (by positivity)
                (mul_le_mul hpow_le hnum (abs_nonneg _) (pow_nonneg hr0_pos.le _)) h1r0 hden4
          _ = 6 * r0 ^ (n + 1) / (1 - r0) ^ 4 := by ring
      calc 2 * Real.pi * c *
            (|qOfY (c * t)| ^ (n + 1) * |1 + 4 * qOfY (c * t) ^ (n + 1) + qOfY (c * t) ^ (2 * (n + 1))| /
              |1 - qOfY (c * t) ^ (n + 1)| ^ 4)
          ≤ 2 * Real.pi * c * (6 * r0 ^ (n + 1) / (1 - r0) ^ 4) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = 12 * Real.pi * c * (r0 ^ (n + 1) / (1 - r0) ^ 4) := by ring)
    ⟨by linarith, by linarith⟩
    (summable_d2psiSeries_of_abs_lt_one (abs_qOfY_lt_one (mul_pos hc hy)))
    ⟨by linarith, by linarith⟩
  exact htsum.congr_deriv (by unfold d3psiSeries; rw [tsum_mul_left])

lemma hasDerivAt_Psi {y : ℝ} (hy : 0 < y) : HasDerivAt Psi (dPsi y) y := by
  have h1 : HasDerivAt (fun t : ℝ => -4 * Real.pi ^ 3 / 3 * t ^ 3 - 10 * zeta3)
      (-4 * Real.pi ^ 3 * y ^ 2) y :=
    ((((hasDerivAt_id y).pow 3).const_mul (-4 * Real.pi ^ 3 / 3)).sub
      (hasDerivAt_const y (10 * zeta3))).congr_deriv (by norm_num; ring)
  have h2 := (hasDerivAt_psiSeries_comp one_pos hy).const_mul 30
  have h3 := (hasDerivAt_psiSeries_comp (by norm_num : (0 : ℝ) < 3) hy).const_mul 10
  have hfun : Psi = fun t => (-4 * Real.pi ^ 3 / 3 * t ^ 3 - 10 * zeta3) -
      30 * psiSeries (qOfY (1 * t)) + 10 * psiSeries (qOfY (3 * t)) := by
    funext t; unfold Psi; simp
  rw [hfun]
  exact ((h1.sub h2).add h3).congr_deriv (by unfold dPsi; simp; ring)

lemma hasDerivAt_dPsi {y : ℝ} (hy : 0 < y) : HasDerivAt dPsi (d2Psi y) y := by
  have h1 : HasDerivAt (fun t : ℝ => -4 * Real.pi ^ 3 * t ^ 2) (-8 * Real.pi ^ 3 * y) y :=
    (((hasDerivAt_id y).pow 2).const_mul (-4 * Real.pi ^ 3)).congr_deriv (by norm_num; ring)
  have h2 := (hasDerivAt_dpsiSeries_comp one_pos hy).const_mul (60 * Real.pi)
  have h3 := (hasDerivAt_dpsiSeries_comp (by norm_num : (0 : ℝ) < 3) hy).const_mul (60 * Real.pi)
  have hfun : dPsi = fun t => (-4 * Real.pi ^ 3 * t ^ 2) +
      60 * Real.pi * dpsiSeries (qOfY (1 * t)) - 60 * Real.pi * dpsiSeries (qOfY (3 * t)) := by
    funext t; unfold dPsi; simp
  rw [hfun]
  exact ((h1.add h2).sub h3).congr_deriv (by unfold d2Psi; simp; ring)

lemma hasDerivAt_d2Psi {y : ℝ} (hy : 0 < y) : HasDerivAt d2Psi (d3Psi y) y := by
  have h1 : HasDerivAt (fun t : ℝ => -8 * Real.pi ^ 3 * t) (-8 * Real.pi ^ 3) y :=
    ((hasDerivAt_id y).const_mul (-8 * Real.pi ^ 3)).congr_deriv (by ring)
  have h2 := (hasDerivAt_d2psiSeries_comp one_pos hy).const_mul (120 * Real.pi ^ 2)
  have h3 := (hasDerivAt_d2psiSeries_comp (by norm_num : (0 : ℝ) < 3) hy).const_mul (360 * Real.pi ^ 2)
  have hfun : d2Psi = fun t => (-8 * Real.pi ^ 3 * t) -
      120 * Real.pi ^ 2 * d2psiSeries (qOfY (1 * t)) + 360 * Real.pi ^ 2 * d2psiSeries (qOfY (3 * t)) := by
    funext t; unfold d2Psi; simp
  rw [hfun]
  exact ((h1.sub h2).add h3).congr_deriv (by unfold d3Psi; simp; ring)

lemma hasDerivAt_LPsi {y : ℝ} (hy : 0 < y) : HasDerivAt LPsi (-y * d2Psi y) y := by
  have hfun : LPsi = fun t => Psi t - t * dPsi t := rfl
  rw [hfun]
  exact ((hasDerivAt_Psi hy).sub ((hasDerivAt_id y).mul (hasDerivAt_dPsi hy))).congr_deriv (by simp only [id_eq]; ring)

/-- `d3psiSeries r = ∑' k, σ₃(k + 1) * r ^ (k + 1)` for `|r| < 1`. -/
lemma d3psiSeries_eq_sigma3 {r : ℝ} (hr : |r| < 1) :
    d3psiSeries r = ∑' k : ℕ, (ArithmeticFunction.sigma 3 (k + 1) : ℝ) * r ^ (k + 1) := by
  have hprod_norm : Summable (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ 3 * |r| ^ ((p.1 + 1) * (p.2 + 1))) := by
    have hinner : ∀ n : ℕ,
        HasSum (fun m : ℕ => ((m : ℝ) + 1) ^ 3 * |r| ^ ((n + 1) * (m + 1)))
          (|r| ^ (n + 1) * (1 + 4 * |r| ^ (n + 1) + |r| ^ (2 * (n + 1))) / (1 - |r| ^ (n + 1)) ^ 4) := by
      intro n
      have hrn : |(|r| ^ (n + 1))| < 1 := by
        rw [abs_of_nonneg (pow_nonneg (abs_nonneg r) _)]
        exact pow_lt_one₀ (abs_nonneg r) hr (Nat.succ_ne_zero n)
      have hsum := summable_geom_poly hrn 3
      have hsum' : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ 3 * (|r| ^ (n + 1)) ^ (m + 1)) := by
        have := hsum.mul_left (|r| ^ (n + 1))
        refine this.congr fun m => by rw [pow_succ]; ring
      have hval := tsum_m3_geom hrn
      have hpow2 : (|r| ^ (n + 1)) ^ 2 = |r| ^ (2 * (n + 1)) := by rw [← pow_mul, mul_comm]
      rw [hpow2] at hval
      rw [← hval]
      refine hsum'.hasSum.congr_fun fun m => by rw [pow_mul]
    have houter : Summable (fun n : ℕ =>
        |r| ^ (n + 1) * (1 + 4 * |r| ^ (n + 1) + |r| ^ (2 * (n + 1))) / (1 - |r| ^ (n + 1)) ^ 4) :=
      summable_d3psiSeries_of_abs_lt_one (by simpa [abs_abs] using hr)
    refine summable_of_sum_le (c := ∑' n : ℕ,
        |r| ^ (n + 1) * (1 + 4 * |r| ^ (n + 1) + |r| ^ (2 * (n + 1))) / (1 - |r| ^ (n + 1)) ^ 4)
      (fun _ => by positivity) fun s => ?_
    set N := (s.image Prod.fst).sup id + 1
    set M := (s.image Prod.snd).sup id + 1
    have hsub : s ⊆ Finset.range N ×ˢ Finset.range M := by
      intro p hp
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
      · have h1 : p.1 ≤ (s.image Prod.fst).sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.fst hp)
        omega
      · have h2 : p.2 ≤ (s.image Prod.snd).sup id := Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd hp)
        omega
    calc ∑ p ∈ s, ((p.2 : ℝ) + 1) ^ 3 * |r| ^ ((p.1 + 1) * (p.2 + 1))
        ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range M, ((p.2 : ℝ) + 1) ^ 3 * |r| ^ ((p.1 + 1) * (p.2 + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range M, ((m : ℝ) + 1) ^ 3 * |r| ^ ((n + 1) * (m + 1)) :=
          Finset.sum_product _ _ _
      _ ≤ ∑ n ∈ Finset.range N,
            |r| ^ (n + 1) * (1 + 4 * |r| ^ (n + 1) + |r| ^ (2 * (n + 1))) / (1 - |r| ^ (n + 1)) ^ 4 := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact (hinner n).summable.sum_le_tsum (Finset.range M) (fun _ _ => by positivity) |>.trans_eq
            (hinner n).tsum_eq
      _ ≤ _ := houter.sum_le_tsum (Finset.range N) (fun n _ => by
          have : |r| ^ (n + 1) < 1 := pow_lt_one₀ (abs_nonneg r) hr (Nat.succ_ne_zero n)
          positivity)
  have hprod : Summable (fun p : ℕ × ℕ => ((p.2 : ℝ) + 1) ^ 3 * r ^ ((p.1 + 1) * (p.2 + 1))) := by
    refine Summable.of_norm_bounded hprod_norm fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (p.2 : ℝ) + 1)]
  have hway1 : ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ 3 * r ^ ((p.1 + 1) * (p.2 + 1)) = d3psiSeries r := by
    rw [hprod.tsum_prod]
    unfold d3psiSeries
    refine tsum_congr fun n => ?_
    have hrn : |r ^ (n + 1)| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg r) hr (Nat.succ_ne_zero n)
    have hval := tsum_m3_geom hrn
    have hpow2 : (r ^ (n + 1)) ^ 2 = r ^ (2 * (n + 1)) := by rw [← pow_mul, mul_comm]
    rw [hpow2] at hval
    rw [← hval]
    refine tsum_congr fun m => by rw [pow_mul]
  have hway2 : ∑' p : ℕ × ℕ, ((p.2 : ℝ) + 1) ^ 3 * r ^ ((p.1 + 1) * (p.2 + 1)) =
      ∑' k : ℕ, (ArithmeticFunction.sigma 3 (k + 1) : ℝ) * r ^ (k + 1) := by
    rw [(tsum_fiberwise_eq hprod (fun p : ℕ × ℕ => (p.1 + 1) * (p.2 + 1) - 1)).2]
    refine tsum_congr fun k => ?_
    let e : {p : ℕ × ℕ // (p.1 + 1) * (p.2 + 1) - 1 = k} ≃ {d : ℕ // d ∈ (k + 1).divisors} :=
      { toFun := fun p => ⟨p.1.2 + 1, Nat.mem_divisors.mpr ⟨⟨p.1.1 + 1, by
          have hpos : 0 < (p.1.1 + 1) * (p.1.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          linarith [Nat.sub_add_cancel hpos, p.2]⟩, Nat.succ_ne_zero k⟩⟩
        invFun := fun d => ⟨((k + 1) / d.1 - 1, d.1 - 1), by
          have hd := Nat.mem_divisors.mp d.2
          have hdpos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd.1 (Nat.succ_pos k)
          have hqpos : 0 < (k + 1) / d.1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hd.1) hdpos
          rw [Nat.sub_add_cancel hqpos, Nat.sub_add_cancel hdpos, mul_comm, Nat.mul_div_cancel' hd.1]; omega⟩
        left_inv := fun p => by
          ext
          · have hpos : 0 < (p.1.1 + 1) * (p.1.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            have heq : (p.1.1 + 1) * (p.1.2 + 1) = k + 1 := by omega
            simp [← heq, Nat.mul_div_cancel _ (Nat.succ_pos p.1.2)]
          · simp
        right_inv := fun d => by
          ext
          have hd := Nat.mem_divisors.mp d.2
          exact Nat.sub_add_cancel (Nat.pos_of_dvd_of_pos hd.1 (Nat.succ_pos k)) }
    rw [← Equiv.tsum_eq e.symm, tsum_fintype]
    rw [ArithmeticFunction.sigma_apply, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_coe_sort (k + 1).divisors]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd := Nat.mem_divisors.mp d.2
    have hdpos : 0 < d.1 := Nat.pos_of_dvd_of_pos hd.1 (Nat.succ_pos k)
    have hqpos : 0 < (k + 1) / d.1 := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hd.1) hdpos
    have h1 : d.1 - 1 + 1 = d.1 := Nat.sub_add_cancel hdpos
    have h2 : (k + 1) / d.1 - 1 + 1 = (k + 1) / d.1 := Nat.sub_add_cancel hqpos
    have hprod_k : ((k + 1) / d.1 - 1 + 1) * (d.1 - 1 + 1) = k + 1 := by
      rw [h1, h2, mul_comm, Nat.mul_div_cancel' hd.1]
    dsimp [e]
    have hdR : ((d.1 - 1 : ℕ) : ℝ) + 1 = (d.1 : ℝ) := by exact_mod_cast h1
    rw [hprod_k, hdR]; push_cast; rfl
  exact hway1.symm.trans hway2

/-- `tauOfY y = 1/2 + i * y` as a point in `UpperHalfPlane`. -/
def tauOfY (y : ℝ) (hy : 0 < y) : UpperHalfPlane :=
  ⟨(1 / 2 : ℂ) + Complex.I * (y : ℂ), by simp [hy]⟩

lemma cexp_tauOfY {y : ℝ} (hy : 0 < y) :
    Complex.exp (2 * Real.pi * Complex.I * (tauOfY y hy : ℂ)) = (qOfY y : ℂ) := by
  unfold tauOfY qOfY
  have harg : 2 * ↑Real.pi * Complex.I * ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) =
      ↑Real.pi * Complex.I + ((-2 * Real.pi * y : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.ofReal_neg, Complex.ofReal_exp]
  ring

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h0 : bernoulli 0 = 1 := bernoulli_zero
  have h1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have h2 : bernoulli 2 = 6⁻¹ := bernoulli_two
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by norm_num)
  have h4 := sum_bernoulli 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h4
  simp only [zero_add, h0, h1, h2, h3] at h4
  norm_num [Nat.choose] at h4
  linarith

lemma E4_tauOfY_eq {y : ℝ} (hy : 0 < y) :
    ModularForm.E₄ (tauOfY y hy) = ((1 + 240 * d3psiSeries (qOfY y) : ℝ) : ℂ) := by
  have hq := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) (by decide) (tauOfY y hy)
  have hE4 : ModularForm.E₄ = ModularForm.E (k := 4) (by norm_num) := rfl
  rw [hE4, hq, bernoulli_four_eq]
  have htsum_eq : ∑' (n : ℕ+), ((ArithmeticFunction.sigma (4 - 1) (n : ℕ) : ℕ) : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (tauOfY y hy : ℂ)) ^ (n : ℕ) =
      ((∑' k : ℕ, (ArithmeticFunction.sigma 3 (k + 1) : ℝ) * qOfY y ^ (k + 1) : ℝ) : ℂ) := by
    rw [cexp_tauOfY hy]
    let e : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
    rw [← Equiv.tsum_eq e, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    have he : ((e k : ℕ+) : ℕ) = k + 1 := rfl
    rw [he]; push_cast; rfl
  change 1 - 2 * ↑4 / ↑(-1 / 30 : ℚ) *
      (∑' (n : ℕ+), ((ArithmeticFunction.sigma (4 - 1) (n : ℕ) : ℕ) : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (tauOfY y hy : ℂ)) ^ (n : ℕ)) = _
  rw [htsum_eq, ← d3psiSeries_eq_sigma3 (abs_qOfY_lt_one hy)]
  push_cast; ring

lemma d3Psi_eq_E4 {y : ℝ} (hy : 0 < y) :
    (d3Psi y : ℂ) = -(Real.pi : ℂ) ^ 3 * (9 * ModularForm.E₄ (tauOfY (3 * y) (by linarith)) -
      ModularForm.E₄ (tauOfY y hy)) := by
  rw [E4_tauOfY_eq (by linarith), E4_tauOfY_eq hy]
  unfold d3Psi
  push_cast; ring

/-! ## Section 3: Bridge between `LPsi` and the Epstein zeta function `epsteinS` -/

def FOfY (y : ℝ) : ℝ :=
  8 * Real.pi ^ 2 / 3 * y ^ 3 +
    120 / Real.pi * ∑' n : ℕ,
      ((1 + qOfY y ^ (n + 1)) / (((n : ℝ) + 1) ^ 3 * (1 - qOfY y ^ (n + 1))) +
        4 * Real.pi * y * qOfY y ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (1 - qOfY y ^ (n + 1)) ^ 2))

lemma LPsi_eq_FOfY {y : ℝ} (hy : 0 < y) :
    LPsi y = Real.pi * (-FOfY y / 8 + FOfY (3 * y) / 24) := by
  have hS1 : ∀ t : ℝ, 0 < t →
      ∑' n : ℕ, ((1 + qOfY t ^ (n + 1)) / (((n : ℝ) + 1) ^ 3 * (1 - qOfY t ^ (n + 1))) +
          4 * Real.pi * t * qOfY t ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (1 - qOfY t ^ (n + 1)) ^ 2)) =
        zeta3 + 2 * psiSeries (qOfY t) + 4 * Real.pi * t * dpsiSeries (qOfY t) := by
    intro t ht
    have hr := abs_qOfY_lt_one ht
    have hsum1 := summable_zeta3
    have hsum2 := (summable_psiSeries_of_abs_lt_one hr).mul_left 2
    have hsum3 := (summable_dpsiSeries_of_abs_lt_one hr).mul_left (4 * Real.pi * t)
    have htot := (hsum1.add hsum2).tsum_add hsum3
    rw [hsum1.tsum_add hsum2, tsum_mul_left, tsum_mul_left] at htot
    unfold zeta3 psiSeries dpsiSeries
    rw [← htot]
    refine tsum_congr fun n => ?_
    have hne : 1 - qOfY t ^ (n + 1) ≠ 0 := by
      have : |qOfY t ^ (n + 1)| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hr (Nat.succ_ne_zero n)
      linarith [(abs_lt.mp this).2]
    have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne, hn0]; ring
  unfold LPsi Psi dPsi FOfY
  rw [hS1 y hy, hS1 (3 * y) (by linarith)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

private lemma tsum_int_split_nat {f : ℤ → ℝ} (hf : Summable f) :
    ∑' m : ℤ, f m = f 0 + ∑' k : ℕ, (f (-((k : ℤ) + 1)) + f ((k : ℤ) + 1)) := by
  have hpos : Summable (fun k : ℕ => f ((k : ℤ) + 1)) :=
    hf.comp_injective (fun a b h => by omega)
  have hneg : Summable (fun k : ℕ => f (-((k : ℤ) + 1))) :=
    hf.comp_injective (fun a b h => by omega)
  have h0_sum : Summable (fun m : ℤ => if m = 0 then f m else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun b hb => if_neg (by simpa using hb))
  have hp_sum : Summable (fun m : ℤ => if 0 < m then f m else 0) :=
    hf.norm.of_norm_bounded fun m => by split_ifs <;> simp
  have hn_sum : Summable (fun m : ℤ => if m < 0 then f m else 0) :=
    hf.norm.of_norm_bounded fun m => by split_ifs <;> simp
  have hpart : ∀ m : ℤ, f m =
      (if m = 0 then f m else 0) + (if m < 0 then f m else 0) + (if 0 < m then f m else 0) := by
    intro m; rcases lt_trichotomy m 0 with h | rfl | h
    · rw [if_neg h.ne, if_pos h, if_neg (not_lt.mpr h.le)]; ring
    · simp
    · rw [if_neg h.ne', if_neg (not_lt.mpr h.le), if_pos h]; ring
  have h0_eq : ∑' m : ℤ, (if m = 0 then f m else 0) = f 0 := by simp
  have hp_eq : ∑' m : ℤ, (if 0 < m then f m else 0) = ∑' k : ℕ, f ((k : ℤ) + 1) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun k => ((k.1 : ℤ) + 1)) ?_ ?_ ?_
    · intro a b h; dsimp at h; exact Subtype.ext (by omega)
    · intro m hm
      have hpos_m : 0 < m := by by_contra h; exact hm (if_neg h)
      refine ⟨⟨(m - 1).toNat, ?_⟩, ?_⟩
      · intro h0; apply hm; dsimp only; rw [if_pos hpos_m]
        dsimp only at h0
        have : (((m - 1).toNat : ℤ) + 1) = m := by omega
        rwa [this] at h0
      · dsimp; omega
    · intro k; exact if_pos (by omega)
  have hn_eq : ∑' m : ℤ, (if m < 0 then f m else 0) = ∑' k : ℕ, f (-((k : ℤ) + 1)) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun k => -((k.1 : ℤ) + 1)) ?_ ?_ ?_
    · intro a b h; dsimp at h; exact Subtype.ext (by omega)
    · intro m hm
      have hneg_m : m < 0 := by by_contra h; exact hm (if_neg h)
      refine ⟨⟨(-m - 1).toNat, ?_⟩, ?_⟩
      · intro h0; apply hm; dsimp only; rw [if_pos hneg_m]
        dsimp only at h0
        have : -(((-m - 1).toNat : ℤ) + 1) = m := by omega
        rwa [this] at h0
      · dsimp; omega
    · intro k; exact if_pos (by omega)
  calc ∑' m : ℤ, f m
      = ∑' m : ℤ, ((if m = 0 then f m else 0) + (if m < 0 then f m else 0) + (if 0 < m then f m else 0)) :=
        tsum_congr hpart
    _ = (∑' m : ℤ, (if m = 0 then f m else 0)) + (∑' m : ℤ, (if m < 0 then f m else 0)) +
          (∑' m : ℤ, (if 0 < m then f m else 0)) := by
        rw [(h0_sum.add hn_sum).tsum_add hp_sum, h0_sum.tsum_add hn_sum]
    _ = f 0 + ∑' k : ℕ, (f (-((k : ℤ) + 1)) + f ((k : ℤ) + 1)) := by
        rw [h0_eq, hn_eq, hp_eq, hneg.tsum_add hpos]; ring

private lemma row_epstein_eq {y : ℝ} (hy : 0 < y) (n : ℕ) :
    2 * y ^ 3 * (∑' m : ℤ, epsteinTerm y (m, (n + 1 : ℤ))) =
      Real.pi * ((1 + qOfY y ^ (n + 1)) / (((n : ℝ) + 1) ^ 3 * (1 - qOfY y ^ (n + 1))) +
        4 * Real.pi * y * qOfY y ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (1 - qOfY y ^ (n + 1)) ^ 2)) := by
  set N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  set z : UpperHalfPlane := ⟨(N : ℂ) * ((1 / 2 : ℂ) + Complex.I * (y : ℂ)), by
    simp; exact mul_pos hN_pos hy⟩
  have hz_im : 0 < (z : ℂ).im := z.im_pos
  have hz_ic : (z : ℂ) ∈ Complex.integerComplement := by
    intro ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.intCast_im] at him
    linarith [hz_im]
  have hz_q : Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) = (qOfY y : ℂ) ^ (n + 1) := by
    have hmul : 2 * ↑Real.pi * Complex.I * (z : ℂ) =
        ((n + 1 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (tauOfY y hy : ℂ)) := by
      dsimp [z, tauOfY, N]; push_cast; ring
    rw [hmul, Complex.exp_nat_mul, cexp_tauOfY hy]
  have h1q_ne : (1 : ℝ) - qOfY y ^ (n + 1) ≠ 0 := by
    have : |qOfY y ^ (n + 1)| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) (abs_qOfY_lt_one hy) (Nat.succ_ne_zero n)
    linarith [(abs_lt.mp this).2]
  have h1qC_ne : (1 : ℂ) - (qOfY y : ℂ) ^ (n + 1) ≠ 0 := by exact_mod_cast h1q_ne
  have hRe_inv : ∀ m : ℤ,
      (Complex.I / ((N : ℂ) ^ 3 * ((z : ℂ) + (m : ℂ)))).re =
        y / (N ^ 2 * (((m : ℝ) + N / 2) ^ 2 + (y * N) ^ 2)) := by
    intro m
    set a : ℝ := (m : ℝ) + N / 2
    set b : ℝ := y * N
    have hb_pos : 0 < b := mul_pos hy hN_pos
    have hden_pos : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg a]
    have hz_eq : (z : ℂ) + (m : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
      dsimp [z, a, b]; push_cast; ring
    rw [hz_eq]
    have hneC : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.zero_im, mul_zero, mul_one, zero_add] at him
      linarith
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    have hdenC : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hdiv : Complex.I / ((N : ℂ) ^ 3 * ((a : ℂ) + (b : ℂ) * Complex.I)) =
        ((b / (N ^ 3 * (a ^ 2 + b ^ 2)) : ℝ) : ℂ) +
        ((a / (N ^ 3 * (a ^ 2 + b ^ 2)) : ℝ) : ℂ) * Complex.I := by
      have hmul_eq : ((a : ℂ) + (b : ℂ) * Complex.I) * ((b : ℂ) + (a : ℂ) * Complex.I) =
          Complex.I * ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      push_cast
      rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 hNC) hneC)]
      have hfac : ((b : ℂ) / ((N : ℂ) ^ 3 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) +
            (a : ℂ) / ((N : ℂ) ^ 3 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) * Complex.I) *
          ((N : ℂ) ^ 3 * ((a : ℂ) + (b : ℂ) * Complex.I)) =
          ((a : ℂ) + (b : ℂ) * Complex.I) * ((b : ℂ) + (a : ℂ) * Complex.I) /
            ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
        have hdenC' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
        field_simp [hNC, hdenC']
      rw [hfac]
      have hdenC' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      rw [show ((a ^ 2 + b ^ 2 : ℝ) : ℂ) = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 by push_cast; rfl] at hmul_eq
      rw [hmul_eq, mul_div_cancel_right₀ _ hdenC']
    rw [hdiv, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]
    dsimp [b]; field_simp [hN_pos.ne', hden_pos.ne']; ring
  have hsum_A : Summable (fun m : ℤ => (Complex.I / ((N : ℂ) ^ 3 * ((z : ℂ) + (m : ℂ)))).re) := by
    simp_rw [hRe_inv]
    have hdom_nat : ∀ c : ℝ, Summable (fun k : ℕ => y / (N ^ 2 * (((k : ℝ) + c) ^ 2 + (y * N) ^ 2))) := by
      intro c
      have hshift : ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (k : ℝ) / 2 ≤ (k : ℝ) + c := by
        refine ⟨Nat.ceil (2 * |c|) + 1, fun k hk => ?_⟩
        have h1 : 2 * |c| ≤ (k : ℝ) := by
          have : (Nat.ceil (2 * |c|) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 * |c|) ≤ k)
          linarith [Nat.le_ceil (2 * |c|)]
        linarith [neg_abs_le c]
      rcases hshift with ⟨K, hK⟩
      rw [← summable_nat_add_iff (K + 1)]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
        (summable_one_div_sq_nat.mul_left (4 * y / N ^ 2))
      have hk1 : K ≤ k + (K + 1) := by omega
      have hle : ((k + (K + 1) : ℕ) : ℝ) / 2 ≤ ((k + (K + 1) : ℕ) : ℝ) + c := hK _ hk1
      have hle2 : ((k : ℝ) + 1) / 2 ≤ ((k + (K + 1) : ℕ) : ℝ) + c := by
        have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        push_cast at hle ⊢; linarith
      have hpos_lhs : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 := by positivity
      have hsq : (((k : ℝ) + 1) / 2) ^ 2 ≤ (((k + (K + 1) : ℕ) : ℝ) + c) ^ 2 + (y * N) ^ 2 := by
        have : (((k : ℝ) + 1) / 2) ^ 2 ≤ (((k + (K + 1) : ℕ) : ℝ) + c) ^ 2 :=
          pow_le_pow_left₀ hpos_lhs hle2 2
        linarith [sq_nonneg (y * N)]
      have h1 : y / (N ^ 2 * ((((k + (K + 1) : ℕ) : ℝ) + c) ^ 2 + (y * N) ^ 2)) ≤
          y / (N ^ 2 * (((k : ℝ) + 1) / 2) ^ 2) :=
        div_le_div_of_nonneg_left hy.le (by positivity) (mul_le_mul_of_nonneg_left hsq (by positivity))
      exact h1.trans_eq (by
        have hN0 : N ≠ 0 := hN_pos.ne'
        have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hN0, hk0]; ring)
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hdom_nat (N / 2), ?_⟩
    refine (hdom_nat (-N / 2)).congr fun k => ?_
    have hsq : ((-(k : ℝ)) + N / 2) ^ 2 = ((k : ℝ) + -N / 2) ^ 2 := by ring
    simp only [Int.cast_neg, Int.cast_natCast, hsq]
  have hA_eq : ∑' m : ℤ, (Complex.I / ((N : ℂ) ^ 3 * ((z : ℂ) + (m : ℂ)))).re =
      Real.pi / N ^ 3 * ((1 + qOfY y ^ (n + 1)) / (1 - qOfY y ^ (n + 1))) := by
    have hcot := cot_series_rep hz_ic
    have hexp := Complex.cot_pi_eq_exp_ratio (z : ℂ)
    rw [hz_q] at hexp
    have hLHS_cot : (Complex.I / (N : ℂ) ^ 3 * ((Real.pi : ℂ) * ((Real.pi : ℂ) * (z : ℂ)).cot)).re =
        Real.pi / N ^ 3 * ((1 + qOfY y ^ (n + 1)) / (1 - qOfY y ^ (n + 1))) := by
      rw [hexp]
      have hsimp : Complex.I / (N : ℂ) ^ 3 *
            (↑Real.pi * (((qOfY y : ℂ) ^ (n + 1) + 1) / (Complex.I * (1 - (qOfY y : ℂ) ^ (n + 1))))) =
          ((Real.pi / N ^ 3 * ((1 + qOfY y ^ (n + 1)) / (1 - qOfY y ^ (n + 1))) : ℝ) : ℂ) := by
        have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
        push_cast; field_simp [hNC, h1qC_ne, Complex.I_ne_zero]; ring
      rw [hsimp, Complex.ofReal_re]
    rw [← hLHS_cot, hcot, mul_add]
    have hsum_pnat : Summable (fun m : ℕ+ =>
        (Complex.I / (N : ℂ) ^ 3) * (1 / ((z : ℂ) - (m : ℂ)) + 1 / ((z : ℂ) + (m : ℂ)))) := by
      have hct := (summable_cotTerm hz_ic).mul_left (Complex.I / (N : ℂ) ^ 3)
      have hpair : ∀ k : ℕ, cotTerm (z : ℂ) k =
          1 / ((z : ℂ) - ((k : ℂ) + 1)) + 1 / ((z : ℂ) + ((k : ℂ) + 1)) := by
        intro k
        rw [cotTerm_identity hz_ic k]
        have h1 : (z : ℂ) + ((k : ℂ) + 1) ≠ 0 := by
          intro h; have := congrArg Complex.im h; simp at this; linarith [z.im_pos]
        have h2 : (z : ℂ) - ((k : ℂ) + 1) ≠ 0 := by
          intro h; have := congrArg Complex.im h; simp at this; linarith [z.im_pos]
        field_simp [h1, h2]; ring
      let e : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
      rw [← e.summable_iff]
      refine hct.congr fun k => ?_
      have he : (((e k : ℕ+) : ℕ) : ℂ) = (k : ℂ) + 1 := by
        change ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1; push_cast; rfl
      rw [hpair k]; dsimp only [Function.comp_apply]; rw [he]
    rw [Complex.add_re, ← tsum_mul_left, Complex.re_tsum hsum_pnat]
    let g : ℤ → ℝ := fun m => (Complex.I / ((N : ℂ) ^ 3 * ((z : ℂ) + (m : ℂ)))).re
    have hsplit_int : ∑' m : ℤ, g m = g 0 + ∑' m : ℕ+, (g (-(m : ℤ)) + g (m : ℤ)) := by
      rw [tsum_int_split_nat hsum_A]
      congr 1
      rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
      refine tsum_congr fun k => ?_
      have he : (((Equiv.pnatEquivNat.symm k : ℕ+) : ℕ) : ℤ) = (k : ℤ) + 1 := by
        change ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1; push_cast; rfl
      rw [he]
    rw [hsplit_int]
    congr 1
    · dsimp [g]; congr 1; ring
    · refine tsum_congr fun m => ?_
      dsimp [g]
      rw [← Complex.add_re]
      congr 1
      have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      have hzm1 : (z : ℂ) - (m : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith [z.im_pos]
      have hzm2 : (z : ℂ) + (m : ℂ) ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith [z.im_pos]
      push_cast
      rw [show (z : ℂ) + -(m : ℂ) = (z : ℂ) - (m : ℂ) by ring]
      field_simp [hNC, hzm1, hzm2]
  have hB_q : ∑' m : ℤ, (1 : ℂ) / ((z : ℂ) + (m : ℂ)) ^ 2 =
      -4 * Real.pi ^ 2 * ((qOfY y : ℂ) ^ (n + 1) / (1 - (qOfY y : ℂ) ^ (n + 1)) ^ 2) := by
    have hq1 := EisensteinSeries.qExpansion_identity_pnat (k := 1) (le_refl 1) z
    rw [hz_q] at hq1
    have hnorm_lt : ‖(qOfY y : ℂ) ^ (n + 1)‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_lt_one₀ (abs_nonneg _) (abs_qOfY_lt_one hy) (Nat.succ_ne_zero n)
    have hgeom := tsum_m1_geom_complex hnorm_lt
    let e : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
    have htsum_eq : ∑' r : ℕ+, ((r : ℕ) : ℂ) ^ 1 * ((qOfY y : ℂ) ^ (n + 1)) ^ (r : ℕ) =
        (qOfY y : ℂ) ^ (n + 1) / (1 - (qOfY y : ℂ) ^ (n + 1)) ^ 2 := by
      rw [← Equiv.tsum_eq e, ← hgeom]
      refine tsum_congr fun k => ?_
      have he : ((e k : ℕ+) : ℕ) = k + 1 := rfl
      rw [he]; push_cast; ring
    rw [hq1, htsum_eq]
    simp only [Nat.factorial_one, Nat.cast_one, div_one]
    ring_nf; rw [Complex.I_sq]; ring
  have hsum_B_complex : Summable (fun m : ℤ => -(y : ℂ) / ((N : ℂ) ^ 2 * ((z : ℂ) + (m : ℂ)) ^ 2)) := by
    have hsum_sq : Summable (fun m : ℤ => (1 : ℂ) / ((z : ℂ) + (m : ℂ)) ^ 2) := by
      have hdom : Summable (fun m : ℤ => (Complex.I / ((N : ℂ) ^ 3 * ((z : ℂ) + (m : ℂ)))).re * (N ^ 2 / y)) :=
        hsum_A.mul_right _
      refine Summable.of_norm_bounded hdom fun m => ?_
      rw [hRe_inv m, norm_div, norm_one, norm_pow]
      have hz_eq : (z : ℂ) + (m : ℂ) = (((m : ℝ) + N / 2 : ℝ) : ℂ) + ((y * N : ℝ) : ℂ) * Complex.I := by
        dsimp [z]; push_cast; ring
      have hnsq : ‖(z : ℂ) + (m : ℂ)‖ ^ 2 = ((m : ℝ) + N / 2) ^ 2 + (y * N) ^ 2 := by
        rw [hz_eq, Complex.sq_norm, Complex.normSq_apply]; simp; ring
      rw [hnsq]
      have hden_pos : 0 < ((m : ℝ) + N / 2) ^ 2 + (y * N) ^ 2 := by
        have : 0 < (y * N) ^ 2 := by positivity
        linarith [sq_nonneg ((m : ℝ) + N / 2)]
      apply le_of_eq
      field_simp [hy.ne', hN_pos.ne', hden_pos.ne']
    have := hsum_sq.mul_left (-(y : ℂ) / (N : ℂ) ^ 2)
    refine this.congr fun m => by rw [div_mul_div_comm, mul_one]
  have hsum_B : Summable (fun m : ℤ => (-(y : ℂ) / ((N : ℂ) ^ 2 * ((z : ℂ) + (m : ℂ)) ^ 2)).re) :=
    Complex.reCLM.summable hsum_B_complex
  have hB_eq : ∑' m : ℤ, (-(y : ℂ) / ((N : ℂ) ^ 2 * ((z : ℂ) + (m : ℂ)) ^ 2)).re =
      4 * Real.pi ^ 2 * y / N ^ 2 * (qOfY y ^ (n + 1) / (1 - qOfY y ^ (n + 1)) ^ 2) := by
    rw [← Complex.re_tsum hsum_B_complex]
    have hpull : ∑' m : ℤ, -(y : ℂ) / ((N : ℂ) ^ 2 * ((z : ℂ) + (m : ℂ)) ^ 2) =
        (-(y : ℂ) / (N : ℂ) ^ 2) * ∑' m : ℤ, (1 : ℂ) / ((z : ℂ) + (m : ℂ)) ^ 2 := by
      rw [← tsum_mul_left]; refine tsum_congr fun m => by rw [div_mul_div_comm, mul_one]
    rw [hpull, hB_q]
    have hsimp : -(y : ℂ) / (N : ℂ) ^ 2 *
          (-4 * ↑Real.pi ^ 2 * ((qOfY y : ℂ) ^ (n + 1) / (1 - (qOfY y : ℂ) ^ (n + 1)) ^ 2)) =
        ((4 * Real.pi ^ 2 * y / N ^ 2 * (qOfY y ^ (n + 1) / (1 - qOfY y ^ (n + 1)) ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsimp, Complex.ofReal_re]
  have hpt : ∀ m : ℤ,
      (Complex.I / ((N : ℂ) ^ 3 * ((z : ℂ) + (m : ℂ)))).re +
        (-(y : ℂ) / ((N : ℂ) ^ 2 * ((z : ℂ) + (m : ℂ)) ^ 2)).re =
      2 * y ^ 3 * epsteinTerm y (m, (n + 1 : ℤ)) := by
    intro m
    have hne : (m, (n + 1 : ℤ)) ≠ 0 := by intro h; have := congrArg Prod.snd h; simp at this; omega
    simp only [epsteinTerm, if_neg hne]
    set a : ℝ := (m : ℝ) + N / 2
    set b : ℝ := y * N
    have hb_pos : 0 < b := mul_pos hy hN_pos
    have hden_pos : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg a]
    have hz_eq : (z : ℂ) + (m : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
      dsimp [z, a, b]; push_cast; ring
    have hRe_B : (-(y : ℂ) / ((N : ℂ) ^ 2 * ((z : ℂ) + (m : ℂ)) ^ 2)).re =
        -y * (a ^ 2 - b ^ 2) / (N ^ 2 * (a ^ 2 + b ^ 2) ^ 2) := by
      rw [hz_eq]
      have hneC : (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.zero_im, mul_zero, mul_one, zero_add] at him
        linarith
      have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      have hdenC' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden_pos.ne'
      have hmul_eq : ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 *
            (((a : ℂ) ^ 2 - (b : ℂ) ^ 2) - 2 * (a : ℂ) * (b : ℂ) * Complex.I) =
          ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ 2 := by
        have hI3 : Complex.I ^ 3 = -Complex.I := by
          rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; ring
        ring_nf; rw [Complex.I_sq, hI3]; ring
      have hdiv : -(y : ℂ) / ((N : ℂ) ^ 2 * ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2) =
          ((-y * (a ^ 2 - b ^ 2) / (N ^ 2 * (a ^ 2 + b ^ 2) ^ 2) : ℝ) : ℂ) +
          ((2 * y * a * b / (N ^ 2 * (a ^ 2 + b ^ 2) ^ 2) : ℝ) : ℂ) * Complex.I := by
        push_cast
        rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hNC) (pow_ne_zero 2 hneC))]
        have hfac : (-(y : ℂ) * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) / ((N : ℂ) ^ 2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ 2) +
              2 * (y : ℂ) * (a : ℂ) * (b : ℂ) / ((N : ℂ) ^ 2 * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ 2) * Complex.I) *
            ((N : ℂ) ^ 2 * ((a : ℂ) + (b : ℂ) * Complex.I) ^ 2) =
            -(y : ℂ) * (((a : ℂ) + (b : ℂ) * Complex.I) ^ 2 *
              (((a : ℂ) ^ 2 - (b : ℂ) ^ 2) - 2 * (a : ℂ) * (b : ℂ) * Complex.I)) /
              ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ 2 := by
          field_simp [hNC, hdenC']; ring
        rw [hfac, hmul_eq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hdenC')]
      rw [hdiv, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im]; ring
    rw [hRe_inv m, hRe_B]
    have hcast : ((m : ℝ) + ((n + 1 : ℤ) : ℝ) / 2) ^ 2 + (y * ((n + 1 : ℤ) : ℝ)) ^ 2 = a ^ 2 + b ^ 2 := by
      dsimp [a, b, N]; push_cast; ring
    rw [hcast, inv_pow]
    have hb_eq : b = y * N := rfl
    field_simp [hN_pos.ne', hden_pos.ne']
    rw [hb_eq]; ring
  calc 2 * y ^ 3 * (∑' m : ℤ, epsteinTerm y (m, (n + 1 : ℤ)))
      = ∑' m : ℤ, 2 * y ^ 3 * epsteinTerm y (m, (n + 1 : ℤ)) := (tsum_mul_left).symm
    _ = ∑' m : ℤ, ((Complex.I / ((N : ℂ) ^ 3 * ((z : ℂ) + (m : ℂ)))).re +
          (-(y : ℂ) / ((N : ℂ) ^ 2 * ((z : ℂ) + (m : ℂ)) ^ 2)).re) := tsum_congr fun m => (hpt m).symm
    _ = (∑' m : ℤ, (Complex.I / ((N : ℂ) ^ 3 * ((z : ℂ) + (m : ℂ)))).re) +
          (∑' m : ℤ, (-(y : ℂ) / ((N : ℂ) ^ 2 * ((z : ℂ) + (m : ℂ)) ^ 2)).re) := hsum_A.tsum_add hsum_B
    _ = Real.pi / N ^ 3 * ((1 + qOfY y ^ (n + 1)) / (1 - qOfY y ^ (n + 1))) +
          4 * Real.pi ^ 2 * y / N ^ 2 * (qOfY y ^ (n + 1) / (1 - qOfY y ^ (n + 1)) ^ 2) := by
          rw [hA_eq, hB_eq]
    _ = Real.pi * ((1 + qOfY y ^ (n + 1)) / (((n : ℝ) + 1) ^ 3 * (1 - qOfY y ^ (n + 1))) +
          4 * Real.pi * y * qOfY y ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (1 - qOfY y ^ (n + 1)) ^ 2)) := by
          have hN0 : N ≠ 0 := hN_pos.ne'
          field_simp [hN0, h1q_ne]; dsimp [N]; ring

lemma FOfY_eq_epstein {y : ℝ} (hy : 0 < y) :
    FOfY y = 120 * y ^ 3 / Real.pi ^ 2 * epsteinS y := by
  have hsum_ep : Summable (epsteinTerm y) := summable_epsteinTerm hy
  let rowSum : ℤ → ℝ := fun n => ∑' m : ℤ, epsteinTerm y (m, n)
  have hfib := tsum_fiberwise_eq hsum_ep Prod.snd
  have hfiber_eq : ∀ n : ℤ,
      (∑' p : {p : ℤ × ℤ // p.2 = n}, epsteinTerm y p.1) = rowSum n := by
    intro n
    let ef : ℤ ≃ {p : ℤ × ℤ // p.2 = n} :=
      { toFun := fun m => ⟨(m, n), rfl⟩
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := fun p => Subtype.ext (Prod.ext rfl p.2.symm) }
    rw [← Equiv.tsum_eq ef]
    rfl
  have hswap : epsteinS y = ∑' n : ℤ, rowSum n := by
    unfold epsteinS
    rw [hfib.2]
    exact tsum_congr hfiber_eq
  have hrow_sum : Summable rowSum := hfib.1.congr hfiber_eq
  have hrow_even : ∀ n : ℤ, rowSum (-n) = rowSum n := by
    intro n
    dsimp [rowSum]
    let e : ℤ ≃ ℤ := Equiv.neg ℤ
    rw [← Equiv.tsum_eq e]
    refine tsum_congr fun m => ?_
    simp only [e, Equiv.neg_apply]
    have h0 : (-m, -n) = (0 : ℤ × ℤ) ↔ (m, n) = (0 : ℤ × ℤ) := by
      constructor
      · intro h
        have h1 : -m = 0 := congrArg Prod.fst h
        have h2 : -n = 0 := congrArg Prod.snd h
        exact show (m, n) = (0, 0) from Prod.ext (by omega) (by omega)
      · intro h
        have h1 : m = 0 := congrArg Prod.fst h
        have h2 : n = 0 := congrArg Prod.snd h
        exact show (-m, -n) = (0, 0) from Prod.ext (by omega) (by omega)
    by_cases hp : (m, n) = 0
    · rw [epsteinTerm, if_pos (h0.mpr hp), epsteinTerm, if_pos hp]
    · rw [epsteinTerm, if_neg (mt h0.mp hp), epsteinTerm, if_neg hp]
      have : ((-(m : ℝ)) + (-(n : ℝ)) / 2) ^ 2 + (y * (-(n : ℝ))) ^ 2 =
          ((m : ℝ) + (n : ℝ) / 2) ^ 2 + (y * (n : ℝ)) ^ 2 := by ring
      push_cast; rw [this]
  have hrow_zero : rowSum 0 = Real.pi ^ 4 / 45 := by
    dsimp [rowSum]
    have hsum0 : Summable (fun m : ℤ => epsteinTerm y (m, 0)) :=
      hsum_ep.comp_injective (fun a b h => congrArg Prod.fst h)
    rw [tsum_int_split_nat hsum0]
    have h0term : epsteinTerm y (0, 0) = 0 := by simp [epsteinTerm]
    have hzeta4 : ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 4 = Real.pi ^ 4 / 90 := by
      have h := hasSum_zeta_four
      rw [← hasSum_nat_add_iff' 1] at h
      simpa using h.tsum_eq
    have hpair : ∑' k : ℕ, (epsteinTerm y (-((k : ℤ) + 1), 0) + epsteinTerm y (((k : ℤ) + 1), 0)) =
        2 * (Real.pi ^ 4 / 90) := by
      rw [← hzeta4, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hne1 : (-((k : ℤ) + 1), (0 : ℤ)) ≠ 0 := by
        intro h; have := congrArg Prod.fst h; change -((k : ℤ) + 1) = 0 at this; omega
      have hne2 : (((k : ℤ) + 1), (0 : ℤ)) ≠ 0 := by
        intro h; have := congrArg Prod.fst h; change ((k : ℤ) + 1) = 0 at this; omega
      simp only [epsteinTerm, if_neg hne1, if_neg hne2]
      have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
      push_cast; field_simp [hk0]; ring
    rw [h0term, hpair]; ring
  have hsplit : ∑' n : ℤ, rowSum n = Real.pi ^ 4 / 45 + 2 * ∑' n : ℕ, rowSum (n + 1 : ℤ) := by
    rw [tsum_int_split_nat hrow_sum, hrow_zero]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [hrow_even]; ring
  rw [hswap, hsplit]
  have hrow_tsum : 2 * y ^ 3 * ∑' n : ℕ, rowSum (n + 1 : ℤ) =
      Real.pi * ∑' n : ℕ,
        ((1 + qOfY y ^ (n + 1)) / (((n : ℝ) + 1) ^ 3 * (1 - qOfY y ^ (n + 1))) +
          4 * Real.pi * y * qOfY y ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (1 - qOfY y ^ (n + 1)) ^ 2)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun n => row_epstein_eq hy n
  unfold FOfY
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  set S : ℝ := ∑' n : ℕ,
    ((1 + qOfY y ^ (n + 1)) / (((n : ℝ) + 1) ^ 3 * (1 - qOfY y ^ (n + 1))) +
      4 * Real.pi * y * qOfY y ^ (n + 1) / (((n : ℝ) + 1) ^ 2 * (1 - qOfY y ^ (n + 1)) ^ 2))
  calc 8 * Real.pi ^ 2 / 3 * y ^ 3 + 120 / Real.pi * S
      = 8 * Real.pi ^ 2 / 3 * y ^ 3 + 120 / Real.pi ^ 2 * (Real.pi * S) := by
          field_simp [hpi]
    _ = 8 * Real.pi ^ 2 / 3 * y ^ 3 +
        120 / Real.pi ^ 2 * (2 * y ^ 3 * ∑' n : ℕ, rowSum (n + 1 : ℤ)) := by rw [← hrow_tsum]
    _ = 120 * y ^ 3 / Real.pi ^ 2 * (Real.pi ^ 4 / 45 + 2 * ∑' n : ℕ, rowSum (n + 1 : ℤ)) := by
          field_simp [hpi]; ring

def hEpstein (y : ℝ) : ℝ := y ^ 3 * epsteinS y

theorem LPsi_eq_hEpstein {y : ℝ} (hy : 0 < y) :
    LPsi y = 5 / Real.pi * (hEpstein (3 * y) - 3 * hEpstein y) := by
  rw [LPsi_eq_FOfY hy, FOfY_eq_epstein hy, FOfY_eq_epstein (by linarith)]
  unfold hEpstein
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]; ring

/-! ## Section 4: Boundary vanishing at `y_* = 1 / (2 * √3)` and exact evaluation at `y_0 = √11 / 6` -/

def yStar : ℝ := 1 / (2 * Real.sqrt 3)
def yZero : ℝ := Real.sqrt 11 / 6

lemma yStar_pos : 0 < yStar := by unfold yStar; positivity
lemma yZero_pos : 0 < yZero := by unfold yZero; positivity

lemma epsteinS_inv {y : ℝ} (hy : 0 < y) :
    epsteinS (1 / (4 * y)) = 16 * y ^ 4 * epsteinS y := by
  unfold epsteinS
  rw [← tsum_mul_left]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (-p.1, 2 * p.1 + p.2)
      invFun := fun p => (-p.1, 2 * p.1 + p.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun p => ?_
  have h0 : e p = 0 ↔ p = 0 := by
    constructor
    · intro h
      have h1 : -p.1 = 0 := congrArg Prod.fst h
      have h2 : 2 * p.1 + p.2 = 0 := congrArg Prod.snd h
      exact show p = (0, 0) from Prod.ext (by omega) (by omega)
    · rintro rfl; dsimp [e]; simp
  by_cases hp : p = 0
  · rw [epsteinTerm, if_pos (h0.mpr hp), epsteinTerm, if_pos hp, mul_zero]
  · rw [epsteinTerm, if_neg (mt h0.mp hp), epsteinTerm, if_neg hp]
    dsimp [e]
    have hq : (((-p.1 : ℤ) : ℝ) + ((2 * p.1 + p.2 : ℤ) : ℝ) / 2) ^ 2 +
          (1 / (4 * y) * ((2 * p.1 + p.2 : ℤ) : ℝ)) ^ 2 =
        (1 / (4 * y ^ 2)) * (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y * (p.2 : ℝ)) ^ 2) := by
      push_cast; field_simp [hy.ne']; ring
    rw [hq, mul_inv, mul_pow]
    field_simp [hy.ne']; ring

lemma hEpstein_inv {y : ℝ} (hy : 0 < y) :
    hEpstein (1 / (4 * y)) = 1 / (4 * y ^ 2) * hEpstein y := by
  unfold hEpstein
  rw [epsteinS_inv hy]
  field_simp [hy.ne']; ring

lemma hasDerivAt_epsteinS {y : ℝ} (hy : 0 < y) :
    HasDerivAt epsteinS
      (∑' p : ℤ × ℤ, if p = 0 then (0 : ℝ) else
        -4 * y * (p.2 : ℝ) ^ 2 / (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y * (p.2 : ℝ)) ^ 2) ^ 3) y := by
  have hu : Summable (fun p : ℤ × ℤ => (32 / y) * epsteinTerm (y / 2) p) :=
    (summable_epsteinTerm (by linarith)).mul_left (32 / y)
  exact hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (y / 2) (2 * y)) (y₀ := y) (y := y)
    hu isOpen_Ioo isPreconnected_Ioo
    (g := fun p s => epsteinTerm s p)
    (g' := fun p s => if p = 0 then (0 : ℝ) else
      -4 * s * (p.2 : ℝ) ^ 2 / (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (s * (p.2 : ℝ)) ^ 2) ^ 3)
    (fun p t ht => by
      by_cases hp : p = 0
      · subst hp; simpa [epsteinTerm] using hasDerivAt_const t (0 : ℝ)
      · have hden_pos : 0 < ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (t * (p.2 : ℝ)) ^ 2 := by
          by_cases hp2 : p.2 = 0
          · have hp1 : p.1 ≠ 0 := fun h => hp (Prod.ext h hp2)
            have hp1R : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hp1
            rw [hp2]; simp; positivity
          · have hp2R : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hp2
            have htpos : 0 < t := by linarith [ht.1]
            have : 0 < (t * (p.2 : ℝ)) ^ 2 := by positivity
            linarith [sq_nonneg ((p.1 : ℝ) + (p.2 : ℝ) / 2)]
        have hinner : HasDerivAt (fun s => ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (s * (p.2 : ℝ)) ^ 2)
            (2 * t * (p.2 : ℝ) ^ 2) t :=
          ((hasDerivAt_const t _).add (((hasDerivAt_id t).mul_const (p.2 : ℝ)).pow 2)).congr_deriv
            (by norm_num; ring)
        have hinv := (hinner.inv hden_pos.ne').pow 2
        have hfun : (fun s => epsteinTerm s p) =
            (fun s => (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (s * (p.2 : ℝ)) ^ 2)⁻¹ ^ 2) := by
          funext s; simp [epsteinTerm, hp]
        rw [hfun, if_neg hp]
        exact hinv.congr_deriv (by norm_num; field_simp [hden_pos.ne']; ring))
    (fun p t ht => by
      by_cases hp : p = 0
      · subst hp; simp [epsteinTerm]
      · simp only [if_neg hp, epsteinTerm, Real.norm_eq_abs, abs_div]
        have ht_pos : 0 < t := by linarith [ht.1]
        have hden_ge : ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + ((y / 2) * (p.2 : ℝ)) ^ 2 ≤
            ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (t * (p.2 : ℝ)) ^ 2 := by
          have ht2 : (y / 2) ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
          have hmul : (y / 2) ^ 2 * (p.2 : ℝ) ^ 2 ≤ t ^ 2 * (p.2 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)
          nlinarith
        have hden0_pos : 0 < ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + ((y / 2) * (p.2 : ℝ)) ^ 2 := by
          by_cases hp2 : p.2 = 0
          · have hp1 : p.1 ≠ 0 := fun h => hp (Prod.ext h hp2)
            have hp1R : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hp1
            rw [hp2]; simp; positivity
          · have hp2R : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hp2
            have : 0 < ((y / 2) * (p.2 : ℝ)) ^ 2 := by positivity
            linarith [sq_nonneg ((p.1 : ℝ) + (p.2 : ℝ) / 2)]
        have hden_pos : 0 < ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (t * (p.2 : ℝ)) ^ 2 :=
          lt_of_lt_of_le hden0_pos hden_ge
        have hnum_le : |-4 * t * (p.2 : ℝ) ^ 2| ≤
            (32 / y) * (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (t * (p.2 : ℝ)) ^ 2) := by
          have h1 : |-4 * t * (p.2 : ℝ) ^ 2| = 4 * t * (p.2 : ℝ) ^ 2 := by
            rw [show -4 * t * (p.2 : ℝ) ^ 2 = -(4 * t * (p.2 : ℝ) ^ 2) by ring, abs_neg,
              abs_of_nonneg (by positivity)]
          rw [h1]
          have h2 : (t * (p.2 : ℝ)) ^ 2 ≤ ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (t * (p.2 : ℝ)) ^ 2 :=
            le_add_of_nonneg_left (sq_nonneg _)
          have h3 : 4 * t * (p.2 : ℝ) ^ 2 ≤ (32 / y) * (t * (p.2 : ℝ)) ^ 2 := by
            have : 4 ≤ (32 / y) * t := by
              have := mul_lt_mul_of_pos_left ht.1 (by positivity : (0 : ℝ) < 32 / y)
              have hsimp : (32 / y) * (y / 2) = 16 := by field_simp [hy.ne']; ring
              linarith
            nlinarith [sq_nonneg (p.2 : ℝ)]
          have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 32 / y)
          linarith
        rw [abs_of_pos (pow_pos hden_pos 3)]
        calc |-4 * t * (p.2 : ℝ) ^ 2| / (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (t * (p.2 : ℝ)) ^ 2) ^ 3
            ≤ (32 / y) * (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (t * (p.2 : ℝ)) ^ 2) /
                (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (t * (p.2 : ℝ)) ^ 2) ^ 3 :=
              div_le_div_of_nonneg_right hnum_le (by positivity)
          _ = (32 / y) * ((((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (t * (p.2 : ℝ)) ^ 2) ^ 2)⁻¹ := by
              field_simp [hden_pos.ne']
          _ ≤ (32 / y) * ((((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + ((y / 2) * (p.2 : ℝ)) ^ 2) ^ 2)⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact inv_anti₀ (pow_pos hden0_pos 2) (pow_le_pow_left₀ hden0_pos.le hden_ge 2)
          _ = 32 / y * (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y / 2 * (p.2 : ℝ)) ^ 2)⁻¹ ^ 2 := by
              rw [inv_pow])
    ⟨by linarith, by linarith⟩
    (summable_epsteinTerm hy)
    ⟨by linarith, by linarith⟩

/-- Hexagonal order-3 rotation symmetry: `d/dy (y² * epsteinS y) = 0` at `y = √3 / 2`. -/
lemma hasDerivAt_ySq_epsteinS_hex :
    HasDerivAt (fun y : ℝ => y ^ 2 * epsteinS y) 0 (Real.sqrt 3 / 2) := by
  set y1 : ℝ := Real.sqrt 3 / 2
  have hy1 : 0 < y1 := by positivity
  have hS := hasDerivAt_epsteinS hy1
  have hmul : HasDerivAt (fun y : ℝ => y ^ 2 * epsteinS y)
      (2 * y1 * epsteinS y1 + y1 ^ 2 *
        ∑' p : ℤ × ℤ, if p = 0 then (0 : ℝ) else
          -4 * y1 * (p.2 : ℝ) ^ 2 / (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y1 * (p.2 : ℝ)) ^ 2) ^ 3) y1 :=
    (((hasDerivAt_id y1).pow 2).mul hS).congr_deriv (by dsimp only [Pi.pow_apply, id_eq]; ring)
  have hsum1 : Summable (fun p : ℤ × ℤ => 2 * y1 * epsteinTerm y1 p) :=
    (summable_epsteinTerm hy1).mul_left _
  have hsum2 : Summable (fun p : ℤ × ℤ => y1 ^ 2 * (if p = 0 then (0 : ℝ) else
      -4 * y1 * (p.2 : ℝ) ^ 2 / (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y1 * (p.2 : ℝ)) ^ 2) ^ 3)) := by
    refine Summable.of_norm_bounded ((summable_epsteinTerm hy1).mul_left (4 * y1)) fun p => ?_
    by_cases hp : p = 0
    · subst hp; simp [epsteinTerm]
    · simp only [if_neg hp, epsteinTerm, Real.norm_eq_abs, abs_mul, abs_div]
      have hden_pos : 0 < ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y1 * (p.2 : ℝ)) ^ 2 := by
        by_cases hp2 : p.2 = 0
        · have hp1 : p.1 ≠ 0 := fun h => hp (Prod.ext h hp2)
          have hp1R : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hp1
          rw [hp2]; simp; positivity
        · have hp2R : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hp2
          have : 0 < (y1 * (p.2 : ℝ)) ^ 2 := by positivity
          linarith [sq_nonneg ((p.1 : ℝ) + (p.2 : ℝ) / 2)]
      have hle : (y1 * (p.2 : ℝ)) ^ 2 ≤ ((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y1 * (p.2 : ℝ)) ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
      rw [abs_of_pos (pow_pos hy1 2), abs_of_pos (pow_pos hden_pos 3),
        abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hy1, abs_of_nonneg (sq_nonneg (p.2 : ℝ))]
      calc y1 ^ 2 * (4 * y1 * (p.2 : ℝ) ^ 2 / (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y1 * (p.2 : ℝ)) ^ 2) ^ 3)
          = 4 * y1 * ((y1 * (p.2 : ℝ)) ^ 2 / (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y1 * (p.2 : ℝ)) ^ 2) ^ 3) := by ring
        _ ≤ 4 * y1 * ((((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y1 * (p.2 : ℝ)) ^ 2) /
              (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y1 * (p.2 : ℝ)) ^ 2) ^ 3) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle (by positivity)) (by positivity)
        _ = 4 * y1 * (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y1 * (p.2 : ℝ)) ^ 2)⁻¹ ^ 2 := by
            field_simp [hden_pos.ne']
  let f : ℤ × ℤ → ℝ := fun p =>
    2 * y1 * epsteinTerm y1 p + y1 ^ 2 * (if p = 0 then (0 : ℝ) else
      -4 * y1 * (p.2 : ℝ) ^ 2 / (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y1 * (p.2 : ℝ)) ^ 2) ^ 3)
  have hf_sum : Summable f := hsum1.add hsum2
  let ρ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (-p.2, p.1 + p.2)
      invFun := fun p => (p.1 + p.2, -p.1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  have hrot1 : ∑' p : ℤ × ℤ, f (ρ p) = ∑' p : ℤ × ℤ, f p := Equiv.tsum_eq ρ f
  have hrot2 : ∑' p : ℤ × ℤ, f (ρ (ρ p)) = ∑' p : ℤ × ℤ, f p := Equiv.tsum_eq (ρ.trans ρ) f
  have hsum_rot1 : Summable (fun p => f (ρ p)) := ρ.summable_iff.mpr hf_sum
  have hsum_rot2 : Summable (fun p => f (ρ (ρ p))) := (ρ.trans ρ).summable_iff.mpr hf_sum
  have h3_zero : 3 * (∑' p : ℤ × ℤ, f p) = 0 := by
    calc 3 * (∑' p : ℤ × ℤ, f p)
        = (∑' p : ℤ × ℤ, f p) + (∑' p : ℤ × ℤ, f (ρ p)) + (∑' p : ℤ × ℤ, f (ρ (ρ p))) := by
          rw [hrot1, hrot2]; ring
      _ = ∑' p : ℤ × ℤ, (f p + f (ρ p) + f (ρ (ρ p))) := by
          rw [← hf_sum.tsum_add hsum_rot1, ← (hf_sum.add hsum_rot1).tsum_add hsum_rot2]
      _ = ∑' _p : ℤ × ℤ, (0 : ℝ) := by
          refine tsum_congr fun p => ?_
          have hρ0 : ∀ q : ℤ × ℤ, ρ q = 0 ↔ q = 0 := by
            intro q
            constructor
            · intro h
              have h1 : -q.2 = 0 := congrArg Prod.fst h
              have h2 : q.1 + q.2 = 0 := congrArg Prod.snd h
              exact show q = (0, 0) from Prod.ext (by omega) (by omega)
            · rintro rfl; dsimp [ρ]; simp
          have hρ20 : ρ (ρ p) = 0 ↔ p = 0 := (hρ0 (ρ p)).trans (hρ0 p)
          by_cases hp : p = 0
          · have h1 := (hρ0 p).mpr hp
            have h2 := hρ20.mpr hp
            simp only [f, epsteinTerm, if_pos hp, if_pos h1, if_pos h2]; ring
          · have h1 := mt (hρ0 p).mp hp
            have h2 := mt hρ20.mp hp
            dsimp [f]
            simp only [epsteinTerm, if_neg hp, if_neg h1, if_neg h2]
            have hy1_sq : y1 ^ 2 = 3 / 4 := by
              dsimp [y1]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
            have hQ : ∀ q : ℤ × ℤ, ((q.1 : ℝ) + (q.2 : ℝ) / 2) ^ 2 + (y1 * (q.2 : ℝ)) ^ 2 =
                (q.1 : ℝ) ^ 2 + (q.1 : ℝ) * (q.2 : ℝ) + (q.2 : ℝ) ^ 2 := by
              intro q; rw [mul_pow, hy1_sq]; ring
            have hQ1 : ((ρ p).1 : ℝ) ^ 2 + ((ρ p).1 : ℝ) * ((ρ p).2 : ℝ) + ((ρ p).2 : ℝ) ^ 2 =
                (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
              dsimp [ρ]; push_cast; ring
            have hQ2 : ((ρ (ρ p)).1 : ℝ) ^ 2 + ((ρ (ρ p)).1 : ℝ) * ((ρ (ρ p)).2 : ℝ) + ((ρ (ρ p)).2 : ℝ) ^ 2 =
                (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
              dsimp [ρ]; push_cast; ring
            have hQpos : 0 < (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
              rw [← hQ p]
              by_cases hp2 : p.2 = 0
              · have hp1 : p.1 ≠ 0 := fun h => hp (Prod.ext h hp2)
                have hp1R : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hp1
                rw [hp2]; simp; positivity
              · have hp2R : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hp2
                have : 0 < (y1 * (p.2 : ℝ)) ^ 2 := by positivity
                linarith [sq_nonneg ((p.1 : ℝ) + (p.2 : ℝ) / 2)]
            rw [hQ p, hQ (ρ p), hQ (ρ (ρ p)), hQ1, hQ2]
            have hQne : (p.1 : ℝ) ^ 2 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 ≠ 0 := hQpos.ne'
            dsimp [ρ]; push_cast
            field_simp [hQne]
            rw [hy1_sq]; ring
      _ = 0 := tsum_zero
  have hf_zero : ∑' p : ℤ × ℤ, f p = 0 := by linarith
  have hval_eq : 2 * y1 * epsteinS y1 + y1 ^ 2 *
      ∑' p : ℤ × ℤ, (if p = 0 then (0 : ℝ) else
        -4 * y1 * (p.2 : ℝ) ^ 2 / (((p.1 : ℝ) + (p.2 : ℝ) / 2) ^ 2 + (y1 * (p.2 : ℝ)) ^ 2) ^ 3) = 0 := by
    unfold epsteinS
    rw [← tsum_mul_left, ← tsum_mul_left, ← hsum1.tsum_add hsum2]
    exact hf_zero
  exact hmul.congr_deriv hval_eq

/-- Key boundary conditions at `y_* = 1 / (2 * √3)`: `LPsi y_* = 0` and `d2Psi y_* = 0`. -/
theorem LPsi_yStar_eq_zero : LPsi yStar = 0 := by
  rw [LPsi_eq_hEpstein yStar_pos]
  have h3 : 3 * yStar = 1 / (4 * yStar) := by
    unfold yStar
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]; linarith
  have h4 : 1 / (4 * yStar ^ 2) = 3 := by
    unfold yStar
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]; linarith
  rw [h3, hEpstein_inv yStar_pos, h4]; ring

theorem d2Psi_yStar_eq_zero : d2Psi yStar = 0 := by
  have hyS := yStar_pos
  have h3 : 3 * yStar = Real.sqrt 3 / 2 := by
    unfold yStar
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]; linarith
  have hinv_pt : 1 / (4 * yStar) = 3 * yStar := by
    rw [h3]; unfold yStar
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]; linarith
  have h4 : 1 / (4 * yStar ^ 2) = 3 := by
    unfold yStar
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hne]; linarith
  have hdh : ∀ y : ℝ, 0 < y → ∃ d : ℝ, HasDerivAt hEpstein d y := fun y hy => by
    have h := ((hasDerivAt_id y).pow 3).mul (hasDerivAt_epsteinS hy)
    exact ⟨_, h⟩
  rcases hdh yStar hyS with ⟨d1, hd1⟩
  rcases hdh (3 * yStar) (by linarith) with ⟨d3, hd3⟩
  have hd3_eq : d3 = hEpstein (3 * yStar) / (3 * yStar) := by
    have hprod : HasDerivAt (fun y : ℝ => y * (y ^ 2 * epsteinS y))
        (1 * ((3 * yStar) ^ 2 * epsteinS (3 * yStar)) + (3 * yStar) * 0) (3 * yStar) := by
      have hhex := hasDerivAt_ySq_epsteinS_hex
      rw [← h3] at hhex
      exact (hasDerivAt_id (3 * yStar)).mul hhex
    have hsame : (fun y : ℝ => y * (y ^ 2 * epsteinS y)) = hEpstein := by
      funext y; unfold hEpstein; ring
    rw [hsame] at hprod
    have huniq := hd3.unique hprod
    unfold hEpstein
    field_simp [hyS.ne']
    linarith
  have hL_deriv : HasDerivAt (fun y : ℝ => hEpstein (1 / (4 * y))) (-3 * d3) yStar := by
    have hinv_d : HasDerivAt (fun y : ℝ => 1 / (4 * y)) (-1 / (4 * yStar ^ 2)) yStar := by
      have h1 : HasDerivAt (fun y : ℝ => 4 * y) 4 yStar := by
        simpa using (hasDerivAt_id yStar).const_mul 4
      exact ((hasDerivAt_const yStar (1 : ℝ)).div h1 (by positivity)).congr_deriv (by
        field_simp [hyS.ne']; ring)
    have hcomp := (hinv_pt ▸ hd3).comp yStar hinv_d
    exact hcomp.congr_deriv (by
      rw [show -1 / (4 * yStar ^ 2) = -(1 / (4 * yStar ^ 2)) by ring, h4]; ring)
  have hR_deriv : HasDerivAt (fun y : ℝ => 1 / (4 * y ^ 2) * hEpstein y)
      (-(6 / yStar) * hEpstein yStar + 3 * d1) yStar := by
    have hfac_d : HasDerivAt (fun y : ℝ => 1 / (4 * y ^ 2)) (-(1 / (2 * yStar ^ 3))) yStar := by
      have h1 : HasDerivAt (fun y : ℝ => 4 * y ^ 2) (8 * yStar) yStar :=
        (((hasDerivAt_id yStar).pow 2).const_mul 4).congr_deriv (by norm_num; ring)
      exact ((hasDerivAt_const yStar (1 : ℝ)).div h1 (by positivity)).congr_deriv (by
        field_simp [hyS.ne']; ring)
    exact (hfac_d.mul hd1).congr_deriv (by
      have h6 : -(1 / (2 * yStar ^ 3)) = -(6 / yStar) := by
        have : 1 / (2 * yStar ^ 3) = 2 / yStar * (1 / (4 * yStar ^ 2)) := by field_simp [hyS.ne']; ring
        rw [this, h4]; ring
      rw [h6, h4])
  have heq_nhds : (fun y : ℝ => 1 / (4 * y ^ 2) * hEpstein y) =ᶠ[nhds yStar]
      (fun y : ℝ => hEpstein (1 / (4 * y))) := by
    filter_upwards [lt_mem_nhds hyS] with y hy
    exact (hEpstein_inv hy).symm
  have hrel : -3 * d3 = -(6 / yStar) * hEpstein yStar + 3 * d1 :=
    (hL_deriv.congr_of_eventuallyEq heq_nhds).unique hR_deriv
  have hh3 : hEpstein (3 * yStar) = 3 * hEpstein yStar := by
    rw [← hinv_pt, hEpstein_inv hyS, h4]
  have hd3_val : d3 = hEpstein yStar / yStar := by
    rw [hd3_eq, hh3]; field_simp [hyS.ne']
  have hd1_eq_d3 : d1 = d3 := by
    rw [hd3_val] at hrel ⊢
    field_simp [hyS.ne'] at hrel ⊢
    linarith
  have hLPsi_d1 : HasDerivAt LPsi (-yStar * d2Psi yStar) yStar := hasDerivAt_LPsi hyS
  have hLPsi_d2 : HasDerivAt (fun y => 5 / Real.pi * (hEpstein (3 * y) - 3 * hEpstein y))
      (5 / Real.pi * (3 * d3 - 3 * d1)) yStar := by
    have h3d : HasDerivAt (fun y : ℝ => hEpstein (3 * y)) (d3 * 3) yStar :=
      hd3.comp yStar (by simpa using (hasDerivAt_id yStar).const_mul 3)
    exact ((h3d.sub (hd1.const_mul 3)).const_mul (5 / Real.pi)).congr_deriv (by ring)
  have hLPsi_eq : (fun y => 5 / Real.pi * (hEpstein (3 * y) - 3 * hEpstein y)) =ᶠ[nhds yStar] LPsi := by
    filter_upwards [lt_mem_nhds hyS] with y hy
    exact (LPsi_eq_hEpstein hy).symm
  have hd_uniq := (hLPsi_d1.congr_of_eventuallyEq hLPsi_eq).unique hLPsi_d2
  rw [hd1_eq_d3] at hd_uniq
  have hzero : -yStar * d2Psi yStar = 0 := by linarith
  have hne : -yStar ≠ 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left hne

/-- Exact evaluation of `LPsi` at `y_0 = √11 / 6`. -/
theorem LPsi_yZero_eq :
    -192 * Real.sqrt 3 / Real.pi * LPsi yZero =
      320 * (11 / 3 * Real.sqrt 33 * LNeg11 - 27 * LNeg3) := by
  rw [LPsi_eq_hEpstein yZero_pos]
  unfold hEpstein yZero
  have h3y : 3 * (Real.sqrt 11 / 6) = Real.sqrt 11 / 2 := by ring
  rw [h3y, epsteinS_sqrt11_div_two, epsteinS_sqrt11_div_six]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hsq33 : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hsq33_ne : Real.sqrt 33 ≠ 0 := by positivity
  have hsq11_cube : Real.sqrt 11 ^ 3 = 11 * Real.sqrt 11 := by rw [pow_succ, hsq11]
  have h3_11 : Real.sqrt 3 * Real.sqrt 11 ^ 3 = 11 * Real.sqrt 33 := by
    rw [hsq11_cube]; linear_combination 11 * hsq33
  field_simp [hpi, hsq33_ne]
  ring_nf
  rw [show Real.sqrt 3 * Real.sqrt 11 ^ 3 = 11 * Real.sqrt 33 from h3_11]
  ring_nf
end

section
open UpperHalfPlane ModularForm EisensteinSeries Derivative
open scoped Manifold ModularForm Pointwise

/-- The level-1 modular group inside `GL₂(ℝ)`. -/
abbrev SL2Z_GL : Subgroup (GL (Fin 2) ℝ) :=
  (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ).range

/-- The congruence subgroup `Γ₀(3)` inside `GL₂(ℝ)`. -/
abbrev Gamma0_3 : Subgroup (GL (Fin 2) ℝ) :=
  Subgroup.map (Matrix.SpecialLinearGroup.mapGL (R := ℤ) ℝ) (CongruenceSubgroup.Gamma0 3)

lemma Gamma0_3_le_SL2Z : Gamma0_3 ≤ SL2Z_GL := by
  rintro g ⟨γ, _, rfl⟩
  exact ⟨γ, rfl⟩

lemma one_mem_strictPeriods_Gamma0_3 : (1 : ℝ) ∈ Gamma0_3.strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples 1

lemma isCusp_infty_Gamma0_3 : IsCusp OnePoint.infty Gamma0_3 :=
  Subgroup.isCusp_of_mem_strictPeriods (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_Gamma0_3

instance : Fact (IsCusp OnePoint.infty Gamma0_3) := ⟨isCusp_infty_Gamma0_3⟩

instance : Fact (IsCusp OnePoint.infty SL2Z_GL) :=
  ⟨Subgroup.isCusp_of_mem_strictPeriods (by norm_num : (0 : ℝ) < 1) one_mem_strictPeriods_SL⟩

lemma mapGL_entry (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (γ i j : ℝ) := rfl

lemma mapGL_det (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.mapGL ℝ γ) : ℝ) = 1 := by
  have hdet := γ.prop
  simp only [Matrix.det_fin_two] at hdet
  change (Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det = 1
  rw [Matrix.det_fin_two]
  simp only [mapGL_entry]
  exact_mod_cast hdet

lemma mapGL_denom (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) :
    UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) z =
      (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom, mapGL_entry]

lemma slash_mapGL_eq_SL_slash (k : ℤ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (f : UpperHalfPlane → ℂ) :
    SlashAction.map k (Matrix.SpecialLinearGroup.mapGL ℝ γ) f = SlashAction.map k γ f :=
  (ModularForm.SL_slash f γ).symm

lemma slash_mapGL_apply (k : ℤ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (f : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) :
    SlashAction.map k (Matrix.SpecialLinearGroup.mapGL ℝ γ) f τ =
      f (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ) *
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (τ : ℂ) ^ (-k) := by
  rw [ModularForm.slash_def]
  have hdet : (Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.mapGL ℝ γ) : ℝ) = 1 :=
    mapGL_det γ
  dsimp only
  rw [hdet]
  simp [UpperHalfPlane.σ]

lemma slash_SL2Z_apply (k : ℤ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (f : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) :
    SlashAction.map k γ f τ =
      f (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ) *
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (τ : ℂ) ^ (-k) := by
  rw [← slash_mapGL_eq_SL_slash]
  exact slash_mapGL_apply k γ f τ

/-- Multiply an upper half-plane point by `3`. -/
def mulThree (τ : UpperHalfPlane) : UpperHalfPlane :=
  ⟨3 * (τ : ℂ), by simp; linarith [τ.im_pos]⟩

@[simp]
lemma coe_mulThree (τ : UpperHalfPlane) : (mulThree τ : ℂ) = 3 * (τ : ℂ) := rfl

@[simp]
lemma im_mulThree (τ : UpperHalfPlane) : (mulThree τ).im = 3 * τ.im := by
  change (3 * (τ : ℂ)).im = 3 * τ.im
  simp

/-- The matrix `diag(3, 1)` in `GL₂(ℝ)`. -/
noncomputable def diag3 : GL (Fin 2) ℝ where
  val := !![(3 : ℝ), 0; 0, 1]
  inv := !![(3 : ℝ)⁻¹, 0; 0, 1]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]

lemma det_diag3 : (Matrix.GeneralLinearGroup.det diag3 : ℝ) = 3 := by
  simp [diag3, Matrix.GeneralLinearGroup.det, Matrix.det_fin_two]

lemma diag3_smul (τ : UpperHalfPlane) : diag3 • τ = mulThree τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul]
  simp [UpperHalfPlane.σ, UpperHalfPlane.num, UpperHalfPlane.denom, diag3, mulThree]

lemma slash_diag3_apply (k : ℤ) (f : UpperHalfPlane → ℂ) (τ : UpperHalfPlane) :
    SlashAction.map k diag3 f τ = f (mulThree τ) * (3 : ℂ) ^ (k - 1) := by
  rw [ModularForm.slash_def]
  dsimp only
  have hdet : (Matrix.GeneralLinearGroup.det diag3 : ℝ) = 3 := det_diag3
  have hden : UpperHalfPlane.denom diag3 (τ : ℂ) = 1 := by
    simp [UpperHalfPlane.denom, diag3]
  rw [diag3_smul, hden, one_zpow, mul_one]
  simp [UpperHalfPlane.σ, hdet]

lemma Gamma0_3_le_conj_SL2Z : Gamma0_3 ≤ ConjAct.toConjAct diag3⁻¹ • SL2Z_GL := by
  rintro g ⟨γ, hγ, rfl⟩
  have hdiv : (3 : ℤ) ∣ γ 1 0 := by
    change γ ∈ CongruenceSubgroup.Gamma0 3 at hγ
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 3).mp hγ
  rcases hdiv with ⟨c, hc⟩
  let γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![γ 0 0, 3 * γ 0 1; c, γ 1 1], by
      have hdet := γ.prop
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hdet ⊢
      rw [hc] at hdet; linarith⟩
  have hconj : diag3 * Matrix.SpecialLinearGroup.mapGL ℝ γ =
      Matrix.SpecialLinearGroup.mapGL ℝ γ' * diag3 := by
    ext i j
    change ((diag3.val * (Matrix.SpecialLinearGroup.mapGL ℝ γ).val) i j) =
      (((Matrix.SpecialLinearGroup.mapGL ℝ γ').val * diag3.val) i j)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mapGL_entry]
    fin_cases i <;> fin_cases j <;> simp [diag3, γ', hc] <;> ring
  refine ⟨Matrix.SpecialLinearGroup.mapGL ℝ γ', ⟨γ', rfl⟩, ?_⟩
  change diag3⁻¹ * Matrix.SpecialLinearGroup.mapGL ℝ γ' * diag3 =
    Matrix.SpecialLinearGroup.mapGL ℝ γ
  rw [mul_assoc, ← hconj]
  group

/-- Restrict a modular form to a subgroup. -/
def restrictSubgroup {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (h : Γ₁ ≤ Γ₂) (f : ModularForm Γ₂ k) : ModularForm Γ₁ k where
  toSlashInvariantForm :=
    { toFun := f.toFun
      slash_action_eq' := fun γ hγ => f.slash_action_eq' γ (h hγ) }
  holo' := f.holo'
  bdd_at_cusps' := fun hc => f.bdd_at_cusps' (hc.mono h)

@[simp]
lemma restrictSubgroup_apply {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (h : Γ₁ ≤ Γ₂) (f : ModularForm Γ₂ k) (τ : UpperHalfPlane) :
    restrictSubgroup h f τ = f τ := rfl

/-- Restrict a level-1 modular form to `Γ₀(3)`. -/
def restrictGamma0_3 {k : ℤ} (f : ModularForm SL2Z_GL k) : ModularForm Gamma0_3 k :=
  restrictSubgroup Gamma0_3_le_SL2Z f

@[simp]
lemma restrictGamma0_3_apply {k : ℤ} (f : ModularForm SL2Z_GL k) (τ : UpperHalfPlane) :
    restrictGamma0_3 f τ = f τ := rfl

/-- Lift `f : ModularForm SL2Z_GL k` to `τ ↦ f (3τ)` in `ModularForm Gamma0_3 k`. -/
noncomputable def scale3 {k : ℤ} (f : ModularForm SL2Z_GL k) : ModularForm Gamma0_3 k :=
  ((3 : ℂ) ^ (1 - k)) • restrictSubgroup Gamma0_3_le_conj_SL2Z (ModularForm.translate f diag3)

@[simp]
lemma scale3_apply {k : ℤ} (f : ModularForm SL2Z_GL k) (τ : UpperHalfPlane) :
    scale3 f τ = f (mulThree τ) := by
  unfold scale3
  rw [FunLike.coe_smul]
  change (3 : ℂ) ^ (1 - k) * (ModularForm.translate f diag3 τ) = f (mulThree τ)
  rw [ModularForm.coe_translate, slash_diag3_apply]
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  calc (3 : ℂ) ^ (1 - k) * (f (mulThree τ) * (3 : ℂ) ^ (k - 1))
      = f (mulThree τ) * ((3 : ℂ) ^ (1 - k) * (3 : ℂ) ^ (k - 1)) := by ring
    _ = f (mulThree τ) * (3 : ℂ) ^ ((1 - k) + (k - 1)) := by rw [← zpow_add₀ h3]
    _ = f (mulThree τ) := by simp

/-! ### Part 2: `a₂(τ) = (3 E₂(3τ) - E₂(τ)) / 2` as a weight-2 modular form on `Γ₀(3)` -/

/-- The weight-2 modular form `a₂(τ) = (3 E₂(3τ) - E₂(τ)) / 2` on `Γ₀(3)`. -/
noncomputable def a2Fun (τ : UpperHalfPlane) : ℂ :=
  (3 * EisensteinSeries.E2 (mulThree τ) - EisensteinSeries.E2 τ) / 2

lemma isBoundedAtImInfty_D2 (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    UpperHalfPlane.IsBoundedAtImInfty (EisensteinSeries.D2 γ) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  by_cases hc : γ 1 0 = 0
  · refine ⟨0, 1, fun z _ => ?_⟩
    simp [EisensteinSeries.D2, hc]
  · refine ⟨2 * Real.pi, 1, fun z hz => ?_⟩
    have hcR : (γ 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
    have hden_im : (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (z : ℂ)).im =
        (γ 1 0 : ℝ) * z.im := by
      rw [mapGL_denom]; simp
    have hden_ge : |(γ 1 0 : ℝ)| * z.im ≤
        ‖UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (z : ℂ)‖ := by
      calc |(γ 1 0 : ℝ)| * z.im = |(γ 1 0 : ℝ) * z.im| := by
            rw [abs_mul, abs_of_pos z.im_pos]
        _ = |(UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (z : ℂ)).im| := by
            rw [hden_im]
        _ ≤ ‖UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (z : ℂ)‖ :=
            Complex.abs_im_le_norm _
    have hc_abs : (0 : ℝ) < |(γ 1 0 : ℝ)| := abs_pos.mpr hcR
    have hden_ge2 : |(γ 1 0 : ℝ)| ≤
        ‖UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (z : ℂ)‖ :=
      le_trans (le_mul_of_one_le_right hc_abs.le hz) hden_ge
    change ‖2 * ↑Real.pi * Complex.I * ↑(γ 1 0) /
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (z : ℂ)‖ ≤ 2 * Real.pi
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast]
    rw [div_le_iff₀ (lt_of_lt_of_le hc_abs hden_ge2)]
    exact mul_le_mul_of_nonneg_left hden_ge2 (by positivity)

private lemma isBoundedAtImInfty_slash_E2 (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    UpperHalfPlane.IsBoundedAtImInfty (SlashAction.map (2 : ℤ) γ EisensteinSeries.E2) := by
  rw [EisensteinSeries.E2_slash_action γ]
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  obtain ⟨M1, A1, h1⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp EisensteinSeries.isBoundedAtImInfty_E2
  obtain ⟨M2, A2, h2⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp (isBoundedAtImInfty_D2 γ)
  set c : ℂ := 1 / (2 * riemannZeta 2)
  refine ⟨M1 + ‖c‖ * M2, max A1 A2, fun z hz => ?_⟩
  change ‖EisensteinSeries.E2 z - c * EisensteinSeries.D2 γ z‖ ≤ M1 + ‖c‖ * M2
  calc ‖EisensteinSeries.E2 z - c * EisensteinSeries.D2 γ z‖
      ≤ ‖EisensteinSeries.E2 z‖ + ‖c * EisensteinSeries.D2 γ z‖ := norm_sub_le _ _
    _ = ‖EisensteinSeries.E2 z‖ + ‖c‖ * ‖EisensteinSeries.D2 γ z‖ := by rw [norm_mul]
    _ ≤ M1 + ‖c‖ * M2 := add_le_add (h1 z (le_of_max_le_left hz))
        (mul_le_mul_of_nonneg_left (h2 z (le_of_max_le_right hz)) (norm_nonneg _))

private lemma isBoundedAtImInfty_slash_upperTri {f : UpperHalfPlane → ℂ} {k : ℤ}
    (hf : UpperHalfPlane.IsBoundedAtImInfty f)
    {u : GL (Fin 2) ℝ} (hu10 : (u : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0)
    (hu00 : 0 < (u : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
    (hu11 : 0 < (u : Matrix (Fin 2) (Fin 2) ℝ) 1 1) :
    UpperHalfPlane.IsBoundedAtImInfty (SlashAction.map k u f) := by
  obtain ⟨M, A, hM⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hf
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  have hdet_val : (u : Matrix (Fin 2) (Fin 2) ℝ).det =
      (u : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (u : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
    simp [Matrix.det_fin_two, hu10]
  have hdet_pos : 0 < (u : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [hdet_val]; positivity
  have hσ_eq : UpperHalfPlane.σ u = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold UpperHalfPlane.σ
    exact if_pos hdet_pos
  set scale : ℝ := ‖((|(Matrix.GeneralLinearGroup.det u : ℝ)| : ℝ) : ℂ) ^ (k - 1) *
    ((u : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) ^ (-k)‖
  refine ⟨M * scale, max 1 (A * (u : Matrix (Fin 2) (Fin 2) ℝ) 1 1 / (u : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
    fun z hz => ?_⟩
  rw [ModularForm.slash_def]
  have hden : UpperHalfPlane.denom u (z : ℂ) = ((u : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) := by
    simp [UpperHalfPlane.denom, hu10]
  have hsmul_im : (u • z).im = (u : Matrix (Fin 2) (Fin 2) ℝ) 0 0 /
      (u : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * z.im := by
    have hcoe : ((u • z : UpperHalfPlane) : ℂ) =
        (((u : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * (z : ℂ) +
          ((u : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ)) /
        ((u : Matrix (Fin 2) (Fin 2) ℝ) 1 1 : ℂ) := by
      rw [UpperHalfPlane.coe_smul, hσ_eq, ContinuousAlgEquiv.refl_apply, hden]
      simp [UpperHalfPlane.num]
    change ((u • z : UpperHalfPlane) : ℂ).im = _
    rw [hcoe, Complex.div_ofReal_im]
    simp [div_mul_eq_mul_div]
  have huz_im : A ≤ (u • z).im := by
    rw [hsmul_im]
    have hz2 : A * (u : Matrix (Fin 2) (Fin 2) ℝ) 1 1 / (u : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≤ z.im :=
      le_of_max_le_right hz
    have hmul := mul_le_mul_of_nonneg_left hz2 (div_nonneg hu00.le hu11.le)
    have hsimp : (u : Matrix (Fin 2) (Fin 2) ℝ) 0 0 / (u : Matrix (Fin 2) (Fin 2) ℝ) 1 1 *
        (A * (u : Matrix (Fin 2) (Fin 2) ℝ) 1 1 / (u : Matrix (Fin 2) (Fin 2) ℝ) 0 0) = A := by
      field_simp [hu00.ne', hu11.ne']
    linarith
  dsimp only
  rw [hσ_eq, ContinuousAlgEquiv.refl_apply, hden, mul_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_right (hM (u • z) huz_im) (norm_nonneg _)

/-- Every `diag3 * g` (`g ∈ SL₂(ℤ)`) factors as `h * u` with `h ∈ SL₂(ℤ)` and `u` upper triangular
with positive diagonal entries. -/
private lemma exists_SL2Z_mul_upperTri (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ (h : Matrix.SpecialLinearGroup (Fin 2) ℤ) (u : GL (Fin 2) ℝ),
      diag3 * Matrix.SpecialLinearGroup.mapGL ℝ g = Matrix.SpecialLinearGroup.mapGL ℝ h * u ∧
      (u : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
      0 < (u : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∧
      0 < (u : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
  by_cases hdiv : (3 : ℤ) ∣ g 1 0
  · rcases hdiv with ⟨c', hc'⟩
    let h : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      ⟨!![g 0 0, 3 * g 0 1; c', g 1 1], by
        have hdet := g.prop
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at hdet ⊢
        rw [hc'] at hdet; linarith⟩
    refine ⟨h, diag3, ?_, by simp [diag3], by simp [diag3], by simp [diag3]⟩
    ext i j
    change ((diag3.val * (Matrix.SpecialLinearGroup.mapGL ℝ g).val) i j) =
      (((Matrix.SpecialLinearGroup.mapGL ℝ h).val * diag3.val) i j)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mapGL_entry]
    fin_cases i <;> fin_cases j <;> simp [diag3, h, hc'] <;> ring
  · have hcop_ac : IsCoprime (g 0 0) (g 1 0) := by
      refine ⟨g 1 1, -g 0 1, ?_⟩
      have hdet := g.prop
      simp only [Matrix.det_fin_two] at hdet; linarith
    have hcop_3c : IsCoprime (3 : ℤ) (g 1 0) := by
      have hp : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact hp.coprime_iff_not_dvd.mpr hdiv
    have hcop : IsCoprime (3 * g 0 0) (g 1 0) := hcop_3c.mul_left hcop_ac
    rcases hcop with ⟨x, y, hxy⟩
    let h : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      ⟨!![3 * g 0 0, -y; g 1 0, x], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linarith⟩
    set q : ℝ := ((3 * g 0 1 * x + g 1 1 * y : ℤ) : ℝ)
    let u : GL (Fin 2) ℝ :=
      { val := !![(1 : ℝ), q; 0, 3]
        inv := !![(1 : ℝ), -q / 3; 0, (3 : ℝ)⁻¹]
        val_inv := by ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply]; try ring)
        inv_val := by ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply]; try ring) }
    refine ⟨h, u, ?_, by simp [u], by simp [u], by simp [u]⟩
    have hdet : (g 0 0 : ℝ) * (g 1 1 : ℝ) - (g 0 1 : ℝ) * (g 1 0 : ℝ) = 1 := by
      have := g.prop; simp only [Matrix.det_fin_two] at this; exact_mod_cast this
    have hxyR : (x : ℝ) * (3 * (g 0 0 : ℝ)) + (y : ℝ) * (g 1 0 : ℝ) = 1 := by exact_mod_cast hxy
    ext i j
    change ((diag3.val * (Matrix.SpecialLinearGroup.mapGL ℝ g).val) i j) =
      (((Matrix.SpecialLinearGroup.mapGL ℝ h).val * u.val) i j)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mapGL_entry]
    fin_cases i <;> fin_cases j <;> simp [diag3, h, u, q]
    · linear_combination -3 * (g 0 1 : ℝ) * hxyR - 3 * (y : ℝ) * hdet
    · linear_combination -(g 1 1 : ℝ) * hxyR + 3 * (x : ℝ) * hdet

lemma a2Fun_slash_eq {g : GL (Fin 2) ℝ} (hg : g ∈ Gamma0_3) :
    SlashAction.map (2 : ℤ) g a2Fun = a2Fun := by
  rcases hg with ⟨γ, hγ, rfl⟩
  have hdiv : (3 : ℤ) ∣ γ 1 0 := by
    change γ ∈ CongruenceSubgroup.Gamma0 3 at hγ
    rw [CongruenceSubgroup.Gamma0_mem] at hγ
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 3).mp hγ
  rcases hdiv with ⟨c, hc⟩
  let γ' : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨!![γ 0 0, 3 * γ 0 1; c, γ 1 1], by
      have hdet := γ.prop
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hdet ⊢
      rw [hc] at hdet; linarith⟩
  have hconj : diag3 * Matrix.SpecialLinearGroup.mapGL ℝ γ =
      Matrix.SpecialLinearGroup.mapGL ℝ γ' * diag3 := by
    ext i j
    change ((diag3.val * (Matrix.SpecialLinearGroup.mapGL ℝ γ).val) i j) =
      (((Matrix.SpecialLinearGroup.mapGL ℝ γ').val * diag3.val) i j)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, mapGL_entry]
    fin_cases i <;> fin_cases j <;> simp [diag3, γ', hc] <;> ring
  funext τ
  have h1 : EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ) *
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (τ : ℂ) ^ (-2 : ℤ) =
      EisensteinSeries.E2 τ - 1 / (2 * riemannZeta 2) * EisensteinSeries.D2 γ τ := by
    have := congrFun (EisensteinSeries.E2_slash_action γ) τ
    rwa [slash_SL2Z_apply] at this
  have h2 : EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ γ' • mulThree τ) *
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ') (mulThree τ : ℂ) ^ (-2 : ℤ) =
      EisensteinSeries.E2 (mulThree τ) - 1 / (2 * riemannZeta 2) * EisensteinSeries.D2 γ' (mulThree τ) := by
    have := congrFun (EisensteinSeries.E2_slash_action γ') (mulThree τ)
    rwa [slash_SL2Z_apply] at this
  have hsmul : mulThree (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ) =
      Matrix.SpecialLinearGroup.mapGL ℝ γ' • mulThree τ := by
    rw [← diag3_smul, ← diag3_smul, ← mul_smul, ← mul_smul, hconj]
  have hden_eq : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ') (mulThree τ : ℂ) =
      UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (τ : ℂ) := by
    rw [mapGL_denom, mapGL_denom, coe_mulThree]
    have hcC : (γ 1 0 : ℂ) = 3 * (c : ℂ) := by exact_mod_cast hc
    have hγ'10 : (γ' 1 0 : ℂ) = (c : ℂ) := by simp [γ']
    have hγ'11 : (γ' 1 1 : ℂ) = (γ 1 1 : ℂ) := by simp [γ']
    rw [hcC, hγ'10, hγ'11]; ring
  have hD2_eq : 3 * EisensteinSeries.D2 γ' (mulThree τ) = EisensteinSeries.D2 γ τ := by
    simp only [EisensteinSeries.D2]
    change 3 * (2 * ↑Real.pi * Complex.I * ↑(γ' 1 0) /
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ') (mulThree τ : ℂ)) =
      2 * ↑Real.pi * Complex.I * ↑(γ 1 0) /
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (τ : ℂ)
    rw [hden_eq]
    have hγ'10 : (γ' 1 0 : ℂ) = (c : ℂ) := by simp [γ']
    have hγ10 : (γ 1 0 : ℂ) = 3 * (c : ℂ) := by exact_mod_cast hc
    rw [hγ'10, hγ10]; ring
  rw [slash_mapGL_apply]
  dsimp only [a2Fun]
  rw [hsmul]
  rw [hden_eq] at h2
  calc (3 * EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ γ' • mulThree τ) -
          EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ)) / 2 *
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (τ : ℂ) ^ (-2 : ℤ)
      = (3 * (EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ γ' • mulThree τ) *
          UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (τ : ℂ) ^ (-2 : ℤ)) -
        EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ) *
          UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (τ : ℂ) ^ (-2 : ℤ)) / 2 := by ring
    _ = (3 * (EisensteinSeries.E2 (mulThree τ) -
          1 / (2 * riemannZeta 2) * EisensteinSeries.D2 γ' (mulThree τ)) -
        (EisensteinSeries.E2 τ - 1 / (2 * riemannZeta 2) * EisensteinSeries.D2 γ τ)) / 2 := by
        rw [h2, h1]
    _ = (3 * EisensteinSeries.E2 (mulThree τ) - EisensteinSeries.E2 τ) / 2 := by
        linear_combination -(1 / (4 * riemannZeta 2)) * hD2_eq

lemma mdifferentiable_a2Fun : MDiff a2Fun := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hE2 : DifferentiableOn ℂ (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
  have h3 : DifferentiableOn ℂ (fun z : ℂ => (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) (3 * z))
      {z | 0 < z.im} := by
    refine hE2.comp (differentiableOn_const 3 |>.mul differentiableOn_id) fun z hz => ?_
    simp only [Set.mem_ofPred_eq] at hz ⊢
    simp; linarith
  have hEq : Set.EqOn (a2Fun ∘ UpperHalfPlane.ofComplex)
      (fun z => (3 * (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) (3 * z) -
        (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) z) / 2) {z | 0 < z.im} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    have h3z : 0 < (3 * z).im := by simp; linarith
    have hof1 : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
    have hof2 : UpperHalfPlane.ofComplex (3 * z) = mulThree ⟨z, hz⟩ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos h3z]; rfl
    simp only [Function.comp_apply, a2Fun, hof1, hof2]
  exact (((differentiableOn_const 3 |>.mul h3).sub hE2).div_const 2).congr hEq

/-- `a₂(τ) = (3 E₂(3τ) - E₂(τ)) / 2` packaged as a `ModularForm Gamma0_3 2`. -/
noncomputable def a2MF : ModularForm Gamma0_3 2 where
  toSlashInvariantForm :=
    { toFun := a2Fun
      slash_action_eq' := fun _ hg => a2Fun_slash_eq hg }
  holo' := mdifferentiable_a2Fun
  bdd_at_cusps' := by
    intro c hc
    have hc1 : IsCusp c SL2Z_GL := hc.mono Gamma0_3_le_SL2Z
    rcases isCusp_SL2Z_iff'.mp hc1 with ⟨g, rfl⟩
    rw [OnePoint.isBoundedAt_iff (g := Matrix.SpecialLinearGroup.mapGL ℝ g) rfl]
    obtain ⟨h, u, hfact, hu10, hu00, hu11⟩ := exists_SL2Z_mul_upperTri g
    have hb1 : UpperHalfPlane.IsBoundedAtImInfty (SlashAction.map (2 : ℤ) g EisensteinSeries.E2) :=
      isBoundedAtImInfty_slash_E2 g
    have hb2 : UpperHalfPlane.IsBoundedAtImInfty
        (SlashAction.map (2 : ℤ) (diag3 * Matrix.SpecialLinearGroup.mapGL ℝ g) EisensteinSeries.E2) := by
      rw [hfact, SlashAction.slash_mul]
      have hh : UpperHalfPlane.IsBoundedAtImInfty
          (SlashAction.map (2 : ℤ) (Matrix.SpecialLinearGroup.mapGL ℝ h) EisensteinSeries.E2) := by
        rw [slash_mapGL_eq_SL_slash]; exact isBoundedAtImInfty_slash_E2 h
      exact isBoundedAtImInfty_slash_upperTri hh hu10 hu00 hu11
    obtain ⟨M1, A1, hM1⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hb1
    obtain ⟨M2, A2, hM2⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hb2
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨(M2 + M1) / 2, max A1 A2, fun z hz => ?_⟩
    have hdecomp : SlashAction.map (2 : ℤ) (Matrix.SpecialLinearGroup.mapGL ℝ g) a2Fun z =
        (SlashAction.map (2 : ℤ) (diag3 * Matrix.SpecialLinearGroup.mapGL ℝ g) EisensteinSeries.E2 z -
          SlashAction.map (2 : ℤ) g EisensteinSeries.E2 z) / 2 := by
      rw [SlashAction.slash_mul, slash_mapGL_apply, slash_mapGL_apply, slash_SL2Z_apply]
      have hd3 : SlashAction.map (2 : ℤ) diag3 EisensteinSeries.E2
          (Matrix.SpecialLinearGroup.mapGL ℝ g • z) =
          EisensteinSeries.E2 (mulThree (Matrix.SpecialLinearGroup.mapGL ℝ g • z)) * 3 := by
        rw [slash_diag3_apply]; norm_num
      rw [hd3]
      dsimp only [a2Fun]
      ring
    rw [hdecomp, norm_div, Complex.norm_ofNat]
    have hle : ‖SlashAction.map (2 : ℤ) (diag3 * Matrix.SpecialLinearGroup.mapGL ℝ g)
          EisensteinSeries.E2 z - SlashAction.map (2 : ℤ) g EisensteinSeries.E2 z‖ ≤ M2 + M1 :=
      (norm_sub_le _ _).trans (add_le_add (hM2 z (le_of_max_le_right hz)) (hM1 z (le_of_max_le_left hz)))
    linarith

@[simp]
lemma a2MF_apply (τ : UpperHalfPlane) : a2MF τ = a2Fun τ := rfl

/-! ### Part 3: Level-3 Sturm bound via `ModularForm.norm` + `sturm_bound_levelOne_nat` -/

private lemma exists_surj_fin4_SL2Z_quot_Gamma0_3 :
    ∃ f : Fin 4 → ↥SL2Z_GL ⧸ Gamma0_3.subgroupOf SL2Z_GL, Function.Surjective f := by
  let Sinv : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, 1; -1, 0], by decide⟩
  let Tinv : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, -1; 0, 1], by decide⟩
  have hSinv : ModularGroup.S⁻¹ = Sinv := by
    apply inv_eq_of_mul_eq_one_right
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hTinv : ModularGroup.T⁻¹ = Tinv := by
    apply inv_eq_of_mul_eq_one_right
    ext i j; fin_cases i <;> fin_cases j <;> decide
  let reps : Fin 4 → Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ![1, ModularGroup.S, ModularGroup.T * ModularGroup.S,
      ModularGroup.T * ModularGroup.T * ModularGroup.S]
  let f : Fin 4 → ↥SL2Z_GL ⧸ Gamma0_3.subgroupOf SL2Z_GL :=
    fun i => QuotientGroup.mk (⟨Matrix.SpecialLinearGroup.mapGL ℝ (reps i), ⟨reps i, rfl⟩⟩ : ↥SL2Z_GL)
  refine ⟨f, fun q => ?_⟩
  induction q using QuotientGroup.induction_on with
  | H x =>
    rcases x with ⟨g, ⟨γ, rfl⟩⟩
    have hmem : ∀ i : Fin 4, (3 : ℤ) ∣ ((reps i)⁻¹ * γ) 1 0 →
        f i = QuotientGroup.mk (⟨Matrix.SpecialLinearGroup.mapGL ℝ γ, ⟨γ, rfl⟩⟩ : ↥SL2Z_GL) := by
      intro i hdiv
      rw [QuotientGroup.eq]
      change (Matrix.SpecialLinearGroup.mapGL ℝ (reps i))⁻¹ *
        Matrix.SpecialLinearGroup.mapGL ℝ γ ∈ Gamma0_3
      rw [← map_inv, ← map_mul]
      refine ⟨(reps i)⁻¹ * γ, ?_, rfl⟩
      change (reps i)⁻¹ * γ ∈ CongruenceSubgroup.Gamma0 3
      rw [CongruenceSubgroup.Gamma0_mem]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hdiv
    by_cases hc : (3 : ℤ) ∣ γ 1 0
    · exact ⟨0, hmem 0 (by simpa [reps] using hc)⟩
    · have h0 : ((reps 1)⁻¹ * γ) 1 0 = -γ 0 0 := by
        change (ModularGroup.S⁻¹ * γ) 1 0 = -γ 0 0
        rw [hSinv]
        change (Sinv.val * γ.val) 1 0 = -γ 0 0
        simp [Sinv, Matrix.mul_apply, Fin.sum_univ_two]
      have h1 : ((reps 2)⁻¹ * γ) 1 0 = -γ 0 0 + γ 1 0 := by
        change ((ModularGroup.T * ModularGroup.S)⁻¹ * γ) 1 0 = -γ 0 0 + γ 1 0
        rw [mul_inv_rev, hSinv, hTinv]
        change ((Sinv.val * Tinv.val) * γ.val) 1 0 = -γ 0 0 + γ 1 0
        simp [Sinv, Tinv, Matrix.mul_apply, Fin.sum_univ_two]
      have h2 : ((reps 3)⁻¹ * γ) 1 0 = -γ 0 0 + 2 * γ 1 0 := by
        change ((ModularGroup.T * ModularGroup.T * ModularGroup.S)⁻¹ * γ) 1 0 = -γ 0 0 + 2 * γ 1 0
        rw [mul_inv_rev, mul_inv_rev, hSinv, hTinv]
        change (((Sinv.val * (Tinv.val * Tinv.val)) * γ.val) 1 0) = -γ 0 0 + 2 * γ 1 0
        simp [Sinv, Tinv, Matrix.mul_apply, Fin.sum_univ_two]
      by_cases h1d : (3 : ℤ) ∣ -γ 0 0
      · exact ⟨1, hmem 1 (by rwa [h0])⟩
      · by_cases h2d : (3 : ℤ) ∣ -γ 0 0 + γ 1 0
        · exact ⟨2, hmem 2 (by rwa [h1])⟩
        · refine ⟨3, hmem 3 ?_⟩
          rw [h2]
          clear h0 h1 h2
          rw [Int.dvd_iff_emod_eq_zero] at hc h1d h2d ⊢
          have hb : γ 1 0 % 3 = 1 ∨ γ 1 0 % 3 = 2 := by omega
          have ha : γ 0 0 % 3 = 1 ∨ γ 0 0 % 3 = 2 := by omega
          rcases hb with hb | hb <;> rcases ha with ha | ha <;> omega

lemma finite_SL2Z_quot_Gamma0_3 : Finite (↥SL2Z_GL ⧸ Gamma0_3.subgroupOf SL2Z_GL) := by
  rcases exists_surj_fin4_SL2Z_quot_Gamma0_3 with ⟨f, hsurj⟩
  exact Finite.of_surjective f hsurj

lemma card_SL2Z_quot_Gamma0_3_le :
    Nat.card (↥SL2Z_GL ⧸ Gamma0_3.subgroupOf SL2Z_GL) ≤ 4 := by
  rcases exists_surj_fin4_SL2Z_quot_Gamma0_3 with ⟨f, hsurj⟩
  have := finite_SL2Z_quot_Gamma0_3
  exact (Nat.card_le_card_of_surjective f hsurj).trans (by simp)

instance Gamma0_3_isFiniteRelIndex : Gamma0_3.IsFiniteRelIndex SL2Z_GL := by
  constructor
  rw [Subgroup.relIndex]
  have := finite_SL2Z_quot_Gamma0_3
  exact Nat.card_pos.ne'

private lemma qExpansion_order_ge_of_exp_decay {k : ℤ} {f : ModularForm SL2Z_GL k} {m : ℕ}
    (h : ∃ C A : ℝ, 0 ≤ C ∧ ∀ τ : UpperHalfPlane, A ≤ τ.im →
      ‖f τ‖ ≤ C * Real.exp (-2 * Real.pi * (m : ℝ) * τ.im)) :
    (m : ℕ∞) ≤ (UpperHalfPlane.qExpansion 1 (⇑f)).order := by
  rcases h with ⟨C, A, hC, hbound⟩
  apply PowerSeries.le_order
  intro n hn
  have hnm : n < m := by exact_mod_cast hn
  have hnorm_le : ∀ t : ℝ, max 1 A ≤ t →
      ‖(PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (⇑f))‖ ≤
        C * Real.exp (-2 * Real.pi * ((m : ℝ) - (n : ℝ)) * t) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_of_max_le_left ht)
    have htA : A ≤ t := le_of_max_le_right ht
    rw [ModularFormClass.qExpansion_coeff_eq_intervalIntegral f (by norm_num)
      one_mem_strictPeriods_SL n ht_pos]
    simp only [Complex.ofReal_one, div_one, one_mul]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := C * Real.exp (-2 * Real.pi * ((m : ℝ) - (n : ℝ)) * t))
      (f := fun u : ℝ => 1 / Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I) ^ n *
        f ⟨(u : ℂ) + (t : ℂ) * Complex.I, by simp [ht_pos]⟩)
      (fun u _ => by
        have hqnorm : ‖Function.Periodic.qParam 1 ((u : ℂ) + (t : ℂ) * Complex.I)‖ =
            Real.exp (-2 * Real.pi * t) := by
          simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp]
          congr 1
          have : (2 * ↑Real.pi * Complex.I * ((u : ℂ) + (t : ℂ) * Complex.I)).re =
              -2 * Real.pi * t := by
            simp [Complex.mul_re, Complex.mul_im]
          exact this
        rw [norm_mul, norm_div, norm_one, norm_pow, hqnorm, ← Real.exp_nat_mul]
        set z : UpperHalfPlane := ⟨(u : ℂ) + (t : ℂ) * Complex.I, by simp [ht_pos]⟩
        have hz_im : z.im = t := by change ((u : ℂ) + (t : ℂ) * Complex.I).im = t; simp
        have hf_le : ‖f z‖ ≤ C * Real.exp (-2 * Real.pi * (m : ℝ) * t) := by
          rw [← hz_im]; exact hbound z (by rw [hz_im]; exact htA)
        calc 1 / Real.exp ((n : ℝ) * (-2 * Real.pi * t)) * ‖f z‖
            ≤ 1 / Real.exp ((n : ℝ) * (-2 * Real.pi * t)) *
              (C * Real.exp (-2 * Real.pi * (m : ℝ) * t)) :=
              mul_le_mul_of_nonneg_left hf_le (by positivity)
          _ = C * (Real.exp (-2 * Real.pi * (m : ℝ) * t) /
              Real.exp ((n : ℝ) * (-2 * Real.pi * t))) := by ring
          _ = C * Real.exp (-2 * Real.pi * (m : ℝ) * t - (n : ℝ) * (-2 * Real.pi * t)) := by
              rw [Real.exp_sub]
          _ = C * Real.exp (-2 * Real.pi * ((m : ℝ) - (n : ℝ)) * t) := by congr 2; ring)
    simpa using hint_le
  have hnorm0 : ‖(PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (⇑f))‖ ≤ 0 := by
    have hdiff_pos : 0 < 2 * Real.pi * ((m : ℝ) - (n : ℝ)) := by
      have : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
      nlinarith [Real.pi_pos]
    have htend : Filter.Tendsto (fun t : ℝ => C * Real.exp (-2 * Real.pi * ((m : ℝ) - (n : ℝ)) * t))
        Filter.atTop (nhds (C * 0)) := by
      refine Filter.Tendsto.const_mul C ?_
      have hneg : Filter.Tendsto (fun t : ℝ => -(2 * Real.pi * ((m : ℝ) - (n : ℝ))) * t)
          Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
      exact (Real.tendsto_exp_atBot.comp hneg).congr (fun t => by
        change Real.exp (-(2 * Real.pi * ((m : ℝ) - (n : ℝ))) * t) =
          Real.exp (-2 * Real.pi * ((m : ℝ) - (n : ℝ)) * t)
        congr 1; ring)
    rw [mul_zero] at htend
    exact ge_of_tendsto htend (by
      filter_upwards [Filter.eventually_ge_atTop (max 1 A)] with t ht
      exact hnorm_le t ht)
  exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))

private lemma exp_decay_of_qExpansion_vanish {k : ℤ} {f : ModularForm Gamma0_3 k} {m : ℕ}
    (hvan : ∀ n < m, (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (⇑f)) = 0) :
    ∃ C A : ℝ, 0 ≤ C ∧ ∀ τ : UpperHalfPlane, A ≤ τ.im →
      ‖f τ‖ ≤ C * Real.exp (-2 * Real.pi * (m : ℝ) * τ.im) := by
  let c : ℕ → ℂ := fun n => (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (⇑f))
  have hper : Function.Periodic ((⇑f) ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_Gamma0_3
  have hbdd : UpperHalfPlane.IsBoundedAtImInfty (⇑f) := ModularFormClass.bdd_at_infty f
  have hrad : 1 ≤ (UpperHalfPlane.qExpansionFormalMultilinearSeries 1 f).radius :=
    UpperHalfPlane.qExpansionFormalMultilinearSeries_radius f (by norm_num) hper f.holo' hbdd
  have hsum_half : Summable (fun n : ℕ => ‖c n‖ * ((1 / 2 : ℝ) ^ n)) := by
    have hlt : (ENNReal.ofReal (1 / 2 : ℝ)) < (UpperHalfPlane.qExpansionFormalMultilinearSeries 1 f).radius :=
      lt_of_lt_of_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)) hrad
    have hs := (UpperHalfPlane.qExpansionFormalMultilinearSeries 1 f).summable_norm_mul_pow hlt
    refine hs.congr fun n => ?_
    rw [UpperHalfPlane.qExpansionFormalMultilinearSeries_apply_norm]
    have hnn : (((1 / 2 : ℝ).toNNReal : ℝ)) = 1 / 2 := Real.coe_toNNReal (1 / 2) (by norm_num)
    simp only [c, hnn]
  refine ⟨(2 : ℝ) ^ m * (∑' n : ℕ, ‖c n‖ * (1 / 2 : ℝ) ^ n), 1, by
    exact mul_nonneg (by positivity) (tsum_nonneg fun n => by positivity), fun τ hτ => ?_⟩
  have hhas := ModularForm.hasSum_qExpansion f (by norm_num) one_mem_strictPeriods_Gamma0_3 τ
  have hqnorm : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ = Real.exp (-2 * Real.pi * τ.im) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp]
    congr 1
    have : (2 * ↑Real.pi * Complex.I * (τ : ℂ)).re = -2 * Real.pi * τ.im := by
      simp [Complex.mul_re, Complex.mul_im]
    exact this
  have hq_le_half : Real.exp (-2 * Real.pi * τ.im) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ 2 * Real.pi * τ.im := by nlinarith [Real.pi_gt_three]
    have h2 : Real.exp (-2 * Real.pi * τ.im) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he2
    exact h2.trans h3
  have hterm_le : ∀ n : ℕ, ‖c n * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖ ≤
      ((2 : ℝ) ^ m * Real.exp (-2 * Real.pi * (m : ℝ) * τ.im)) * (‖c n‖ * (1 / 2 : ℝ) ^ n) := by
    intro n
    by_cases hnm : n < m
    · simp only [c, hvan n hnm, zero_mul, norm_zero]
      positivity
    · have hmn : m ≤ n := Nat.le_of_not_lt hnm
      rw [norm_mul, norm_pow, hqnorm]
      have hpow_split : Real.exp (-2 * Real.pi * τ.im) ^ n =
          Real.exp (-2 * Real.pi * (m : ℝ) * τ.im) * Real.exp (-2 * Real.pi * τ.im) ^ (n - m) := by
        calc Real.exp (-2 * Real.pi * τ.im) ^ n
            = Real.exp (-2 * Real.pi * τ.im) ^ (m + (n - m)) := by rw [Nat.add_sub_of_le hmn]
          _ = Real.exp (-2 * Real.pi * τ.im) ^ m * Real.exp (-2 * Real.pi * τ.im) ^ (n - m) := by
              rw [pow_add]
          _ = Real.exp (-2 * Real.pi * (m : ℝ) * τ.im) * Real.exp (-2 * Real.pi * τ.im) ^ (n - m) := by
              rw [← Real.exp_nat_mul]; congr 2; ring
      rw [hpow_split]
      have hsub_le : Real.exp (-2 * Real.pi * τ.im) ^ (n - m) ≤ (1 / 2 : ℝ) ^ (n - m) :=
        pow_le_pow_left₀ (Real.exp_pos _).le hq_le_half (n - m)
      have hpow2 : (1 / 2 : ℝ) ^ (n - m) = (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ n := by
        have h1 : (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (n - m) := by
          rw [← pow_add, Nat.add_sub_of_le hmn]
        rw [h1, ← mul_assoc, ← mul_pow]; norm_num
      calc ‖c n‖ * (Real.exp (-2 * Real.pi * (m : ℝ) * τ.im) * Real.exp (-2 * Real.pi * τ.im) ^ (n - m))
          ≤ ‖c n‖ * (Real.exp (-2 * Real.pi * (m : ℝ) * τ.im) * (1 / 2 : ℝ) ^ (n - m)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos _).le) (norm_nonneg _)
        _ = ((2 : ℝ) ^ m * Real.exp (-2 * Real.pi * (m : ℝ) * τ.im)) * (‖c n‖ * (1 / 2 : ℝ) ^ n) := by
            rw [hpow2]; ring
  have hsum_dom := hsum_half.mul_left ((2 : ℝ) ^ m * Real.exp (-2 * Real.pi * (m : ℝ) * τ.im))
  have hnorm_sum : Summable (fun n => ‖c n * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_dom
  calc ‖f τ‖
      = ‖∑' n, c n * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖ := by rw [hhas.tsum_eq]
    _ ≤ ∑' n, ‖c n * Function.Periodic.qParam 1 (τ : ℂ) ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n, ((2 : ℝ) ^ m * Real.exp (-2 * Real.pi * (m : ℝ) * τ.im)) * (‖c n‖ * (1 / 2 : ℝ) ^ n) :=
        hnorm_sum.tsum_le_tsum hterm_le hsum_dom
    _ = (2 : ℝ) ^ m * (∑' n, ‖c n‖ * (1 / 2 : ℝ) ^ n) * Real.exp (-2 * Real.pi * (m : ℝ) * τ.im) := by
        rw [tsum_mul_left]; ring

/-- **Level-3 Sturm bound:** if `f : ModularForm Gamma0_3 k` (`k : ℕ`) has vanishing `q`-expansion
coefficients for all `n ≤ k / 3`, then `f = 0`. -/
theorem sturm_bound_Gamma0_3 {k : ℕ} (f : ModularForm Gamma0_3 k)
    (hvan : ∀ n ≤ k / 3, (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (⇑f)) = 0) :
    f = 0 := by
  classical
  set d := Nat.card (↥SL2Z_GL ⧸ Gamma0_3.subgroupOf SL2Z_GL)
  have hd_le : d ≤ 4 := card_SL2Z_quot_Gamma0_3_le
  let N := ModularForm.norm SL2Z_GL f
  set m := k / 3 + 1
  have hvan' : ∀ n < m, (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (⇑f)) = 0 :=
    fun n hn => hvan n (Nat.lt_succ_iff.mp hn)
  obtain ⟨Cf, Af, hCf, hf_bound⟩ := exp_decay_of_qExpansion_vanish hvan'
  have hcoset_bdd : ∀ q : ↥SL2Z_GL ⧸ Gamma0_3.subgroupOf SL2Z_GL,
      UpperHalfPlane.IsBoundedAtImInfty (SlashInvariantForm.quotientFunc f q) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H h =>
      rw [SlashInvariantForm.quotientFunc_mk]
      have hcusp : IsCusp ((h : GL (Fin 2) ℝ)⁻¹ • OnePoint.infty) Gamma0_3 := by
        have hSL : IsCusp ((h : GL (Fin 2) ℝ)⁻¹ • OnePoint.infty) SL2Z_GL := by
          rcases h.2 with ⟨γ, hγ⟩
          rw [isCusp_SL2Z_iff']
          refine ⟨γ⁻¹, ?_⟩
          rw [map_inv, hγ]
        have hrel : Gamma0_3.relIndex SL2Z_GL ≠ 0 := Gamma0_3_isFiniteRelIndex.relIndex_ne_zero
        exact (isCusp_iff_of_relIndex_ne_zero Gamma0_3_le_SL2Z hrel _).mpr hSL
      exact (OnePoint.isBoundedAt_iff (g := (h : GL (Fin 2) ℝ)⁻¹) rfl).mp (f.bdd_at_cusps' hcusp)
  let q0 : ↥SL2Z_GL ⧸ Gamma0_3.subgroupOf SL2Z_GL := QuotientGroup.mk (1 : ↥SL2Z_GL)
  have hq0_eq : SlashInvariantForm.quotientFunc f q0 = ⇑f := by
    change SlashInvariantForm.quotientFunc f (QuotientGroup.mk (1 : ↥SL2Z_GL)) = ⇑f
    rw [SlashInvariantForm.quotientFunc_mk]
    simp
  have := finite_SL2Z_quot_Gamma0_3
  let _ : Fintype (↥SL2Z_GL ⧸ Gamma0_3.subgroupOf SL2Z_GL) := Fintype.ofFinite _
  have hother_bdd : ∃ M A : ℝ, 0 ≤ M ∧ ∀ τ : UpperHalfPlane, A ≤ τ.im →
      ‖∏ q ∈ Finset.univ.erase q0, SlashInvariantForm.quotientFunc f q τ‖ ≤ M := by
    choose Mq Aq hMq using fun q => UpperHalfPlane.isBoundedAtImInfty_iff.mp (hcoset_bdd q)
    refine ⟨∏ q ∈ Finset.univ.erase q0, max 0 (Mq q),
      Finset.univ.sup' ⟨q0, Finset.mem_univ _⟩ Aq,
      Finset.prod_nonneg fun q _ => le_max_left _ _, fun τ hτ => ?_⟩
    rw [norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q _ => ?_
    have hAq : Aq q ≤ τ.im := le_trans (Finset.le_sup' Aq (Finset.mem_univ q)) hτ
    exact (hMq q τ hAq).trans (le_max_right _ _)
  obtain ⟨M, Ao, hM, hother⟩ := hother_bdd
  have hN_decay : ∃ C A : ℝ, 0 ≤ C ∧ ∀ τ : UpperHalfPlane, A ≤ τ.im →
      ‖N τ‖ ≤ C * Real.exp (-2 * Real.pi * (m : ℝ) * τ.im) := by
    refine ⟨Cf * M, max Af Ao, mul_nonneg hCf hM, fun τ hτ => ?_⟩
    have hcoeN : N τ = ∏ q : ↥SL2Z_GL ⧸ Gamma0_3.subgroupOf SL2Z_GL,
        SlashInvariantForm.quotientFunc f q τ := by
      have h1 := congrFun (ModularForm.coe_norm SL2Z_GL f) τ
      simpa only [Finset.prod_apply] using h1
    rw [hcoeN, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q0), hq0_eq, norm_mul]
    calc ‖f τ‖ * ‖∏ q ∈ Finset.univ.erase q0, SlashInvariantForm.quotientFunc f q τ‖
        ≤ (Cf * Real.exp (-2 * Real.pi * (m : ℝ) * τ.im)) * M :=
          mul_le_mul (hf_bound τ (le_of_max_le_left hτ))
            (hother τ (le_of_max_le_right hτ)) (norm_nonneg _) (by positivity)
      _ = (Cf * M) * Real.exp (-2 * Real.pi * (m : ℝ) * τ.im) := by ring
  have hord : (m : ℕ∞) ≤ (UpperHalfPlane.qExpansion 1 (⇑N)).order :=
    qExpansion_order_ge_of_exp_decay hN_decay
  have hN_zero : N = 0 := by
    have hk_nat : ((k : ℤ) * (d : ℤ)).toNat = k * d := by omega
    apply ModularForm.sturm_bound_levelOne (f := N)
    rw [hk_nat]
    have hlt : k * d / 12 < m := by
      have : k * d ≤ k * 4 := Nat.mul_le_mul_left k hd_le
      omega
    exact lt_of_lt_of_le (by exact_mod_cast hlt) hord
  have hf0 : (⇑f : UpperHalfPlane → ℂ) = 0 := (ModularForm.norm_eq_zero_iff SL2Z_GL f).mp hN_zero
  ext τ
  exact congrFun hf0 τ

/-! ### Part 4: `q`-expansion helpers & first coefficients of `E₄, E₆, scale3 E₄, scale3 E₆, a₂` -/

lemma qExpansion_coeff_restrictGamma0_3 {k : ℤ} (f : ModularForm SL2Z_GL k) (n : ℕ) :
    (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (⇑(restrictGamma0_3 f))) =
      (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (⇑f)) := rfl

lemma qExpansion_coeff_scale3 {k : ℤ} (f : ModularForm SL2Z_GL k) (n : ℕ) :
    (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (⇑(scale3 f))) =
      if 3 ∣ n then (PowerSeries.coeff (n / 3)) (UpperHalfPlane.qExpansion 1 (⇑f)) else 0 := by
  let c : ℕ → ℂ := fun m =>
    if 3 ∣ m then (PowerSeries.coeff (m / 3)) (UpperHalfPlane.qExpansion 1 (⇑f)) else 0
  have hsum : ∀ τ : UpperHalfPlane,
      HasSum (fun m => c m • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (scale3 f τ) := by
    intro τ
    rw [scale3_apply]
    have hf := ModularForm.hasSum_qExpansion f (by norm_num) one_mem_strictPeriods_SL (mulThree τ)
    have hq3 : Function.Periodic.qParam 1 (mulThree τ : ℂ) =
        Function.Periodic.qParam 1 (τ : ℂ) ^ 3 := by
      simp only [Function.Periodic.qParam, coe_mulThree, Complex.ofReal_one, div_one]
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hf' : HasSum (fun j : ℕ =>
        (PowerSeries.coeff j) (UpperHalfPlane.qExpansion 1 (⇑f)) •
          Function.Periodic.qParam 1 (τ : ℂ) ^ (3 * j)) (f (mulThree τ)) := by
      refine hf.congr_fun fun j => ?_
      rw [hq3, ← pow_mul, smul_eq_mul]
    have hinj : Function.Injective (fun j : ℕ => 3 * j) := fun a b h => by dsimp at h; omega
    rw [← hinj.hasSum_iff (f := fun m => c m • Function.Periodic.qParam 1 (τ : ℂ) ^ m)]
    · refine hf'.congr_fun fun j => ?_
      simp [c]
    · intro m hm
      have hndiv : ¬ (3 ∣ m) := by
        rintro ⟨j, rfl⟩; exact hm ⟨j, rfl⟩
      simp [c, hndiv]
  exact (ModularFormClass.qExpansion_coeff_unique (by norm_num) one_mem_strictPeriods_Gamma0_3
    (f := scale3 f) hsum n).symm

lemma qExpansion_coeff_a2MF (n : ℕ) :
    (PowerSeries.coeff n) (UpperHalfPlane.qExpansion 1 (⇑a2MF)) =
      if n = 0 then 1
      else 12 * ((ArithmeticFunction.sigma 1 n : ℂ) -
        if 3 ∣ n then 3 * (ArithmeticFunction.sigma 1 (n / 3) : ℂ) else 0) := by
  let c : ℕ → ℂ := fun m =>
    if m = 0 then 1
    else 12 * ((ArithmeticFunction.sigma 1 m : ℂ) -
      if 3 ∣ m then 3 * (ArithmeticFunction.sigma 1 (m / 3) : ℂ) else 0)
  have hsum : ∀ τ : UpperHalfPlane,
      HasSum (fun m => c m • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (a2MF τ) := by
    intro τ
    rw [a2MF_apply, a2Fun]
    have h1 := EisensteinSeries.hasSum_qExpansion_E2 τ
    have h3 := EisensteinSeries.hasSum_qExpansion_E2 (mulThree τ)
    have hq3 : Complex.exp (2 * ↑Real.pi * Complex.I * (mulThree τ : ℂ)) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ)) ^ 3 := by
      rw [coe_mulThree, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h3_emb : HasSum (fun m : ℕ =>
        (if 3 ∣ m then
          (if m / 3 = 0 then (1 : ℂ) else -24 * (ArithmeticFunction.sigma 1 (m / 3) : ℂ))
         else 0) • Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ)) ^ m)
        (EisensteinSeries.E2 (mulThree τ)) := by
      have hinj : Function.Injective (fun j : ℕ => 3 * j) := fun a b h => by dsimp at h; omega
      rw [← hinj.hasSum_iff]
      · refine h3.congr_fun fun j => ?_
        rw [hq3, ← pow_mul]
        simp
      · intro m hm
        have hndiv : ¬ (3 ∣ m) := by rintro ⟨j, rfl⟩; exact hm ⟨j, rfl⟩
        simp [hndiv]
    have hcomb := ((h3_emb.mul_left 3).sub h1).div_const 2
    refine hcomb.congr_fun fun m => ?_
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, smul_eq_mul, c]
    by_cases hm0 : m = 0
    · subst hm0; simp; ring
    · simp only [hm0, ↓reduceIte]
      by_cases h3d : 3 ∣ m
      · have hq0 : m / 3 ≠ 0 := by omega
        simp only [h3d, hq0, ↓reduceIte]; ring
      · simp only [h3d, ↓reduceIte]; ring
  exact (ModularFormClass.qExpansion_coeff_unique (by norm_num) one_mem_strictPeriods_Gamma0_3
    (f := a2MF) hsum n).symm


private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h0 : bernoulli 0 = 1 := bernoulli_zero
  have h1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have h2 : bernoulli 2 = 6⁻¹ := bernoulli_two
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by norm_num)
  have h4 : bernoulli 4 = -1 / 30 := bernoulli_four_eq
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have h6 := sum_bernoulli 7
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at h6
  simp only [zero_add, h0, h1, h2, h3, h4, h5] at h6
  norm_num [Nat.choose] at h6
  linarith

lemma E4_qCoeff_0 : (PowerSeries.coeff 0) (UpperHalfPlane.qExpansion 1 (⇑ModularForm.E₄)) = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero (by decide) (by decide)

lemma E4_qCoeff_1 : (PowerSeries.coeff 1) (UpperHalfPlane.qExpansion 1 (⇑ModularForm.E₄)) = 240 :=
  ModularForm.E₄_qExpansion_coeff_one

lemma E4_qCoeff_2 : (PowerSeries.coeff 2) (UpperHalfPlane.qExpansion 1 (⇑ModularForm.E₄)) = 2160 := by
  have h := EisensteinSeries.E_qExpansion_coeff (k := 4) (by decide) (by decide) 2
  have hs2 : ArithmeticFunction.sigma 3 2 = 9 := by
    rw [ArithmeticFunction.sigma_apply]
    have hd : Nat.divisors 2 = {1, 2} := by decide
    rw [hd]; norm_num
  change (PowerSeries.coeff 2) (UpperHalfPlane.qExpansion 1 (⇑(ModularForm.E (k := 4) (by decide)))) = 2160
  rw [h]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, bernoulli_four_eq, hs2]
  push_cast; norm_num

lemma E6_qCoeff_0 : (PowerSeries.coeff 0) (UpperHalfPlane.qExpansion 1 (⇑ModularForm.E₆)) = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero (by decide) (by decide)

lemma E6_qCoeff_1 : (PowerSeries.coeff 1) (UpperHalfPlane.qExpansion 1 (⇑ModularForm.E₆)) = -504 :=
  ModularForm.E₆_qExpansion_coeff_one

lemma E6_qCoeff_2 : (PowerSeries.coeff 2) (UpperHalfPlane.qExpansion 1 (⇑ModularForm.E₆)) = -16632 := by
  have h := EisensteinSeries.E_qExpansion_coeff (k := 6) (by decide) (by decide) 2
  have hs2 : ArithmeticFunction.sigma 5 2 = 33 := by
    rw [ArithmeticFunction.sigma_apply]
    have hd : Nat.divisors 2 = {1, 2} := by decide
    rw [hd]; norm_num
  change (PowerSeries.coeff 2) (UpperHalfPlane.qExpansion 1 (⇑(ModularForm.E (k := 6) (by decide)))) = -16632
  rw [h]; simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceSub, bernoulli_six_eq, hs2]
  push_cast; norm_num

lemma a2_qCoeff_0 : (PowerSeries.coeff 0) (UpperHalfPlane.qExpansion 1 (⇑a2MF)) = 1 := by
  rw [qExpansion_coeff_a2MF]; simp

lemma a2_qCoeff_1 : (PowerSeries.coeff 1) (UpperHalfPlane.qExpansion 1 (⇑a2MF)) = 12 := by
  rw [qExpansion_coeff_a2MF]
  have hs1 : ArithmeticFunction.sigma 1 1 = 1 := by
    rw [ArithmeticFunction.sigma_apply]; decide
  simp [hs1]

lemma a2_qCoeff_2 : (PowerSeries.coeff 2) (UpperHalfPlane.qExpansion 1 (⇑a2MF)) = 36 := by
  rw [qExpansion_coeff_a2MF]
  have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by
    rw [ArithmeticFunction.sigma_apply]
    have hd : Nat.divisors 2 = {1, 2} := by decide
    rw [hd]; norm_num
  simp [hs2]; norm_num

/-! ### Part 5: Ramanujan's three ODEs on `SL₂(ℤ)` -/

/-- For any 1-periodic holomorphic bounded function `f` on `ℍ`, `D f τ = q * (cuspFunction 1 f)' q`. -/
lemma normalizedDeriv_eq_q_mul_deriv_cuspFunction {f : UpperHalfPlane → ℂ}
    (hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (1 : ℝ))
    (hholo : MDiff f) (hbdd : UpperHalfPlane.IsBoundedAtImInfty f) (τ : UpperHalfPlane) :
    Derivative.normalizedDerivOfComplex f τ =
      Function.Periodic.qParam 1 (τ : ℂ) *
        deriv (UpperHalfPlane.cuspFunction 1 f) (Function.Periodic.qParam 1 (τ : ℂ)) := by
  have hqnorm : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.norm_exp]
    have hre : (2 * ↑Real.pi * Complex.I * (τ : ℂ)).re = -2 * Real.pi * τ.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_lt_one_iff]
    nlinarith [Real.pi_pos, τ.im_pos]
  have hg_diff : DifferentiableAt ℂ (UpperHalfPlane.cuspFunction 1 f)
      (Function.Periodic.qParam 1 (τ : ℂ)) :=
    UpperHalfPlane.differentiableAt_cuspFunction (by norm_num) hper hholo hbdd hqnorm
  have hq_deriv : HasDerivAt (Function.Periodic.qParam 1)
      (2 * ↑Real.pi * Complex.I * Function.Periodic.qParam 1 (τ : ℂ)) (τ : ℂ) := by
    have h1 : HasDerivAt (fun z : ℂ => 2 * ↑Real.pi * Complex.I * z) (2 * ↑Real.pi * Complex.I) (τ : ℂ) := by
      simpa using (hasDerivAt_id (τ : ℂ)).const_mul (2 * ↑Real.pi * Complex.I)
    have h2 := h1.cexp
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
      simp [Function.Periodic.qParam]) |>.congr_deriv (by simp [Function.Periodic.qParam]; ring)
  have hcomp := (hg_diff.hasDerivAt.comp (τ : ℂ) hq_deriv)
  have hEq : (f ∘ UpperHalfPlane.ofComplex) =ᶠ[nhds (τ : ℂ)]
      (UpperHalfPlane.cuspFunction 1 f ∘ Function.Periodic.qParam 1) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have hof : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
    simp only [Function.comp_apply, hof]
    exact (UpperHalfPlane.eq_cuspFunction ⟨z, hz⟩ (by norm_num) hper).symm
  have hd : deriv (f ∘ UpperHalfPlane.ofComplex) (τ : ℂ) =
      deriv (UpperHalfPlane.cuspFunction 1 f) (Function.Periodic.qParam 1 (τ : ℂ)) *
        (2 * ↑Real.pi * Complex.I * Function.Periodic.qParam 1 (τ : ℂ)) :=
    (hcomp.congr_of_eventuallyEq hEq).deriv
  rw [Derivative.normalizedDerivOfComplex, hd]
  have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  field_simp [h2pi]

lemma isZeroAtImInfty_normalizedDeriv {f : UpperHalfPlane → ℂ}
    (hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) (1 : ℝ))
    (hholo : MDiff f) (hbdd : UpperHalfPlane.IsBoundedAtImInfty f) :
    UpperHalfPlane.IsZeroAtImInfty (Derivative.normalizedDerivOfComplex f) := by
  have han : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 f) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero (by norm_num) hper hholo hbdd
  have hcont : ContinuousAt (deriv (UpperHalfPlane.cuspFunction 1 f)) 0 :=
    han.deriv.continuousAt
  have hqt : Filter.Tendsto (fun τ : UpperHalfPlane => Function.Periodic.qParam 1 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 0) :=
    UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num)
  have hprod : Filter.Tendsto (fun τ : UpperHalfPlane =>
      Function.Periodic.qParam 1 (τ : ℂ) *
        deriv (UpperHalfPlane.cuspFunction 1 f) (Function.Periodic.qParam 1 (τ : ℂ)))
      UpperHalfPlane.atImInfty (nhds (0 * deriv (UpperHalfPlane.cuspFunction 1 f) 0)) :=
    hqt.mul (hcont.tendsto.comp hqt)
  rw [zero_mul] at hprod
  exact hprod.congr fun τ => (normalizedDeriv_eq_q_mul_deriv_cuspFunction hper hholo hbdd τ).symm

/-- Package `serreDerivative k f` as a `ModularForm SL2Z_GL (k + 2)`. -/
noncomputable def serreDerivMF {k : ℤ} (f : ModularForm SL2Z_GL k) : ModularForm SL2Z_GL (k + 2) where
  toSlashInvariantForm :=
    { toFun := Derivative.serreDerivative (k : ℂ) (⇑f)
      slash_action_eq' := by
        rintro _ ⟨γ, rfl⟩
        have hinv : SlashAction.map k γ (⇑f) = ⇑f := by
          rw [← slash_mapGL_eq_SL_slash]; exact f.slash_action_eq' _ ⟨γ, rfl⟩
        rw [slash_mapGL_eq_SL_slash]
        exact Derivative.serreDerivative_slash_invariant f.holo' hinv }
  holo' := Derivative.serreDerivative_mdifferentiable (k : ℂ) f.holo'
  bdd_at_cusps' := by
    intro c hc
    rcases isCusp_SL2Z_iff'.mp hc with ⟨γ, rfl⟩
    rw [OnePoint.isBoundedAt_iff (g := Matrix.SpecialLinearGroup.mapGL ℝ γ) rfl]
    have hinv : SlashAction.map (k + 2) (Matrix.SpecialLinearGroup.mapGL ℝ γ)
        (Derivative.serreDerivative (k : ℂ) (⇑f)) = Derivative.serreDerivative (k : ℂ) (⇑f) := by
      have hf_inv : SlashAction.map k γ (⇑f) = ⇑f := by
        rw [← slash_mapGL_eq_SL_slash]; exact f.slash_action_eq' _ ⟨γ, rfl⟩
      rw [slash_mapGL_eq_SL_slash]
      exact Derivative.serreDerivative_slash_invariant f.holo' hf_inv
    rw [hinv]
    have hper : Function.Periodic ((⇑f) ∘ UpperHalfPlane.ofComplex) (1 : ℝ) :=
      SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
    have hzeroD := isZeroAtImInfty_normalizedDeriv hper f.holo' (ModularFormClass.bdd_at_infty f)
    obtain ⟨M1, A1, h1⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hzeroD.isBoundedAtImInfty
    obtain ⟨M2, A2, h2⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp EisensteinSeries.isBoundedAtImInfty_E2
    obtain ⟨M3, A3, h3⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp (ModularFormClass.bdd_at_infty f)
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨M1 + ‖(k : ℂ) * 12⁻¹‖ * M2 * M3, max A1 (max A2 A3), fun τ hτ => ?_⟩
    rw [Derivative.serreDerivative_apply]
    calc ‖Derivative.normalizedDerivOfComplex (⇑f) τ - (k : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ * f τ‖
        ≤ ‖Derivative.normalizedDerivOfComplex (⇑f) τ‖ +
            ‖(k : ℂ) * 12⁻¹ * EisensteinSeries.E2 τ * f τ‖ := norm_sub_le _ _
      _ = ‖Derivative.normalizedDerivOfComplex (⇑f) τ‖ +
            ‖(k : ℂ) * 12⁻¹‖ * ‖EisensteinSeries.E2 τ‖ * ‖f τ‖ := by simp
      _ ≤ M1 + ‖(k : ℂ) * 12⁻¹‖ * M2 * M3 := by
          refine add_le_add (h1 τ (le_of_max_le_left hτ)) ?_
          have h2' := h2 τ (le_of_max_le_left (le_of_max_le_right hτ))
          have h3' := h3 τ (le_of_max_le_right (le_of_max_le_right hτ))
          have hM2_nn : 0 ≤ M2 := le_trans (norm_nonneg _) h2'
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2' (norm_nonneg _)) h3' (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) hM2_nn)

lemma E2_periodic_one :
    Function.Periodic (EisensteinSeries.E2 ∘ UpperHalfPlane.ofComplex) (1 : ℝ) := by
  intro z
  by_cases hz : 0 < z.im
  · have hz1 : 0 < (z + 1).im := by simp [hz]
    have hT := congrFun (EisensteinSeries.E2_slash_action ModularGroup.T) ⟨z, hz⟩
    rw [EisensteinSeries.D2_T, smul_zero, sub_zero, slash_SL2Z_apply] at hT
    have hdenT : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) z = 1 := by
      rw [mapGL_denom]; simp [ModularGroup.T]
    have hsmulT : (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T • (⟨z, hz⟩ : UpperHalfPlane)) =
        ⟨z + 1, hz1⟩ := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_smul]
      have hdet : (Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) : ℝ) = 1 :=
        mapGL_det ModularGroup.T
      have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) z = z + 1 := by
        simp only [UpperHalfPlane.num, mapGL_entry]
        simp [ModularGroup.T]
      rw [hnum, hdenT, div_one]
      unfold UpperHalfPlane.σ
      rw [hdet]
      simp
    rw [hdenT, one_zpow, mul_one, hsmulT] at hT
    simp only [Function.comp_apply, Complex.ofReal_one,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz1, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    exact hT
  · have hz1 : ¬ 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, Complex.ofReal_one,
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz1),
      UpperHalfPlane.ofComplex_apply_of_im_nonpos (not_lt.mp hz)]

lemma E2_tendsto_atImInfty :
    Filter.Tendsto EisensteinSeries.E2 UpperHalfPlane.atImInfty (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hsum_half : Summable (fun n : ℕ+ => (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ)) := by
    have h1 : Summable (fun n : ℕ => (ArithmeticFunction.sigma 1 n : ℝ) * (1 / 2 : ℝ) ^ n) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        (summable_pow_mul_geometric_of_norm_lt_one (k := 2) (by norm_num : ‖(1 / 2 : ℝ)‖ < 1))
      have hsig : ArithmeticFunction.sigma 1 n ≤ n ^ 2 := by
        rw [ArithmeticFunction.sigma_apply]
        calc ∑ d ∈ n.divisors, d ^ 1 ≤ ∑ _d ∈ n.divisors, n :=
              Finset.sum_le_sum fun d hd => by simpa using Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)) (Nat.dvd_of_mem_divisors hd)
          _ = n.divisors.card * n := by simp
          _ ≤ n * n := Nat.mul_le_mul_right n (by
              by_cases hn0 : n = 0
              · subst hn0; simp
              · have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
                  Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
                    Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)⟩
                exact (Finset.card_le_card hsub).trans (by simp))
          _ = n ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsig) (by positivity)
    exact h1.comp_injective PNat.coe_injective
  set S : ℝ := ∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ)
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ => by positivity
  have htend_exp : Filter.Tendsto (fun τ : UpperHalfPlane => 48 * S * Real.exp (-2 * Real.pi * τ.im))
      UpperHalfPlane.atImInfty (nhds (48 * S * 0)) := by
    refine Filter.Tendsto.const_mul (48 * S) ?_
    have h1 : Filter.Tendsto (fun τ : UpperHalfPlane => (-2 * Real.pi) * τ.im)
        UpperHalfPlane.atImInfty Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) Filter.tendsto_comap
    exact (Real.tendsto_exp_atBot.comp h1).congr fun τ => by
      change Real.exp ((-2 * Real.pi) * τ.im) = Real.exp (-2 * Real.pi * τ.im)
      congr 1
  rw [mul_zero] at htend_exp
  have hev1 : ∀ᶠ τ : UpperHalfPlane in UpperHalfPlane.atImInfty, 1 ≤ τ.im :=
    Filter.eventually_comap.mpr (by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy τ hτ
      rwa [hτ])
  have hev2 : ∀ᶠ τ : UpperHalfPlane in UpperHalfPlane.atImInfty,
      48 * S * Real.exp (-2 * Real.pi * τ.im) < ε :=
    htend_exp.eventually (gt_mem_nhds hε)
  filter_upwards [hev1, hev2] with τ hτ1 hτ2
  rw [dist_eq_norm, EisensteinSeries.E2_eq_tsum_cexp]
  have hsub : 1 - 24 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℕ) - 1 =
      -(24 * ∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℕ)) := by ring
  rw [hsub, norm_neg, norm_mul, Complex.norm_ofNat]
  have hqnorm : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ))‖ = Real.exp (-2 * Real.pi * τ.im) := by
    rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]
  have hq_le_half : Real.exp (-2 * Real.pi * τ.im) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ 2 * Real.pi * τ.im := by nlinarith [Real.pi_gt_three]
    have h2 : Real.exp (-2 * Real.pi * τ.im) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : Real.exp (-1) ≤ 1 / 2 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he2
    exact h2.trans h3
  have hterm : ∀ n : ℕ+, ‖(ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℕ)‖ ≤
      (2 * Real.exp (-2 * Real.pi * τ.im)) *
        ((ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ)) := by
    intro n
    rw [norm_mul, norm_pow, hqnorm, Complex.norm_natCast]
    have hn1 : 1 ≤ (n : ℕ) := n.pos
    have hpow : Real.exp (-2 * Real.pi * τ.im) ^ (n : ℕ) ≤
        2 * Real.exp (-2 * Real.pi * τ.im) * (1 / 2 : ℝ) ^ (n : ℕ) := by
      have hsplit : (n : ℕ) = 1 + ((n : ℕ) - 1) := by omega
      conv_lhs => rw [hsplit, pow_add, pow_one]
      have hsub_le : Real.exp (-2 * Real.pi * τ.im) ^ ((n : ℕ) - 1) ≤ (1 / 2 : ℝ) ^ ((n : ℕ) - 1) :=
        pow_le_pow_left₀ (Real.exp_pos _).le hq_le_half _
      have h2eq : 2 * (1 / 2 : ℝ) ^ (n : ℕ) = (1 / 2 : ℝ) ^ ((n : ℕ) - 1) := by
        conv_lhs => rw [hsplit, pow_add, pow_one]
        ring
      calc Real.exp (-2 * Real.pi * τ.im) * Real.exp (-2 * Real.pi * τ.im) ^ ((n : ℕ) - 1)
          ≤ Real.exp (-2 * Real.pi * τ.im) * (1 / 2 : ℝ) ^ ((n : ℕ) - 1) :=
            mul_le_mul_of_nonneg_left hsub_le (Real.exp_pos _).le
        _ = 2 * Real.exp (-2 * Real.pi * τ.im) * (1 / 2 : ℝ) ^ (n : ℕ) := by
            rw [← h2eq]; ring
    calc (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * Real.exp (-2 * Real.pi * τ.im) ^ (n : ℕ)
        ≤ (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) *
            (2 * Real.exp (-2 * Real.pi * τ.im) * (1 / 2 : ℝ) ^ (n : ℕ)) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = (2 * Real.exp (-2 * Real.pi * τ.im)) *
            ((ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ)) := by ring
  have hdom := hsum_half.mul_left (2 * Real.exp (-2 * Real.pi * τ.im))
  have hnsum : Summable (fun n : ℕ+ => ‖(ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℕ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom
  have htsum_le : ‖∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℕ)‖ ≤
      2 * Real.exp (-2 * Real.pi * τ.im) * S := by
    calc _ ≤ ∑' n : ℕ+, ‖(ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) *
              Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℕ)‖ := norm_tsum_le_tsum_norm hnsum
      _ ≤ ∑' n : ℕ+, (2 * Real.exp (-2 * Real.pi * τ.im)) *
              ((ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ)) :=
            hnsum.tsum_le_tsum hterm hdom
      _ = 2 * Real.exp (-2 * Real.pi * τ.im) * S := by rw [tsum_mul_left]
  calc 24 * ‖∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) *
          Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ)) ^ (n : ℕ)‖
      ≤ 24 * (2 * Real.exp (-2 * Real.pi * τ.im) * S) :=
        mul_le_mul_of_nonneg_left htsum_le (by norm_num)
    _ = 48 * S * Real.exp (-2 * Real.pi * τ.im) := by ring
    _ < ε := hτ2

private lemma MF_tendsto_coeff_zero {k : ℤ} (f : ModularForm SL2Z_GL k) :
    Filter.Tendsto (⇑f) UpperHalfPlane.atImInfty
      (nhds ((PowerSeries.coeff 0) (UpperHalfPlane.qExpansion 1 (⇑f)))) := by
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
  have han := ModularFormClass.analyticAt_cuspFunction_zero f (by norm_num) one_mem_strictPeriods_SL
  have h0 : UpperHalfPlane.cuspFunction 1 (⇑f) 0 =
      (PowerSeries.coeff 0) (UpperHalfPlane.qExpansion 1 (⇑f)) := by
    rw [UpperHalfPlane.qExpansion_coeff_zero (by norm_num) han hper,
      UpperHalfPlane.cuspFunction_apply_zero (by norm_num) han hper]
  have ht := han.continuousAt.tendsto.comp
    (UpperHalfPlane.qParam_tendsto_atImInfty (h := 1) (by norm_num))
  rw [h0] at ht
  exact ht.congr fun τ => UpperHalfPlane.eq_cuspFunction τ (by norm_num) hper

private lemma levelOne_eq_zero_of_tendsto_zero {k : ℕ} (hk : k < 12)
    (f : ModularForm SL2Z_GL k) (ht : Filter.Tendsto (⇑f) UpperHalfPlane.atImInfty (nhds 0)) :
    f = 0 := by
  have hc0 : (PowerSeries.coeff 0) (UpperHalfPlane.qExpansion 1 (⇑f)) = 0 :=
    tendsto_nhds_unique (MF_tendsto_coeff_zero f) ht
  apply ModularForm.sturm_bound_levelOne_nat (k := k) (f := f)
  have hk0 : k / 12 = 0 := Nat.div_eq_of_lt hk
  rw [hk0]
  have hord : (1 : ℕ∞) ≤ (UpperHalfPlane.qExpansion 1 (⇑f)).order := by
    apply PowerSeries.le_order
    intro i hi
    have hi0 : i = 0 := by
      have : i < 1 := by exact_mod_cast hi
      omega
    subst hi0; exact hc0
  exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 1) hord

/-- **Ramanujan ODE 1:** `3 * D E₄ = E₂ * E₄ - E₆`. -/
theorem ramanujan_D_E4 (τ : UpperHalfPlane) :
    3 * Derivative.normalizedDerivOfComplex (⇑ModularForm.E₄) τ =
      EisensteinSeries.E2 τ * ModularForm.E₄ τ - ModularForm.E₆ τ := by
  let F : ModularForm SL2Z_GL 6 :=
    ModularForm.mcast (by norm_num : (4 : ℤ) + 2 = 6) (serreDerivMF ModularForm.E₄) +
      ((1 / 3 : ℂ) • ModularForm.E₆)
  have hF_apply : ∀ z : UpperHalfPlane, F z =
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₄) z -
        (4 : ℂ) * 12⁻¹ * EisensteinSeries.E2 z * ModularForm.E₄ z +
        (1 / 3 : ℂ) * ModularForm.E₆ z := by
    intro z
    change (ModularForm.mcast (by norm_num : (4 : ℤ) + 2 = 6) (serreDerivMF ModularForm.E₄)) z +
      (1 / 3 : ℂ) * ModularForm.E₆ z = _
    rw [ModularForm.coe_mcast]
    simp [serreDerivMF]
    rfl
  have hF0 : F = 0 := by
    refine levelOne_eq_zero_of_tendsto_zero (k := 6) (by decide) F ?_
    have hD := isZeroAtImInfty_normalizedDeriv
      (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄ one_mem_strictPeriods_SL)
      ModularForm.E₄.holo' (ModularFormClass.bdd_at_infty ModularForm.E₄)
    have hE4 := MF_tendsto_coeff_zero ModularForm.E₄
    rw [E4_qCoeff_0] at hE4
    have hE6 := MF_tendsto_coeff_zero ModularForm.E₆
    rw [E6_qCoeff_0] at hE6
    have ht : Filter.Tendsto (⇑F) UpperHalfPlane.atImInfty
        (nhds (0 - (4 : ℂ) * 12⁻¹ * 1 * 1 + (1 / 3 : ℂ) * 1)) :=
      ((hD.sub ((tendsto_const_nhds.mul E2_tendsto_atImInfty).mul hE4)).add
        (hE6.const_mul (1 / 3 : ℂ))).congr fun z => (hF_apply z).symm
    have hval : (0 : ℂ) - (4 : ℂ) * 12⁻¹ * 1 * 1 + (1 / 3 : ℂ) * 1 = 0 := by norm_num
    rwa [hval] at ht
  have hτ : F τ = 0 := by rw [hF0]; rfl
  rw [hF_apply] at hτ
  linear_combination 3 * hτ

/-- **Ramanujan ODE 2:** `2 * D E₆ = E₂ * E₆ - E₄ ^ 2`. -/
theorem ramanujan_D_E6 (τ : UpperHalfPlane) :
    2 * Derivative.normalizedDerivOfComplex (⇑ModularForm.E₆) τ =
      EisensteinSeries.E2 τ * ModularForm.E₆ τ - ModularForm.E₄ τ ^ 2 := by
  let F : ModularForm SL2Z_GL 8 :=
    ModularForm.mcast (by norm_num : (6 : ℤ) + 2 = 8) (serreDerivMF ModularForm.E₆) +
      ((1 / 2 : ℂ) • ModularForm.mcast (by norm_num : (4 : ℤ) + 4 = 8)
        (ModularForm.E₄.mul ModularForm.E₄))
  have hF_apply : ∀ z : UpperHalfPlane, F z =
      Derivative.normalizedDerivOfComplex (⇑ModularForm.E₆) z -
        (6 : ℂ) * 12⁻¹ * EisensteinSeries.E2 z * ModularForm.E₆ z +
        (1 / 2 : ℂ) * (ModularForm.E₄ z * ModularForm.E₄ z) := by
    intro z
    change (ModularForm.mcast (by norm_num : (6 : ℤ) + 2 = 8) (serreDerivMF ModularForm.E₆)) z +
      (1 / 2 : ℂ) * (ModularForm.mcast (by norm_num : (4 : ℤ) + 4 = 8)
        (ModularForm.E₄.mul ModularForm.E₄)) z = _
    rw [ModularForm.coe_mcast, ModularForm.coe_mcast]
    simp [serreDerivMF]
    rfl
  have hF0 : F = 0 := by
    refine levelOne_eq_zero_of_tendsto_zero (k := 8) (by decide) F ?_
    have hD := isZeroAtImInfty_normalizedDeriv
      (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆ one_mem_strictPeriods_SL)
      ModularForm.E₆.holo' (ModularFormClass.bdd_at_infty ModularForm.E₆)
    have hE4 := MF_tendsto_coeff_zero ModularForm.E₄
    rw [E4_qCoeff_0] at hE4
    have hE6 := MF_tendsto_coeff_zero ModularForm.E₆
    rw [E6_qCoeff_0] at hE6
    have ht : Filter.Tendsto (⇑F) UpperHalfPlane.atImInfty
        (nhds (0 - (6 : ℂ) * 12⁻¹ * 1 * 1 + (1 / 2 : ℂ) * (1 * 1))) :=
      ((hD.sub ((tendsto_const_nhds.mul E2_tendsto_atImInfty).mul hE6)).add
        ((hE4.mul hE4).const_mul (1 / 2 : ℂ))).congr fun z => (hF_apply z).symm
    have hval : (0 : ℂ) - (6 : ℂ) * 12⁻¹ * 1 * 1 + (1 / 2 : ℂ) * (1 * 1) = 0 := by norm_num
    rwa [hval] at ht
  have hτ : F τ = 0 := by rw [hF0]; rfl
  rw [hF_apply] at hτ
  linear_combination 2 * hτ

/-- **Ramanujan ODE 3:** `12 * D E₂ = E₂ ^ 2 - E₄`. -/
theorem ramanujan_D_E2 (τ : UpperHalfPlane) :
    12 * Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ =
      EisensteinSeries.E2 τ ^ 2 - ModularForm.E₄ τ := by
  let gFun : UpperHalfPlane → ℂ := fun z =>
    12 * Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z - EisensteinSeries.E2 z ^ 2
  have hg_T : SlashAction.map (4 : ℤ) ModularGroup.T gFun = gFun := by
    have hE2_T : SlashAction.map (2 : ℤ) ModularGroup.T EisensteinSeries.E2 = EisensteinSeries.E2 := by
      rw [EisensteinSeries.E2_slash_action, EisensteinSeries.D2_T]; simp
    have hD_T : SlashAction.map (4 : ℤ) ModularGroup.T
        (Derivative.normalizedDerivOfComplex EisensteinSeries.E2) =
        Derivative.normalizedDerivOfComplex EisensteinSeries.E2 := by
      have h := Derivative.normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable
        (γ := ModularGroup.T)
      rw [hE2_T] at h
      have hT10 : (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by simp [ModularGroup.T]
      funext z
      have hz := congrFun h z
      simp only [hT10, Int.cast_zero, zero_div, mul_zero, zero_mul, Pi.sub_apply, sub_zero] at hz
      exact hz.symm
    funext z
    have hdenT : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) (z : ℂ) = 1 := by
      rw [mapGL_denom]; simp [ModularGroup.T]
    have h1 := congrFun hE2_T z
    have h2 := congrFun hD_T z
    rw [slash_SL2Z_apply, hdenT, one_zpow, mul_one] at h1 h2 ⊢
    dsimp only [gFun]
    rw [h1, h2]
  have hg_S : SlashAction.map (4 : ℤ) ModularGroup.S gFun = gFun := by
    have hE2_S := EisensteinSeries.E2_slash_action ModularGroup.S
    have hD_S := Derivative.normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable
      (γ := ModularGroup.S)
    rw [hE2_S] at hD_S
    have hconst : (1 : ℂ) / (2 * riemannZeta 2) * (2 * ↑Real.pi * Complex.I) =
        6 * Complex.I / ↑Real.pi := by
      rw [riemannZeta_two]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp [hpi]
    have hD2S_eq : ∀ z : UpperHalfPlane,
        (1 : ℂ) / (2 * riemannZeta 2) * EisensteinSeries.D2 ModularGroup.S z =
          6 * Complex.I / (↑Real.pi * (z : ℂ)) := by
      intro z
      rw [EisensteinSeries.D2_S z, ← mul_div_assoc, hconst]
      ring
    have hderiv_D2S : ∀ z : UpperHalfPlane,
        Derivative.normalizedDerivOfComplex
          (fun w : UpperHalfPlane => (1 : ℂ) / (2 * riemannZeta 2) * EisensteinSeries.D2 ModularGroup.S w) z =
          -3 / (↑Real.pi ^ 2 * (z : ℂ) ^ 2) := by
      intro z
      have hfun_eq : (fun w : UpperHalfPlane =>
          (1 : ℂ) / (2 * riemannZeta 2) * EisensteinSeries.D2 ModularGroup.S w) ∘
          UpperHalfPlane.ofComplex =ᶠ[nhds (z : ℂ)] (fun w : ℂ => (6 * Complex.I / ↑Real.pi) * w⁻¹) := by
        filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
        simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw, hD2S_eq]
        ring
      have hz0 : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
      have hd : HasDerivAt (fun w : ℂ => (6 * Complex.I / ↑Real.pi) * w⁻¹)
          ((6 * Complex.I / ↑Real.pi) * (-(z : ℂ) ^ 2)⁻¹) (z : ℂ) := by
        simpa using (hasDerivAt_inv hz0).const_mul (6 * Complex.I / ↑Real.pi)
      rw [Derivative.normalizedDerivOfComplex, (hd.congr_of_eventuallyEq hfun_eq).deriv]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp [hpi, hz0, Complex.I_ne_zero]
      norm_num
    have hmd_D2S : MDiff (fun w : UpperHalfPlane =>
        (1 : ℂ) / (2 * riemannZeta 2) * EisensteinSeries.D2 ModularGroup.S w) := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      refine ((differentiableOn_const (6 * Complex.I / ↑Real.pi)).mul
        (differentiableOn_id.inv fun w hw => by
          intro h0; simp only [id_eq] at h0; rw [h0] at hw; simp at hw)).congr fun w hw => ?_
      simp only [Set.mem_ofPred_eq] at hw
      change (1 : ℂ) / (2 * riemannZeta 2) * EisensteinSeries.D2 ModularGroup.S
          (UpperHalfPlane.ofComplex w) = (6 * Complex.I / ↑Real.pi) * w⁻¹
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw, hD2S_eq]
      ring
    funext z
    have hDS_z := congrFun hD_S z
    have hsub_D : Derivative.normalizedDerivOfComplex
        (EisensteinSeries.E2 - (1 / (2 * riemannZeta 2)) • EisensteinSeries.D2 ModularGroup.S) z =
        Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z -
          Derivative.normalizedDerivOfComplex
            (fun w => (1 / (2 * riemannZeta 2)) * EisensteinSeries.D2 ModularGroup.S w) z :=
      congrFun (Derivative.normalizedDerivOfComplex_sub _ _ E2_mdifferentiable hmd_D2S) z
    rw [hsub_D, hderiv_D2S z] at hDS_z
    have hdenS : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) (z : ℂ) = (z : ℂ) := by
      rw [mapGL_denom]; simp [ModularGroup.S]
    have hS10 : (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by simp [ModularGroup.S]
    have hE2S_z : EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) *
        (z : ℂ) ^ (-2 : ℤ) = EisensteinSeries.E2 z - 6 * Complex.I / (↑Real.pi * (z : ℂ)) := by
      have h1 := congrFun hE2_S z
      rw [slash_SL2Z_apply, hdenS] at h1
      change EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) *
          (z : ℂ) ^ (-2 : ℤ) =
        EisensteinSeries.E2 z - (1 : ℂ) / (2 * riemannZeta 2) * EisensteinSeries.D2 ModularGroup.S z at h1
      rwa [hD2S_eq] at h1
    have hDS_slash : SlashAction.map (2 + 2 : ℤ) ModularGroup.S
        (Derivative.normalizedDerivOfComplex EisensteinSeries.E2) z =
        Derivative.normalizedDerivOfComplex EisensteinSeries.E2
          (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) * (z : ℂ) ^ (-4 : ℤ) := by
      rw [slash_SL2Z_apply, hdenS]; norm_num
    change Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z -
        -3 / (↑Real.pi ^ 2 * (z : ℂ) ^ 2) =
      SlashAction.map (2 + 2 : ℤ) ModularGroup.S
          (Derivative.normalizedDerivOfComplex EisensteinSeries.E2) z -
        (2 : ℂ) * (2 * ↑Real.pi * Complex.I)⁻¹ *
          ((↑(ModularGroup.S 1 0) : ℂ) /
            UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) (z : ℂ)) *
          (EisensteinSeries.E2 z - (1 / (2 * riemannZeta 2)) * EisensteinSeries.D2 ModularGroup.S z) at hDS_z
    rw [hDS_slash, hS10, Int.cast_one, hdenS, hD2S_eq] at hDS_z
    rw [slash_SL2Z_apply, hdenS]
    dsimp only [gFun]
    have hz0 : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hpow4 : (z : ℂ) ^ (-4 : ℤ) = ((z : ℂ) ^ (-2 : ℤ)) ^ 2 := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    have hE2_sq : EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) ^ 2 *
        (z : ℂ) ^ (-4 : ℤ) = (EisensteinSeries.E2 z - 6 * Complex.I / (↑Real.pi * (z : ℂ))) ^ 2 := by
      rw [hpow4, ← mul_pow, hE2S_z]
    have hD_val : Derivative.normalizedDerivOfComplex EisensteinSeries.E2
          (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) * (z : ℂ) ^ (-4 : ℤ) =
        Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z -
          (-3 / (↑Real.pi ^ 2 * (z : ℂ) ^ 2)) +
          (2 : ℂ) * (2 * ↑Real.pi * Complex.I)⁻¹ * (1 / (z : ℂ)) *
            (EisensteinSeries.E2 z - 6 * Complex.I / (↑Real.pi * (z : ℂ))) := by
      linear_combination -hDS_z
    calc (12 * Derivative.normalizedDerivOfComplex EisensteinSeries.E2
            (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) -
          EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) ^ 2) *
          (z : ℂ) ^ (-4 : ℤ)
        = 12 * (Derivative.normalizedDerivOfComplex EisensteinSeries.E2
              (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) * (z : ℂ) ^ (-4 : ℤ)) -
          (EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) ^ 2 *
            (z : ℂ) ^ (-4 : ℤ)) := by ring
      _ = 12 * (Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z -
            (-3 / (↑Real.pi ^ 2 * (z : ℂ) ^ 2)) +
            (2 : ℂ) * (2 * ↑Real.pi * Complex.I)⁻¹ * (1 / (z : ℂ)) *
              (EisensteinSeries.E2 z - 6 * Complex.I / (↑Real.pi * (z : ℂ)))) -
          (EisensteinSeries.E2 z - 6 * Complex.I / (↑Real.pi * (z : ℂ))) ^ 2 := by
            rw [hD_val, hE2_sq]
      _ = 12 * Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z -
            EisensteinSeries.E2 z ^ 2 := by
            field_simp [hpi, hz0, Complex.I_ne_zero]
            ring_nf
            rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]
            ring
  have hg_inv : ∀ γ ∈ SL2Z_GL, SlashAction.map (4 : ℤ) γ gFun = gFun := by
    rintro _ ⟨γ, rfl⟩
    rw [slash_mapGL_eq_SL_slash]
    exact SlashInvariantForm.slash_action_generators_SL2Z hg_S hg_T γ
  have hDE2_zero : UpperHalfPlane.IsZeroAtImInfty
      (Derivative.normalizedDerivOfComplex EisensteinSeries.E2) :=
    isZeroAtImInfty_normalizedDeriv E2_periodic_one E2_mdifferentiable
      EisensteinSeries.isBoundedAtImInfty_E2
  let gMF : ModularForm SL2Z_GL 4 :=
    { toSlashInvariantForm := { toFun := gFun, slash_action_eq' := hg_inv }
      holo' := by
        rw [UpperHalfPlane.mdifferentiable_iff]
        have h1 := UpperHalfPlane.mdifferentiable_iff.mp
          (Derivative.normalizedDerivOfComplex_mdifferentiable E2_mdifferentiable)
        have h2 := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
        exact ((differentiableOn_const 12).mul h1).sub (h2.pow 2)
      bdd_at_cusps' := by
        intro c hc
        rcases isCusp_SL2Z_iff'.mp hc with ⟨γ, rfl⟩
        rw [OnePoint.isBoundedAt_iff (g := Matrix.SpecialLinearGroup.mapGL ℝ γ) rfl,
          hg_inv _ ⟨γ, rfl⟩]
        obtain ⟨M1, A1, h1⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hDE2_zero.isBoundedAtImInfty
        obtain ⟨M2, A2, h2⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp
          EisensteinSeries.isBoundedAtImInfty_E2
        rw [UpperHalfPlane.isBoundedAtImInfty_iff]
        refine ⟨12 * M1 + M2 ^ 2, max A1 A2, fun z hz => ?_⟩
        dsimp only [gFun]
        calc ‖12 * Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z -
              EisensteinSeries.E2 z ^ 2‖
            ≤ ‖12 * Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z‖ +
              ‖EisensteinSeries.E2 z ^ 2‖ := norm_sub_le _ _
          _ = 12 * ‖Derivative.normalizedDerivOfComplex EisensteinSeries.E2 z‖ +
              ‖EisensteinSeries.E2 z‖ ^ 2 := by simp [norm_pow]
          _ ≤ 12 * M1 + M2 ^ 2 := add_le_add
              (mul_le_mul_of_nonneg_left (h1 z (le_of_max_le_left hz)) (by norm_num))
              (pow_le_pow_left₀ (norm_nonneg _) (h2 z (le_of_max_le_right hz)) 2) }
  let F : ModularForm SL2Z_GL 4 := gMF + ModularForm.E₄
  have hF0 : F = 0 := by
    refine levelOne_eq_zero_of_tendsto_zero (k := 4) (by decide) F ?_
    have hE4 := MF_tendsto_coeff_zero ModularForm.E₄
    rw [E4_qCoeff_0] at hE4
    have ht : Filter.Tendsto (⇑F) UpperHalfPlane.atImInfty (nhds (12 * 0 - 1 ^ 2 + 1)) := by
      refine (((hDE2_zero.const_mul 12).sub (E2_tendsto_atImInfty.pow 2)).add hE4).congr fun z => rfl
    have hval : (12 : ℂ) * 0 - 1 ^ 2 + 1 = 0 := by norm_num
    rwa [hval] at ht
  have hτ : F τ = 0 := by rw [hF0]; rfl
  change 12 * Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ -
      EisensteinSeries.E2 τ ^ 2 + ModularForm.E₄ τ = 0 at hτ
  linear_combination hτ
end

section
open UpperHalfPlane ModularForm EisensteinSeries Derivative
open scoped Manifold ModularForm Pointwise

/-! ### Part 1: `q`-expansion product helpers and the three `Γ₀(3)` identities -/

private lemma qCoeff_mul_0 (p q : PowerSeries ℂ) :
    PowerSeries.coeff 0 (p * q) = PowerSeries.coeff 0 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul]; simp

private lemma qCoeff_mul_1 (p q : PowerSeries ℂ) :
    PowerSeries.coeff 1 (p * q) =
      PowerSeries.coeff 0 p * PowerSeries.coeff 1 q +
      PowerSeries.coeff 1 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul]
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [h]; simp

private lemma qCoeff_mul_2 (p q : PowerSeries ℂ) :
    PowerSeries.coeff 2 (p * q) =
      PowerSeries.coeff 0 p * PowerSeries.coeff 2 q +
      PowerSeries.coeff 1 p * PowerSeries.coeff 1 q +
      PowerSeries.coeff 2 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul]
  have h : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [h]; simp; ring

private lemma E4_scale3_qCoeff_0 :
    PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 (⇑(scale3 ModularForm.E₄))) = 1 := by
  rw [qExpansion_coeff_scale3]; simp [E4_qCoeff_0]

private lemma E4_scale3_qCoeff_1 :
    PowerSeries.coeff 1 (UpperHalfPlane.qExpansion 1 (⇑(scale3 ModularForm.E₄))) = 0 := by
  rw [qExpansion_coeff_scale3]; simp

private lemma E6_scale3_qCoeff_0 :
    PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 (⇑(scale3 ModularForm.E₆))) = 1 := by
  rw [qExpansion_coeff_scale3]; simp [E6_qCoeff_0]

private lemma E6_scale3_qCoeff_1 :
    PowerSeries.coeff 1 (UpperHalfPlane.qExpansion 1 (⇑(scale3 ModularForm.E₆))) = 0 := by
  rw [qExpansion_coeff_scale3]; simp

private lemma E6_scale3_qCoeff_2 :
    PowerSeries.coeff 2 (UpperHalfPlane.qExpansion 1 (⇑(scale3 ModularForm.E₆))) = 0 := by
  rw [qExpansion_coeff_scale3]; simp

/-- **Weight 4 `Γ₀(3)` identity:** `10 a₂(τ)² = E₄(τ) + 9 E₄(3τ)`. -/
theorem weight4_identity (τ : UpperHalfPlane) :
    10 * a2Fun τ ^ 2 = ModularForm.E₄ τ + 9 * ModularForm.E₄ (mulThree τ) := by
  let a2_sq : ModularForm Gamma0_3 4 :=
    ModularForm.mcast (by norm_num : (2 : ℤ) + 2 = 4) (a2MF.mul a2MF)
  let E4_1 : ModularForm Gamma0_3 4 := restrictGamma0_3 ModularForm.E₄
  let E4_3 : ModularForm Gamma0_3 4 := scale3 ModularForm.E₄
  let F : ModularForm Gamma0_3 4 := (10 : ℂ) • a2_sq - (E4_1 + (9 : ℂ) • E4_3)
  have hqF : UpperHalfPlane.qExpansion 1 (⇑F) =
      (10 : ℂ) • (UpperHalfPlane.qExpansion 1 (⇑a2MF) * UpperHalfPlane.qExpansion 1 (⇑a2MF)) -
      (UpperHalfPlane.qExpansion 1 (⇑E4_1) + (9 : ℂ) • UpperHalfPlane.qExpansion 1 (⇑E4_3)) := by
    have h1 := ModularForm.qExpansion_sub (by norm_num) one_mem_strictPeriods_Gamma0_3
      ((10 : ℂ) • a2_sq) (E4_1 + (9 : ℂ) • E4_3)
    have h2 := ModularForm.qExpansion_smul (by norm_num) one_mem_strictPeriods_Gamma0_3 (10 : ℂ) a2_sq
    have h3 := ModularForm.qExpansion_add (by norm_num) one_mem_strictPeriods_Gamma0_3 E4_1 ((9 : ℂ) • E4_3)
    have h4 := ModularForm.qExpansion_smul (by norm_num) one_mem_strictPeriods_Gamma0_3 (9 : ℂ) E4_3
    have h5 : UpperHalfPlane.qExpansion 1 (⇑a2_sq) =
        UpperHalfPlane.qExpansion 1 (⇑a2MF) * UpperHalfPlane.qExpansion 1 (⇑a2MF) :=
      ModularForm.qExpansion_mul (by norm_num) one_mem_strictPeriods_Gamma0_3 a2MF a2MF
    change UpperHalfPlane.qExpansion 1 (⇑((10 : ℂ) • a2_sq) - ⇑(E4_1 + (9 : ℂ) • E4_3)) = _
    rw [h1]
    change UpperHalfPlane.qExpansion 1 ((10 : ℂ) • ⇑a2_sq) -
        UpperHalfPlane.qExpansion 1 (⇑E4_1 + ⇑((9 : ℂ) • E4_3)) = _
    rw [h2, h3, h5]
    change (10 : ℂ) • _ - (UpperHalfPlane.qExpansion 1 (⇑E4_1) +
        UpperHalfPlane.qExpansion 1 ((9 : ℂ) • ⇑E4_3)) = _
    rw [h4]
  have hF0 : F = 0 := by
    refine sturm_bound_Gamma0_3 (k := 4) F fun n hn => ?_
    have hn' : n = 0 ∨ n = 1 := by omega
    rw [hqF]
    rcases hn' with rfl | rfl
    · simp only [map_sub, map_add, map_smul, smul_eq_mul, qCoeff_mul_0,
        E4_1, E4_3, a2_qCoeff_0, E4_scale3_qCoeff_0, qExpansion_coeff_restrictGamma0_3, E4_qCoeff_0]
      norm_num
    · simp only [map_sub, map_add, map_smul, smul_eq_mul, qCoeff_mul_1,
        E4_1, E4_3, a2_qCoeff_0, a2_qCoeff_1, E4_scale3_qCoeff_1, qExpansion_coeff_restrictGamma0_3, E4_qCoeff_1]
      norm_num
  have hτ : F τ = 0 := by rw [hF0]; rfl
  have hF_apply : F τ = 10 * a2Fun τ ^ 2 - (ModularForm.E₄ τ + 9 * ModularForm.E₄ (mulThree τ)) := by
    change 10 * ((a2_sq : ModularForm Gamma0_3 4) τ) - (E4_1 τ + 9 * E4_3 τ) = _
    have ha : a2_sq τ = a2Fun τ * a2Fun τ := by
      dsimp [a2_sq]; rw [ModularForm.coe_mcast]; rfl
    rw [ha]; simp [E4_1, E4_3]; ring
  rw [hF_apply] at hτ
  linear_combination hτ

/-- **Weight 6 `Γ₀(3)` identity:** `E₆(τ) + 27 E₆(3τ) = 35 a₂(τ)³ - 7 a₂(τ) E₄(τ)`. -/
theorem weight6_identity (τ : UpperHalfPlane) :
    ModularForm.E₆ τ + 27 * ModularForm.E₆ (mulThree τ) =
      35 * a2Fun τ ^ 3 - 7 * a2Fun τ * ModularForm.E₄ τ := by
  let a2_sq : ModularForm Gamma0_3 4 :=
    ModularForm.mcast (by norm_num : (2 : ℤ) + 2 = 4) (a2MF.mul a2MF)
  let a2_cu : ModularForm Gamma0_3 6 :=
    ModularForm.mcast (by norm_num : (4 : ℤ) + 2 = 6) (a2_sq.mul a2MF)
  let E4_1 : ModularForm Gamma0_3 4 := restrictGamma0_3 ModularForm.E₄
  let a2E4 : ModularForm Gamma0_3 6 :=
    ModularForm.mcast (by norm_num : (2 : ℤ) + 4 = 6) (a2MF.mul E4_1)
  let E6_1 : ModularForm Gamma0_3 6 := restrictGamma0_3 ModularForm.E₆
  let E6_3 : ModularForm Gamma0_3 6 := scale3 ModularForm.E₆
  let F : ModularForm Gamma0_3 6 := (E6_1 + (27 : ℂ) • E6_3) - ((35 : ℂ) • a2_cu - (7 : ℂ) • a2E4)
  have hqa2_sq : UpperHalfPlane.qExpansion 1 (⇑a2_sq) =
      UpperHalfPlane.qExpansion 1 (⇑a2MF) * UpperHalfPlane.qExpansion 1 (⇑a2MF) :=
    ModularForm.qExpansion_mul (by norm_num) one_mem_strictPeriods_Gamma0_3 a2MF a2MF
  have hqa2_cu : UpperHalfPlane.qExpansion 1 (⇑a2_cu) =
      UpperHalfPlane.qExpansion 1 (⇑a2_sq) * UpperHalfPlane.qExpansion 1 (⇑a2MF) :=
    ModularForm.qExpansion_mul (by norm_num) one_mem_strictPeriods_Gamma0_3 a2_sq a2MF
  have hqa2E4 : UpperHalfPlane.qExpansion 1 (⇑a2E4) =
      UpperHalfPlane.qExpansion 1 (⇑a2MF) * UpperHalfPlane.qExpansion 1 (⇑E4_1) :=
    ModularForm.qExpansion_mul (by norm_num) one_mem_strictPeriods_Gamma0_3 a2MF E4_1
  have hqF : UpperHalfPlane.qExpansion 1 (⇑F) =
      (UpperHalfPlane.qExpansion 1 (⇑E6_1) + (27 : ℂ) • UpperHalfPlane.qExpansion 1 (⇑E6_3)) -
      ((35 : ℂ) • UpperHalfPlane.qExpansion 1 (⇑a2_cu) - (7 : ℂ) • UpperHalfPlane.qExpansion 1 (⇑a2E4)) := by
    have h1 := ModularForm.qExpansion_sub (by norm_num) one_mem_strictPeriods_Gamma0_3
      (E6_1 + (27 : ℂ) • E6_3) ((35 : ℂ) • a2_cu - (7 : ℂ) • a2E4)
    have h2 := ModularForm.qExpansion_add (by norm_num) one_mem_strictPeriods_Gamma0_3 E6_1 ((27 : ℂ) • E6_3)
    have h3 := ModularForm.qExpansion_smul (by norm_num) one_mem_strictPeriods_Gamma0_3 (27 : ℂ) E6_3
    have h4 := ModularForm.qExpansion_sub (by norm_num) one_mem_strictPeriods_Gamma0_3 ((35 : ℂ) • a2_cu) ((7 : ℂ) • a2E4)
    have h5 := ModularForm.qExpansion_smul (by norm_num) one_mem_strictPeriods_Gamma0_3 (35 : ℂ) a2_cu
    have h6 := ModularForm.qExpansion_smul (by norm_num) one_mem_strictPeriods_Gamma0_3 (7 : ℂ) a2E4
    change UpperHalfPlane.qExpansion 1 (⇑(E6_1 + (27 : ℂ) • E6_3) - ⇑((35 : ℂ) • a2_cu - (7 : ℂ) • a2E4)) = _
    rw [h1]
    change UpperHalfPlane.qExpansion 1 (⇑E6_1 + ⇑((27 : ℂ) • E6_3)) -
        UpperHalfPlane.qExpansion 1 (⇑((35 : ℂ) • a2_cu) - ⇑((7 : ℂ) • a2E4)) = _
    rw [h2, h4]
    change (UpperHalfPlane.qExpansion 1 (⇑E6_1) + UpperHalfPlane.qExpansion 1 ((27 : ℂ) • ⇑E6_3)) -
        (UpperHalfPlane.qExpansion 1 ((35 : ℂ) • ⇑a2_cu) - UpperHalfPlane.qExpansion 1 ((7 : ℂ) • ⇑a2E4)) = _
    rw [h3, h5, h6]
  have ha2sq_0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 (⇑a2_sq)) = 1 := by
    rw [hqa2_sq, qCoeff_mul_0, a2_qCoeff_0]; norm_num
  have ha2sq_1 : PowerSeries.coeff 1 (UpperHalfPlane.qExpansion 1 (⇑a2_sq)) = 24 := by
    rw [hqa2_sq, qCoeff_mul_1, a2_qCoeff_0, a2_qCoeff_1]; norm_num
  have ha2sq_2 : PowerSeries.coeff 2 (UpperHalfPlane.qExpansion 1 (⇑a2_sq)) = 216 := by
    rw [hqa2_sq, qCoeff_mul_2, a2_qCoeff_0, a2_qCoeff_1, a2_qCoeff_2]; norm_num
  have hF0 : F = 0 := by
    refine sturm_bound_Gamma0_3 (k := 6) F fun n hn => ?_
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rw [hqF, hqa2_cu, hqa2E4]
    rcases hn' with rfl | rfl | rfl
    · simp only [map_sub, map_add, map_smul, smul_eq_mul, qCoeff_mul_0,
        E4_1, E6_1, E6_3, ha2sq_0, a2_qCoeff_0, E6_scale3_qCoeff_0, qExpansion_coeff_restrictGamma0_3,
        E4_qCoeff_0, E6_qCoeff_0]
      norm_num
    · simp only [map_sub, map_add, map_smul, smul_eq_mul, qCoeff_mul_1,
        E4_1, E6_1, E6_3, ha2sq_0, ha2sq_1, a2_qCoeff_0, a2_qCoeff_1, E6_scale3_qCoeff_1,
        qExpansion_coeff_restrictGamma0_3, E4_qCoeff_0, E4_qCoeff_1, E6_qCoeff_1]
      norm_num
    · simp only [map_sub, map_add, map_smul, smul_eq_mul, qCoeff_mul_2,
        E4_1, E6_1, E6_3, ha2sq_0, ha2sq_1, ha2sq_2, a2_qCoeff_0, a2_qCoeff_1, a2_qCoeff_2, E6_scale3_qCoeff_2,
        qExpansion_coeff_restrictGamma0_3, E4_qCoeff_0, E4_qCoeff_1, E4_qCoeff_2, E6_qCoeff_2]
      norm_num
  have hτ : F τ = 0 := by rw [hF0]; rfl
  have hF_apply : F τ = (ModularForm.E₆ τ + 27 * ModularForm.E₆ (mulThree τ)) -
      (35 * a2Fun τ ^ 3 - 7 * a2Fun τ * ModularForm.E₄ τ) := by
    change (E6_1 τ + 27 * E6_3 τ) - (35 * a2_cu τ - 7 * a2E4 τ) = _
    have ha2 : a2_sq τ = a2Fun τ * a2Fun τ := by dsimp [a2_sq]; rw [ModularForm.coe_mcast]; rfl
    have ha3 : a2_cu τ = a2Fun τ * a2Fun τ * a2Fun τ := by
      dsimp [a2_cu]; rw [ModularForm.coe_mcast]; change a2_sq τ * a2MF τ = _; rw [ha2]; rfl
    have hae : a2E4 τ = a2Fun τ * ModularForm.E₄ τ := by
      dsimp [a2E4]; rw [ModularForm.coe_mcast]; rfl
    rw [ha3, hae]; simp [E6_1, E6_3]; ring
  rw [hF_apply] at hτ
  linear_combination hτ

/-- **Weight 8 `Γ₀(3)` identity:** `8 a₂ E₆ = 27 a₂⁴ - 18 a₂² E₄ - E₄²`. -/
theorem weight8_identity (τ : UpperHalfPlane) :
    8 * a2Fun τ * ModularForm.E₆ τ =
      27 * a2Fun τ ^ 4 - 18 * a2Fun τ ^ 2 * ModularForm.E₄ τ - ModularForm.E₄ τ ^ 2 := by
  let a2_sq : ModularForm Gamma0_3 4 :=
    ModularForm.mcast (by norm_num : (2 : ℤ) + 2 = 4) (a2MF.mul a2MF)
  let E4_1 : ModularForm Gamma0_3 4 := restrictGamma0_3 ModularForm.E₄
  let E6_1 : ModularForm Gamma0_3 6 := restrictGamma0_3 ModularForm.E₆
  let a2E6 : ModularForm Gamma0_3 8 :=
    ModularForm.mcast (by norm_num : (2 : ℤ) + 6 = 8) (a2MF.mul E6_1)
  let a2_4 : ModularForm Gamma0_3 8 :=
    ModularForm.mcast (by norm_num : (4 : ℤ) + 4 = 8) (a2_sq.mul a2_sq)
  let a2sqE4 : ModularForm Gamma0_3 8 :=
    ModularForm.mcast (by norm_num : (4 : ℤ) + 4 = 8) (a2_sq.mul E4_1)
  let E4_sq : ModularForm Gamma0_3 8 :=
    ModularForm.mcast (by norm_num : (4 : ℤ) + 4 = 8) (E4_1.mul E4_1)
  let F : ModularForm Gamma0_3 8 :=
    (8 : ℂ) • a2E6 - ((27 : ℂ) • a2_4 - (18 : ℂ) • a2sqE4 - E4_sq)
  have hqa2_sq : UpperHalfPlane.qExpansion 1 (⇑a2_sq) =
      UpperHalfPlane.qExpansion 1 (⇑a2MF) * UpperHalfPlane.qExpansion 1 (⇑a2MF) :=
    ModularForm.qExpansion_mul (by norm_num) one_mem_strictPeriods_Gamma0_3 a2MF a2MF
  have hqa2E6 : UpperHalfPlane.qExpansion 1 (⇑a2E6) =
      UpperHalfPlane.qExpansion 1 (⇑a2MF) * UpperHalfPlane.qExpansion 1 (⇑E6_1) :=
    ModularForm.qExpansion_mul (by norm_num) one_mem_strictPeriods_Gamma0_3 a2MF E6_1
  have hqa2_4 : UpperHalfPlane.qExpansion 1 (⇑a2_4) =
      UpperHalfPlane.qExpansion 1 (⇑a2_sq) * UpperHalfPlane.qExpansion 1 (⇑a2_sq) :=
    ModularForm.qExpansion_mul (by norm_num) one_mem_strictPeriods_Gamma0_3 a2_sq a2_sq
  have hqa2sqE4 : UpperHalfPlane.qExpansion 1 (⇑a2sqE4) =
      UpperHalfPlane.qExpansion 1 (⇑a2_sq) * UpperHalfPlane.qExpansion 1 (⇑E4_1) :=
    ModularForm.qExpansion_mul (by norm_num) one_mem_strictPeriods_Gamma0_3 a2_sq E4_1
  have hqE4_sq : UpperHalfPlane.qExpansion 1 (⇑E4_sq) =
      UpperHalfPlane.qExpansion 1 (⇑E4_1) * UpperHalfPlane.qExpansion 1 (⇑E4_1) :=
    ModularForm.qExpansion_mul (by norm_num) one_mem_strictPeriods_Gamma0_3 E4_1 E4_1
  have hqF : UpperHalfPlane.qExpansion 1 (⇑F) =
      (8 : ℂ) • UpperHalfPlane.qExpansion 1 (⇑a2E6) -
      ((27 : ℂ) • UpperHalfPlane.qExpansion 1 (⇑a2_4) -
        (18 : ℂ) • UpperHalfPlane.qExpansion 1 (⇑a2sqE4) -
        UpperHalfPlane.qExpansion 1 (⇑E4_sq)) := by
    have h1 := ModularForm.qExpansion_sub (by norm_num) one_mem_strictPeriods_Gamma0_3
      ((8 : ℂ) • a2E6) ((27 : ℂ) • a2_4 - (18 : ℂ) • a2sqE4 - E4_sq)
    have h2 := ModularForm.qExpansion_smul (by norm_num) one_mem_strictPeriods_Gamma0_3 (8 : ℂ) a2E6
    have h3 := ModularForm.qExpansion_sub (by norm_num) one_mem_strictPeriods_Gamma0_3
      ((27 : ℂ) • a2_4 - (18 : ℂ) • a2sqE4) E4_sq
    have h4 := ModularForm.qExpansion_sub (by norm_num) one_mem_strictPeriods_Gamma0_3
      ((27 : ℂ) • a2_4) ((18 : ℂ) • a2sqE4)
    have h5 := ModularForm.qExpansion_smul (by norm_num) one_mem_strictPeriods_Gamma0_3 (27 : ℂ) a2_4
    have h6 := ModularForm.qExpansion_smul (by norm_num) one_mem_strictPeriods_Gamma0_3 (18 : ℂ) a2sqE4
    change UpperHalfPlane.qExpansion 1 (⇑((8 : ℂ) • a2E6) - ⇑((27 : ℂ) • a2_4 - (18 : ℂ) • a2sqE4 - E4_sq)) = _
    rw [h1]
    change UpperHalfPlane.qExpansion 1 ((8 : ℂ) • ⇑a2E6) -
        UpperHalfPlane.qExpansion 1 (⇑((27 : ℂ) • a2_4 - (18 : ℂ) • a2sqE4) - ⇑E4_sq) = _
    rw [h2, h3]
    change _ - (UpperHalfPlane.qExpansion 1 (⇑((27 : ℂ) • a2_4) - ⇑((18 : ℂ) • a2sqE4)) - _) = _
    rw [h4]
    change _ - ((UpperHalfPlane.qExpansion 1 ((27 : ℂ) • ⇑a2_4) - UpperHalfPlane.qExpansion 1 ((18 : ℂ) • ⇑a2sqE4)) - _) = _
    rw [h5, h6]
  have ha2sq_0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 (⇑a2_sq)) = 1 := by
    rw [hqa2_sq, qCoeff_mul_0, a2_qCoeff_0]; norm_num
  have ha2sq_1 : PowerSeries.coeff 1 (UpperHalfPlane.qExpansion 1 (⇑a2_sq)) = 24 := by
    rw [hqa2_sq, qCoeff_mul_1, a2_qCoeff_0, a2_qCoeff_1]; norm_num
  have ha2sq_2 : PowerSeries.coeff 2 (UpperHalfPlane.qExpansion 1 (⇑a2_sq)) = 216 := by
    rw [hqa2_sq, qCoeff_mul_2, a2_qCoeff_0, a2_qCoeff_1, a2_qCoeff_2]; norm_num
  have hF0 : F = 0 := by
    refine sturm_bound_Gamma0_3 (k := 8) F fun n hn => ?_
    have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rw [hqF, hqa2E6, hqa2_4, hqa2sqE4, hqE4_sq]
    rcases hn' with rfl | rfl | rfl
    · simp only [map_sub, map_smul, smul_eq_mul, qCoeff_mul_0,
        E4_1, E6_1, ha2sq_0, a2_qCoeff_0, qExpansion_coeff_restrictGamma0_3, E4_qCoeff_0, E6_qCoeff_0]
      norm_num
    · simp only [map_sub, map_smul, smul_eq_mul, qCoeff_mul_1,
        E4_1, E6_1, ha2sq_0, ha2sq_1, a2_qCoeff_0, a2_qCoeff_1, qExpansion_coeff_restrictGamma0_3,
        E4_qCoeff_0, E4_qCoeff_1, E6_qCoeff_0, E6_qCoeff_1]
      norm_num
    · simp only [map_sub, map_smul, smul_eq_mul, qCoeff_mul_2,
        E4_1, E6_1, ha2sq_0, ha2sq_1, ha2sq_2, a2_qCoeff_0, a2_qCoeff_1, a2_qCoeff_2,
        qExpansion_coeff_restrictGamma0_3, E4_qCoeff_0, E4_qCoeff_1, E4_qCoeff_2,
        E6_qCoeff_0, E6_qCoeff_1, E6_qCoeff_2]
      norm_num
  have hτ : F τ = 0 := by rw [hF0]; rfl
  have hF_apply : F τ = 8 * a2Fun τ * ModularForm.E₆ τ -
      (27 * a2Fun τ ^ 4 - 18 * a2Fun τ ^ 2 * ModularForm.E₄ τ - ModularForm.E₄ τ ^ 2) := by
    change 8 * a2E6 τ - (27 * a2_4 τ - 18 * a2sqE4 τ - E4_sq τ) = _
    have ha2 : a2_sq τ = a2Fun τ * a2Fun τ := by dsimp [a2_sq]; rw [ModularForm.coe_mcast]; rfl
    have h1 : a2E6 τ = a2Fun τ * ModularForm.E₆ τ := by dsimp [a2E6]; rw [ModularForm.coe_mcast]; rfl
    have h2 : a2_4 τ = a2_sq τ * a2_sq τ := by dsimp [a2_4]; rw [ModularForm.coe_mcast]; rfl
    have h3 : a2sqE4 τ = a2_sq τ * ModularForm.E₄ τ := by dsimp [a2sqE4]; rw [ModularForm.coe_mcast]; rfl
    have h4 : E4_sq τ = ModularForm.E₄ τ * ModularForm.E₄ τ := by dsimp [E4_sq]; rw [ModularForm.coe_mcast]; rfl
    rw [h1, h2, h3, h4, ha2]; ring
  rw [hF_apply] at hτ
  linear_combination hτ

/-! ### Part 2: Pure algebraic consequences & the Hauptmodul `t(τ) = (η(τ) / η(3τ)) ^ 12` -/

theorem weight8_E6_scale3 (τ : UpperHalfPlane) :
    216 * a2Fun τ * ModularForm.E₆ (mulThree τ) =
      253 * a2Fun τ ^ 4 - 38 * a2Fun τ ^ 2 * ModularForm.E₄ τ + ModularForm.E₄ τ ^ 2 := by
  have h6 := weight6_identity τ
  have h8 := weight8_identity τ
  linear_combination 8 * a2Fun τ * h6 - h8

theorem discriminant_poly_eq (τ : UpperHalfPlane) :
    110592 * a2Fun τ ^ 2 * ModularForm.discriminant τ =
      (ModularForm.E₄ τ - a2Fun τ ^ 2) * (9 * a2Fun τ ^ 2 - ModularForm.E₄ τ) ^ 3 := by
  have hd := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
  have h8 := weight8_identity τ
  linear_combination 110592 * a2Fun τ ^ 2 * hd - (8 * a2Fun τ * ModularForm.E₆ τ +
    (27 * a2Fun τ ^ 4 - 18 * a2Fun τ ^ 2 * ModularForm.E₄ τ - ModularForm.E₄ τ ^ 2)) * h8

theorem discriminant_scale3_poly_eq (τ : UpperHalfPlane) :
    80621568 * a2Fun τ ^ 2 * ModularForm.discriminant (mulThree τ) =
      (ModularForm.E₄ τ - a2Fun τ ^ 2) ^ 3 * (9 * a2Fun τ ^ 2 - ModularForm.E₄ τ) := by
  have hd := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (mulThree τ)
  have h4 := weight4_identity τ
  have h83 := weight8_E6_scale3 τ
  have hE43 : ModularForm.E₄ (mulThree τ) = (10 * a2Fun τ ^ 2 - ModularForm.E₄ τ) / 9 := by
    linear_combination -h4 / 9
  rw [hE43] at hd
  linear_combination 80621568 * a2Fun τ ^ 2 * hd - (216 * a2Fun τ * ModularForm.E₆ (mulThree τ) +
    (253 * a2Fun τ ^ 4 - 38 * a2Fun τ ^ 2 * ModularForm.E₄ τ + ModularForm.E₄ τ ^ 2)) * h83

theorem discriminant_ratio_poly_eq (τ : UpperHalfPlane) :
    ModularForm.discriminant τ * (ModularForm.E₄ τ - a2Fun τ ^ 2) ^ 2 =
      ModularForm.discriminant (mulThree τ) * (243 * a2Fun τ ^ 2 - 27 * ModularForm.E₄ τ) ^ 2 := by
  by_cases ha : a2Fun τ = 0
  · have h8 := weight8_identity τ
    rw [ha] at h8
    have hE4_sq : ModularForm.E₄ τ ^ 2 = 0 := by linear_combination h8
    have hE4 : ModularForm.E₄ τ = 0 := sq_eq_zero_iff.mp hE4_sq
    simp [ha, hE4]
  · have hd1 := discriminant_poly_eq τ
    have hd3 := discriminant_scale3_poly_eq τ
    have hmul : 80621568 * a2Fun τ ^ 2 *
        (ModularForm.discriminant τ * (ModularForm.E₄ τ - a2Fun τ ^ 2) ^ 2 -
          ModularForm.discriminant (mulThree τ) * (243 * a2Fun τ ^ 2 - 27 * ModularForm.E₄ τ) ^ 2) = 0 := by
      linear_combination 729 * (ModularForm.E₄ τ - a2Fun τ ^ 2) ^ 2 * hd1 -
        (243 * a2Fun τ ^ 2 - 27 * ModularForm.E₄ τ) ^ 2 * hd3
    have hne : (80621568 : ℂ) * a2Fun τ ^ 2 ≠ 0 := by
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)
    have h0 := (mul_eq_zero.mp hmul).resolve_left hne
    linear_combination h0

/-- The level-3 Hauptmodul `t(τ) = (η(τ) / η(3τ)) ^ 12`. -/
noncomputable def tFn (τ : UpperHalfPlane) : ℂ :=
  (ModularForm.eta (τ : ℂ) / ModularForm.eta (mulThree τ : ℂ)) ^ 12

lemma discriminant_eq_eta_pow_24 (τ : UpperHalfPlane) :
    ModularForm.discriminant τ = ModularForm.eta (τ : ℂ) ^ 24 := by
  rw [ModularForm.discriminant_eq_q_prod, ModularForm.eta, mul_pow]
  have hq24 : Function.Periodic.qParam 24 (τ : ℂ) ^ 24 = Function.Periodic.qParam 1 (τ : ℂ) := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hq24]
  congr 1
  have hqnorm : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ))‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * ↑Real.pi * Complex.I * (τ : ℂ)).re = -2 * Real.pi * τ.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos, τ.im_pos]
  have hmult : Multipliable (fun n : ℕ => 1 - ModularForm.eta_q n (τ : ℂ)) := by
    simpa [ModularForm.eta_q_eq_pow] using ModularForm.multipliable_one_sub_pow hqnorm
  exact hmult.tprod_pow 24

lemma tFn_ne_zero (τ : UpperHalfPlane) : tFn τ ≠ 0 := by
  unfold tFn
  have h1 : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have h3 : ModularForm.eta (mulThree τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero (mulThree τ).im_pos
  exact pow_ne_zero 12 (div_ne_zero h1 h3)

lemma tFn_sq_mul_discriminant_scale3 (τ : UpperHalfPlane) :
    tFn τ ^ 2 * ModularForm.discriminant (mulThree τ) = ModularForm.discriminant τ := by
  rw [discriminant_eq_eta_pow_24 τ, discriminant_eq_eta_pow_24 (mulThree τ), tFn]
  have h3 : ModularForm.eta (mulThree τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero (mulThree τ).im_pos
  field_simp [h3]

lemma mdifferentiable_tFn : MDiff tFn := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h1 : DifferentiableOn ℂ ModularForm.eta {z | 0 < z.im} := fun z hz =>
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).differentiableWithinAt
  have h3 : DifferentiableOn ℂ (fun z : ℂ => ModularForm.eta (3 * z)) {z | 0 < z.im} := by
    refine h1.comp ((differentiableOn_const 3).mul differentiableOn_id) fun z hz => ?_
    simp only [Set.mem_ofPred_eq] at hz ⊢
    simp; linarith
  have hquot : DifferentiableOn ℂ (fun z : ℂ => (ModularForm.eta z / ModularForm.eta (3 * z)) ^ 12)
      {z | 0 < z.im} := by
    refine (h1.div h3 fun z hz => ?_).pow 12
    have h3z : (3 * z) ∈ UpperHalfPlane.upperHalfPlaneSet := by
      simp only [UpperHalfPlane.upperHalfPlaneSet, Set.mem_ofPred_eq] at hz ⊢
      simp; linarith
    exact ModularForm.eta_ne_zero h3z
  refine hquot.congr fun z hz => ?_
  simp only [Set.mem_ofPred_eq] at hz
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz, tFn, coe_mulThree]

/-- Identity theorem helper on `ℍ`: if `MDiff F`, `MDiff G`, `∀ τ, F τ * G τ = 0`, and
`G` is eventually nonzero at `atImInfty`, then `F = 0` everywhere on `ℍ`. -/
private lemma eq_zero_of_mul_eq_zero_of_eventually_ne_zero {F G : UpperHalfPlane → ℂ}
    (hF : MDiff F) (hFG : ∀ τ, F τ * G τ = 0)
    (hG : ∀ᶠ τ : UpperHalfPlane in UpperHalfPlane.atImInfty, G τ ≠ 0) :
    ∀ τ : UpperHalfPlane, F τ = 0 := by
  have hF_diff : DifferentiableOn ℂ (F ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp hF
  have hF_an : AnalyticOnNhd ℂ (F ∘ UpperHalfPlane.ofComplex) UpperHalfPlane.upperHalfPlaneSet :=
    hF_diff.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hconv : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := by
    intro x hx y hy a b ha hb hab
    simp only [UpperHalfPlane.upperHalfPlaneSet, Set.mem_ofPred_eq] at hx hy ⊢
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; nlinarith
    · nlinarith
  have hprec : IsPreconnected UpperHalfPlane.upperHalfPlaneSet := hconv.isPreconnected
  have ⟨M, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ τ : UpperHalfPlane, M ≤ τ.im → G τ ≠ 0 := by
    rw [UpperHalfPlane.atImInfty, Filter.eventually_comap] at hG
    rw [Filter.eventually_atTop] at hG
    rcases hG with ⟨A, hA⟩
    refine ⟨max 1 A, by positivity, fun τ hτ => hA τ.im (le_trans (le_max_right _ _) hτ) τ rfl⟩
  let z0 : ℂ := ((M + 1 : ℝ) : ℂ) * Complex.I
  have hz0_mem : z0 ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simp [UpperHalfPlane.upperHalfPlaneSet, z0]; linarith [hM.1]
  have hopen_gt : IsOpen {z : ℂ | M < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz0_gt : z0 ∈ {z : ℂ | M < z.im} := by simp [z0]
  have hev0 : (F ∘ UpperHalfPlane.ofComplex) =ᶠ[nhds z0] 0 := by
    filter_upwards [hopen_gt.mem_nhds hz0_gt] with z hz
    have hz_pos : 0 < z.im := lt_trans hM.1 hz
    simp only [Function.comp_apply, Pi.zero_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz_pos]
    have hGz : G ⟨z, hz_pos⟩ ≠ 0 := hM.2 ⟨z, hz_pos⟩ hz.le
    exact (mul_eq_zero.mp (hFG ⟨z, hz_pos⟩)).resolve_right hGz
  have heq := hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hprec hz0_mem hev0
  intro τ
  have h := heq τ.im_pos
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos τ.im_pos, Pi.zero_apply] at h
  exact h

lemma q_mul_tFn_tendsto_one :
    Filter.Tendsto (fun τ : UpperHalfPlane => Function.Periodic.qParam 1 (τ : ℂ) * tFn τ)
      UpperHalfPlane.atImInfty (nhds 1) := by
  let P : ℂ → ℂ := fun q => ∏' n : ℕ, (1 - q ^ (n + 1))
  have hP_cont : ContinuousAt P 0 :=
    (ModularForm.differentiableOn_tprod_one_sub_pow 0 (by simp)).continuousWithinAt.continuousAt
      (Metric.isOpen_ball.mem_nhds (by simp))
  have hP0 : P 0 = 1 := by simp [P]
  have hqt : Filter.Tendsto (fun τ : UpperHalfPlane => Function.Periodic.qParam 1 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 0) :=
    UpperHalfPlane.qParam_tendsto_atImInfty (h := 1) (by norm_num)
  have hq3t : Filter.Tendsto (fun τ : UpperHalfPlane => Function.Periodic.qParam 1 (mulThree τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 0) := by
    have hmul : Filter.Tendsto (fun τ : UpperHalfPlane => Function.Periodic.qParam 1 (τ : ℂ) ^ 3)
        UpperHalfPlane.atImInfty (nhds (0 ^ 3)) := hqt.pow 3
    rw [zero_pow (by norm_num)] at hmul
    exact hmul.congr fun τ => by
      simp only [Function.Periodic.qParam, coe_mulThree, Complex.ofReal_one, div_one]
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : Filter.Tendsto (fun τ : UpperHalfPlane => P (Function.Periodic.qParam 1 (τ : ℂ)))
      UpperHalfPlane.atImInfty (nhds 1) := by
    rw [← hP0]; exact hP_cont.tendsto.comp hqt
  have h3 : Filter.Tendsto (fun τ : UpperHalfPlane => P (Function.Periodic.qParam 1 (mulThree τ : ℂ)))
      UpperHalfPlane.atImInfty (nhds 1) := by
    rw [← hP0]; exact hP_cont.tendsto.comp hq3t
  have hratio : Filter.Tendsto (fun τ : UpperHalfPlane =>
      (P (Function.Periodic.qParam 1 (τ : ℂ)) / P (Function.Periodic.qParam 1 (mulThree τ : ℂ))) ^ 12)
      UpperHalfPlane.atImInfty (nhds ((1 / 1 : ℂ) ^ 12)) :=
    (h1.div h3 (by norm_num)).pow 12
  simp only [div_one, one_pow] at hratio
  refine hratio.congr fun τ => ?_
  have hfactor : Function.Periodic.qParam 1 (τ : ℂ) *
      (Function.Periodic.qParam 24 (τ : ℂ) / Function.Periodic.qParam 24 (mulThree τ : ℂ)) ^ 12 = 1 := by
    simp only [Function.Periodic.qParam, coe_mulThree, Complex.ofReal_one, div_one]
    rw [← Complex.exp_sub, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have harg : 2 * ↑Real.pi * Complex.I * (τ : ℂ) +
        (12 : ℕ) * (2 * ↑Real.pi * Complex.I * (τ : ℂ) / ((24 : ℝ) : ℂ) -
          2 * ↑Real.pi * Complex.I * (3 * (τ : ℂ)) / ((24 : ℝ) : ℂ)) = 0 := by
      push_cast; ring
    rw [harg, Complex.exp_zero]
  have heta1 : ModularForm.eta (τ : ℂ) =
      Function.Periodic.qParam 24 (τ : ℂ) * P (Function.Periodic.qParam 1 (τ : ℂ)) := by
    simp only [ModularForm.eta, P, Function.Periodic.qParam, Complex.ofReal_one, div_one,
      ModularForm.eta_q_eq_pow]
  have heta3 : ModularForm.eta (mulThree τ : ℂ) =
      Function.Periodic.qParam 24 (mulThree τ : ℂ) * P (Function.Periodic.qParam 1 (mulThree τ : ℂ)) := by
    simp only [ModularForm.eta, P, Function.Periodic.qParam, Complex.ofReal_one, div_one,
      ModularForm.eta_q_eq_pow]
  rw [tFn, heta1, heta3, mul_div_mul_comm, mul_pow, ← mul_assoc, hfactor, one_mul]

lemma E4_sub_a2_sq_div_q_tendsto :
    Filter.Tendsto (fun τ : UpperHalfPlane =>
        (ModularForm.E₄ τ - a2Fun τ ^ 2) / Function.Periodic.qParam 1 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 216) := by
  let a2_sq : ModularForm Gamma0_3 4 :=
    ModularForm.mcast (by norm_num : (2 : ℤ) + 2 = 4) (a2MF.mul a2MF)
  let H : ModularForm Gamma0_3 4 := restrictGamma0_3 ModularForm.E₄ - a2_sq
  have hqH : UpperHalfPlane.qExpansion 1 (⇑H) =
      UpperHalfPlane.qExpansion 1 (⇑ModularForm.E₄) -
        UpperHalfPlane.qExpansion 1 (⇑a2MF) * UpperHalfPlane.qExpansion 1 (⇑a2MF) := by
    have h1 := ModularForm.qExpansion_sub (by norm_num) one_mem_strictPeriods_Gamma0_3
      (restrictGamma0_3 ModularForm.E₄) a2_sq
    have h2 : UpperHalfPlane.qExpansion 1 (⇑a2_sq) =
        UpperHalfPlane.qExpansion 1 (⇑a2MF) * UpperHalfPlane.qExpansion 1 (⇑a2MF) :=
      ModularForm.qExpansion_mul (by norm_num) one_mem_strictPeriods_Gamma0_3 a2MF a2MF
    change UpperHalfPlane.qExpansion 1 (⇑(restrictGamma0_3 ModularForm.E₄) - ⇑a2_sq) = _
    rw [h1, h2]; rfl
  have hc0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 (⇑H)) = 0 := by
    rw [hqH]; simp only [map_sub, qCoeff_mul_0, E4_qCoeff_0, a2_qCoeff_0]; norm_num
  have hc1 : PowerSeries.coeff 1 (UpperHalfPlane.qExpansion 1 (⇑H)) = 216 := by
    rw [hqH]; simp only [map_sub, qCoeff_mul_1, E4_qCoeff_1, a2_qCoeff_0, a2_qCoeff_1]; norm_num
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex H one_mem_strictPeriods_Gamma0_3
  have han := ModularFormClass.analyticAt_cuspFunction_zero H (by norm_num) one_mem_strictPeriods_Gamma0_3
  have hg0 : UpperHalfPlane.cuspFunction 1 (⇑H) 0 = 0 := by
    rw [UpperHalfPlane.cuspFunction_apply_zero (by norm_num) han hper,
      ← UpperHalfPlane.qExpansion_coeff_zero (by norm_num) han hper, hc0]
  have hdg0 : deriv (UpperHalfPlane.cuspFunction 1 (⇑H)) 0 = 216 := by
    have hq1 := UpperHalfPlane.qExpansion_coeff (h := 1) (⇑H) 1
    rw [hc1, iteratedDeriv_one] at hq1
    simpa using hq1.symm
  have hslope : Filter.Tendsto (fun q : ℂ => UpperHalfPlane.cuspFunction 1 (⇑H) q / q)
      (nhdsWithin 0 {(0 : ℂ)}ᶜ) (nhds 216) := by
    have hd := han.differentiableAt.hasDerivAt
    rw [hdg0] at hd
    have hs := hd.tendsto_slope_zero
    refine hs.congr' (Filter.Eventually.of_forall fun q => ?_)
    simp [smul_eq_mul, hg0, div_eq_inv_mul]
  have hqt : Filter.Tendsto (fun τ : UpperHalfPlane => Function.Periodic.qParam 1 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhdsWithin 0 {(0 : ℂ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨UpperHalfPlane.qParam_tendsto_atImInfty (h := 1) (by norm_num),
      Filter.Eventually.of_forall fun τ => ?_⟩
    simp [Function.Periodic.qParam, Complex.exp_ne_zero]
  refine (hslope.comp hqt).congr fun τ => ?_
  simp only [Function.comp_apply, UpperHalfPlane.eq_cuspFunction τ (by norm_num) hper]
  congr 1
  change ModularForm.E₄ τ - a2_sq τ = ModularForm.E₄ τ - a2Fun τ ^ 2
  have ha2 : a2_sq τ = a2Fun τ * a2Fun τ := by dsimp [a2_sq]; rw [ModularForm.coe_mcast]; rfl
  rw [ha2, sq]

lemma a2Fun_tendsto_one :
    Filter.Tendsto a2Fun UpperHalfPlane.atImInfty (nhds 1) := by
  have hE2 := E2_tendsto_atImInfty
  have hE2_3 : Filter.Tendsto (fun τ : UpperHalfPlane => EisensteinSeries.E2 (mulThree τ))
      UpperHalfPlane.atImInfty (nhds 1) := by
    refine hE2.comp ?_
    rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
    change Filter.Tendsto (fun τ : UpperHalfPlane => (mulThree τ).im) _ _
    have : (fun τ : UpperHalfPlane => (mulThree τ).im) = fun τ => 3 * τ.im := funext im_mulThree
    rw [this]
    exact Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_comap
  have h := ((hE2_3.const_mul 3).sub hE2).div_const 2
  norm_num at h
  exact h

/-- **Master `t`–`E₄` relation:** `(t(τ) + 27) E₄(τ) = (t(τ) + 243) a₂(τ)²`. -/
theorem tFn_E4_eq (τ : UpperHalfPlane) :
    (tFn τ + 27) * ModularForm.E₄ τ = (tFn τ + 243) * a2Fun τ ^ 2 := by
  let F1 : UpperHalfPlane → ℂ := fun z =>
    tFn z * (ModularForm.E₄ z - a2Fun z ^ 2) - (243 * a2Fun z ^ 2 - 27 * ModularForm.E₄ z)
  let F2 : UpperHalfPlane → ℂ := fun z =>
    tFn z * (ModularForm.E₄ z - a2Fun z ^ 2) + (243 * a2Fun z ^ 2 - 27 * ModularForm.E₄ z)
  have hprod : ∀ z : UpperHalfPlane, F1 z * F2 z = 0 := by
    intro z
    have hrat := discriminant_ratio_poly_eq z
    have ht2 := tFn_sq_mul_discriminant_scale3 z
    have hD3 : ModularForm.discriminant (mulThree z) ≠ 0 :=
      ModularForm.discriminant_ne_zero (mulThree z)
    rw [← ht2] at hrat
    have hsq : ModularForm.discriminant (mulThree z) *
        (tFn z ^ 2 * (ModularForm.E₄ z - a2Fun z ^ 2) ^ 2 -
          (243 * a2Fun z ^ 2 - 27 * ModularForm.E₄ z) ^ 2) = 0 := by
      linear_combination hrat
    have h0 := (mul_eq_zero.mp hsq).resolve_left hD3
    dsimp only [F1, F2]
    linear_combination h0
  have hF1_md : MDiff F1 := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have ht := UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_tFn
    have hE4 := UpperHalfPlane.mdifferentiable_iff.mp ModularForm.E₄.holo'
    have ha2 := UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_a2Fun
    exact (ht.mul (hE4.sub (ha2.pow 2))).sub
      (((differentiableOn_const 243).mul (ha2.pow 2)).sub ((differentiableOn_const 27).mul hE4))
  have hF2_tend : Filter.Tendsto F2 UpperHalfPlane.atImInfty (nhds 432) := by
    have hterm1 : Filter.Tendsto (fun z : UpperHalfPlane => tFn z * (ModularForm.E₄ z - a2Fun z ^ 2))
        UpperHalfPlane.atImInfty (nhds 216) := by
      have hm := q_mul_tFn_tendsto_one.mul E4_sub_a2_sq_div_q_tendsto
      norm_num at hm
      refine hm.congr fun z => ?_
      have hqne : Function.Periodic.qParam 1 (z : ℂ) ≠ 0 := by
        simp [Function.Periodic.qParam, Complex.exp_ne_zero]
      field_simp [hqne]
    have hE4_tend : Filter.Tendsto (⇑ModularForm.E₄) UpperHalfPlane.atImInfty (nhds 1) := by
      have hper := SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄ one_mem_strictPeriods_SL
      have han := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ (by norm_num) one_mem_strictPeriods_SL
      have h0 : UpperHalfPlane.cuspFunction 1 (⇑ModularForm.E₄) 0 = 1 := by
        rw [UpperHalfPlane.cuspFunction_apply_zero (by norm_num) han hper,
          ← UpperHalfPlane.qExpansion_coeff_zero (by norm_num) han hper, E4_qCoeff_0]
      have ht := han.continuousAt.tendsto.comp
        (UpperHalfPlane.qParam_tendsto_atImInfty (h := 1) (by norm_num))
      rw [h0] at ht
      exact ht.congr fun z => UpperHalfPlane.eq_cuspFunction z (by norm_num) hper
    have hterm2 : Filter.Tendsto (fun z : UpperHalfPlane => 243 * a2Fun z ^ 2 - 27 * ModularForm.E₄ z)
        UpperHalfPlane.atImInfty (nhds 216) := by
      have h := ((a2Fun_tendsto_one.pow 2).const_mul 243).sub (hE4_tend.const_mul 27)
      norm_num at h; exact h
    have hsum := hterm1.add hterm2
    norm_num at hsum; exact hsum
  have hF2_ne : ∀ᶠ z in UpperHalfPlane.atImInfty, F2 z ≠ 0 :=
    hF2_tend.eventually_ne (by norm_num)
  have hF1_zero := eq_zero_of_mul_eq_zero_of_eventually_ne_zero hF1_md hprod hF2_ne τ
  dsimp only [F1] at hF1_zero
  linear_combination hF1_zero

/-- `(t(τ) + 27) E₄(3τ) = (t(τ) + 3) a₂(τ)²`. -/
theorem tFn_E4_scale3_eq (τ : UpperHalfPlane) :
    (tFn τ + 27) * ModularForm.E₄ (mulThree τ) = (tFn τ + 3) * a2Fun τ ^ 2 := by
  have h4 := weight4_identity τ
  have ht := tFn_E4_eq τ
  linear_combination (-(tFn τ + 27) * h4 - ht) / 9

/-- `9 E₄(3τ) - E₄(τ)` times `(t + 27)` equals `8 a₂² (t - 27)`. -/
theorem tFn_nine_E4_scale3_sub_E4 (τ : UpperHalfPlane) :
    (tFn τ + 27) * (9 * ModularForm.E₄ (mulThree τ) - ModularForm.E₄ τ) =
      8 * a2Fun τ ^ 2 * (tFn τ - 27) := by
  have h1 := tFn_E4_eq τ
  have h3 := tFn_E4_scale3_eq τ
  linear_combination 9 * h3 - h1

/-- `(t(τ) + 27)² E₆(τ) = (t(τ)² - 486 t(τ) - 19683) a₂(τ)³`. -/
theorem tFn_E6_eq (τ : UpperHalfPlane) :
    (tFn τ + 27) ^ 2 * ModularForm.E₆ τ =
      (tFn τ ^ 2 - 486 * tFn τ - 19683) * a2Fun τ ^ 3 := by
  let F : UpperHalfPlane → ℂ := fun z =>
    (tFn z + 27) ^ 2 * ModularForm.E₆ z -
      (tFn z ^ 2 - 486 * tFn z - 19683) * a2Fun z ^ 3
  have hmul : ∀ z, F z * a2Fun z = 0 := by
    intro z
    have h8 := weight8_identity z
    have ht := tFn_E4_eq z
    dsimp only [F]
    linear_combination (tFn z + 27) ^ 2 / 8 * h8 -
      ((tFn z + 27) * ModularForm.E₄ z + (tFn z + 243) * a2Fun z ^ 2 +
        18 * a2Fun z ^ 2 * (tFn z + 27)) / 8 * ht
  have hF_md : MDiff F := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have ht := UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_tFn
    have hE6 := UpperHalfPlane.mdifferentiable_iff.mp ModularForm.E₆.holo'
    have ha2 := UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_a2Fun
    exact ((ht.add (differentiableOn_const 27)).pow 2 |>.mul hE6).sub
      ((((ht.pow 2).sub ((differentiableOn_const 486).mul ht)).sub (differentiableOn_const 19683)).mul (ha2.pow 3))
  have ha2_ne : ∀ᶠ z in UpperHalfPlane.atImInfty, a2Fun z ≠ 0 :=
    a2Fun_tendsto_one.eventually_ne (by norm_num)
  have h0 := eq_zero_of_mul_eq_zero_of_eventually_ne_zero hF_md hmul ha2_ne τ
  dsimp only [F] at h0
  linear_combination h0

/-- `(t(τ) + 27)² E₆(3τ) = (t(τ)² + 18 t(τ) - 27) a₂(τ)³`. -/
theorem tFn_E6_scale3_eq (τ : UpperHalfPlane) :
    (tFn τ + 27) ^ 2 * ModularForm.E₆ (mulThree τ) =
      (tFn τ ^ 2 + 18 * tFn τ - 27) * a2Fun τ ^ 3 := by
  have h6 := weight6_identity τ
  have htE4 := tFn_E4_eq τ
  have htE6 := tFn_E6_eq τ
  linear_combination ((tFn τ + 27) ^ 2 * h6 - htE6 - 7 * a2Fun τ * (tFn τ + 27) * htE4) / 27

/-- `(t(τ) + 27)⁴ Δ(τ) = a₂(τ)⁶ t(τ)³`. -/
theorem tFn_discriminant_eq (τ : UpperHalfPlane) :
    (tFn τ + 27) ^ 4 * ModularForm.discriminant τ = a2Fun τ ^ 6 * tFn τ ^ 3 := by
  have hd := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
  have ht4 := tFn_E4_eq τ
  have ht6 := tFn_E6_eq τ
  have h1 : (tFn τ + 27) ^ 3 * ModularForm.E₄ τ ^ 3 = (tFn τ + 243) ^ 3 * a2Fun τ ^ 6 := by
    calc (tFn τ + 27) ^ 3 * ModularForm.E₄ τ ^ 3
        = ((tFn τ + 27) * ModularForm.E₄ τ) ^ 3 := by ring
      _ = ((tFn τ + 243) * a2Fun τ ^ 2) ^ 3 := by rw [ht4]
      _ = (tFn τ + 243) ^ 3 * a2Fun τ ^ 6 := by ring
  have h2 : (tFn τ + 27) ^ 4 * ModularForm.E₆ τ ^ 2 =
      (tFn τ ^ 2 - 486 * tFn τ - 19683) ^ 2 * a2Fun τ ^ 6 := by
    calc (tFn τ + 27) ^ 4 * ModularForm.E₆ τ ^ 2
        = ((tFn τ + 27) ^ 2 * ModularForm.E₆ τ) ^ 2 := by ring
      _ = ((tFn τ ^ 2 - 486 * tFn τ - 19683) * a2Fun τ ^ 3) ^ 2 := by rw [ht6]
      _ = (tFn τ ^ 2 - 486 * tFn τ - 19683) ^ 2 * a2Fun τ ^ 6 := by ring
  linear_combination (tFn τ + 27) ^ 4 * hd + ((tFn τ + 27) * h1 - h2) / 1728

/-- `(t(τ) + 27)⁴ Δ(3τ) = a₂(τ)⁶ t(τ)`. -/
theorem tFn_discriminant_scale3_eq (τ : UpperHalfPlane) :
    (tFn τ + 27) ^ 4 * ModularForm.discriminant (mulThree τ) = a2Fun τ ^ 6 * tFn τ := by
  have hd := tFn_discriminant_eq τ
  have ht2 := tFn_sq_mul_discriminant_scale3 τ
  have hne : tFn τ ^ 2 ≠ 0 := pow_ne_zero 2 (tFn_ne_zero τ)
  have hmul : tFn τ ^ 2 * ((tFn τ + 27) ^ 4 * ModularForm.discriminant (mulThree τ) -
      a2Fun τ ^ 6 * tFn τ) = 0 := by
    linear_combination (tFn τ + 27) ^ 4 * ht2 + hd
  have h0 := (mul_eq_zero.mp hmul).resolve_left hne
  linear_combination h0

lemma tFn_add_27_eventually_ne_zero :
    ∀ᶠ z : UpperHalfPlane in UpperHalfPlane.atImInfty, tFn z + 27 ≠ 0 := by
  have hprod : Filter.Tendsto (fun z : UpperHalfPlane =>
      Function.Periodic.qParam 1 (z : ℂ) * (tFn z + 27))
      UpperHalfPlane.atImInfty (nhds 1) := by
    have h1 := q_mul_tFn_tendsto_one
    have h2 := (UpperHalfPlane.qParam_tendsto_atImInfty (h := 1) (by norm_num)).mul_const (27 : ℂ)
    have hsum := h1.add h2
    simp only [zero_mul, add_zero] at hsum
    exact hsum.congr fun z => by ring
  filter_upwards [hprod.eventually_ne one_ne_zero] with z hz
  intro h0
  rw [h0, mul_zero] at hz
  exact hz rfl

/-- `j(τ)` polynomial relation: `t(τ)³ E₄(τ)³ = (t(τ) + 27)(t(τ) + 243)³ Δ(τ)`. -/
theorem tFn_j_eq (τ : UpperHalfPlane) :
    tFn τ ^ 3 * ModularForm.E₄ τ ^ 3 =
      (tFn τ + 27) * (tFn τ + 243) ^ 3 * ModularForm.discriminant τ := by
  let F : UpperHalfPlane → ℂ := fun z =>
    tFn z ^ 3 * ModularForm.E₄ z ^ 3 -
      (tFn z + 27) * (tFn z + 243) ^ 3 * ModularForm.discriminant z
  have hmul : ∀ z, F z * (tFn z + 27) ^ 4 = 0 := by
    intro z
    have ht4 := tFn_E4_eq z
    have hd := tFn_discriminant_eq z
    have h1 : (tFn z + 27) ^ 3 * ModularForm.E₄ z ^ 3 = (tFn z + 243) ^ 3 * a2Fun z ^ 6 := by
      calc (tFn z + 27) ^ 3 * ModularForm.E₄ z ^ 3
          = ((tFn z + 27) * ModularForm.E₄ z) ^ 3 := by ring
        _ = ((tFn z + 243) * a2Fun z ^ 2) ^ 3 := by rw [ht4]
        _ = (tFn z + 243) ^ 3 * a2Fun z ^ 6 := by ring
    dsimp only [F]
    linear_combination tFn z ^ 3 * (tFn z + 27) * h1 - (tFn z + 27) * (tFn z + 243) ^ 3 * hd
  have hF_md : MDiff F := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have ht := UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_tFn
    have hE4 := UpperHalfPlane.mdifferentiable_iff.mp ModularForm.E₄.holo'
    have hD := UpperHalfPlane.mdifferentiable_iff.mp CuspForm.discriminant.holo'
    exact ((ht.pow 3).mul (hE4.pow 3)).sub
      (((ht.add (differentiableOn_const 27)).mul ((ht.add (differentiableOn_const 243)).pow 3)).mul hD)
  have hev : ∀ᶠ z in UpperHalfPlane.atImInfty, (tFn z + 27) ^ 4 ≠ 0 := by
    filter_upwards [tFn_add_27_eventually_ne_zero] with z hz
    exact pow_ne_zero 4 hz
  have h0 := eq_zero_of_mul_eq_zero_of_eventually_ne_zero hF_md hmul hev τ
  dsimp only [F] at h0
  linear_combination h0

/-- `j(3τ)` polynomial relation: `t(τ) E₄(3τ)³ = (t(τ) + 27)(t(τ) + 3)³ Δ(3τ)`. -/
theorem tFn_j_scale3_eq (τ : UpperHalfPlane) :
    tFn τ * ModularForm.E₄ (mulThree τ) ^ 3 =
      (tFn τ + 27) * (tFn τ + 3) ^ 3 * ModularForm.discriminant (mulThree τ) := by
  let F : UpperHalfPlane → ℂ := fun z =>
    tFn z * ModularForm.E₄ (mulThree z) ^ 3 -
      (tFn z + 27) * (tFn z + 3) ^ 3 * ModularForm.discriminant (mulThree z)
  have hmul : ∀ z, F z * (tFn z + 27) ^ 4 = 0 := by
    intro z
    have ht4 := tFn_E4_scale3_eq z
    have hd := tFn_discriminant_scale3_eq z
    have h1 : (tFn z + 27) ^ 3 * ModularForm.E₄ (mulThree z) ^ 3 = (tFn z + 3) ^ 3 * a2Fun z ^ 6 := by
      calc (tFn z + 27) ^ 3 * ModularForm.E₄ (mulThree z) ^ 3
          = ((tFn z + 27) * ModularForm.E₄ (mulThree z)) ^ 3 := by ring
        _ = ((tFn z + 3) * a2Fun z ^ 2) ^ 3 := by rw [ht4]
        _ = (tFn z + 3) ^ 3 * a2Fun z ^ 6 := by ring
    dsimp only [F]
    linear_combination tFn z * (tFn z + 27) * h1 - (tFn z + 27) * (tFn z + 3) ^ 3 * hd
  have hF_md : MDiff F := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have ht := UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_tFn
    have hE4_3 := UpperHalfPlane.mdifferentiable_iff.mp (scale3 ModularForm.E₄).holo'
    have hD_3 := UpperHalfPlane.mdifferentiable_iff.mp
      (scale3 (ModularFormClass.modularForm CuspForm.discriminant)).holo'
    have hE4_eq : Set.EqOn ((fun z => ModularForm.E₄ (mulThree z)) ∘ UpperHalfPlane.ofComplex)
        ((⇑(scale3 ModularForm.E₄)) ∘ UpperHalfPlane.ofComplex) {z | 0 < z.im} := by
      intro z hz; simp only [Function.comp_apply, scale3_apply]
    have hD_eq : Set.EqOn ((fun z => ModularForm.discriminant (mulThree z)) ∘ UpperHalfPlane.ofComplex)
        ((⇑(scale3 (ModularFormClass.modularForm CuspForm.discriminant))) ∘ UpperHalfPlane.ofComplex)
        {z | 0 < z.im} := by
      intro z hz; simp only [Function.comp_apply, scale3_apply]; rfl
    exact (ht.mul ((hE4_3.congr hE4_eq).pow 3)).sub
      (((ht.add (differentiableOn_const 27)).mul ((ht.add (differentiableOn_const 3)).pow 3)).mul
        (hD_3.congr hD_eq))
  have hev : ∀ᶠ z in UpperHalfPlane.atImInfty, (tFn z + 27) ^ 4 ≠ 0 := by
    filter_upwards [tFn_add_27_eventually_ne_zero] with z hz
    exact pow_ne_zero 4 hz
  have h0 := eq_zero_of_mul_eq_zero_of_eventually_ne_zero hF_md hmul hev τ
  dsimp only [F] at h0
  linear_combination h0

/-! ### Part 3: Derivatives of `t`, `a₂`, `E₂(3τ)` and the Picard–Fuchs ODE -/

lemma normalizedDeriv_comp_mulThree {f : UpperHalfPlane → ℂ} (hf : MDiff f) (τ : UpperHalfPlane) :
    Derivative.normalizedDerivOfComplex (fun z => f (mulThree z)) τ =
      3 * Derivative.normalizedDerivOfComplex f (mulThree τ) := by
  have hf_diff : DifferentiableAt ℂ (f ∘ UpperHalfPlane.ofComplex) (3 * (τ : ℂ)) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (mulThree τ).im_pos)
  have h3 : HasDerivAt (fun z : ℂ => 3 * z) 3 (τ : ℂ) := by
    simpa using (hasDerivAt_id (τ : ℂ)).const_mul (3 : ℂ)
  have hcomp := hf_diff.hasDerivAt.comp (τ : ℂ) h3
  have hEq : ((fun z => f (mulThree z)) ∘ UpperHalfPlane.ofComplex) =ᶠ[nhds (τ : ℂ)]
      ((f ∘ UpperHalfPlane.ofComplex) ∘ fun z : ℂ => 3 * z) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have h3z : 0 < (3 * z).im := by simp; linarith
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
      UpperHalfPlane.ofComplex_apply_of_im_pos h3z]
    rfl
  rw [Derivative.normalizedDerivOfComplex, Derivative.normalizedDerivOfComplex,
    (hcomp.congr_of_eventuallyEq hEq).deriv, coe_mulThree]
  ring

/-- `D t(τ) = -a₂(τ) * t(τ)` from `ModularForm.logDeriv_eta_eq_E2`. -/
theorem D_tFn (τ : UpperHalfPlane) :
    Derivative.normalizedDerivOfComplex tFn τ = -a2Fun τ * tFn τ := by
  have h1_diff : DifferentiableAt ℂ ModularForm.eta (τ : ℂ) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet τ.im_pos
  have h3_diff : DifferentiableAt ℂ ModularForm.eta (3 * (τ : ℂ)) :=
    ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (mulThree τ).im_pos
  have h1_ne : ModularForm.eta (τ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have h3_ne : ModularForm.eta (3 * (τ : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (mulThree τ).im_pos
  have hlog1 := ModularForm.logDeriv_eta_eq_E2 τ
  have hlog3 := ModularForm.logDeriv_eta_eq_E2 (mulThree τ)
  rw [logDeriv_apply] at hlog1 hlog3
  have hd1 : deriv ModularForm.eta (τ : ℂ) =
      ↑Real.pi * Complex.I / 12 * EisensteinSeries.E2 τ * ModularForm.eta (τ : ℂ) :=
    (div_eq_iff h1_ne).mp hlog1
  have hd3 : deriv ModularForm.eta (3 * (τ : ℂ)) =
      ↑Real.pi * Complex.I / 12 * EisensteinSeries.E2 (mulThree τ) * ModularForm.eta (3 * (τ : ℂ)) :=
    (div_eq_iff h3_ne).mp hlog3
  have h3_comp : HasDerivAt (fun z : ℂ => ModularForm.eta (3 * z))
      (deriv ModularForm.eta (3 * (τ : ℂ)) * 3) (τ : ℂ) := by
    have hmul : HasDerivAt (fun z : ℂ => 3 * z) 3 (τ : ℂ) := by
      simpa using (hasDerivAt_id (τ : ℂ)).const_mul (3 : ℂ)
    exact h3_diff.hasDerivAt.comp (τ : ℂ) hmul
  have hquot := (h1_diff.hasDerivAt.div h3_comp h3_ne).pow 12
  have hEq : (tFn ∘ UpperHalfPlane.ofComplex) =ᶠ[nhds (τ : ℂ)]
      ((ModularForm.eta / fun z : ℂ => ModularForm.eta (3 * z)) ^ 12) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp only [Function.comp_apply, Pi.pow_apply, Pi.div_apply,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz, tFn, coe_mulThree]
  rw [Derivative.normalizedDerivOfComplex, (hquot.congr_of_eventuallyEq hEq).deriv, hd1, hd3,
    tFn, coe_mulThree, a2Fun]
  simp only [Pi.div_apply, div_pow]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero, h3_ne]
  ring

/-- `D (E₂ ∘ mulThree) τ = (E₂(3τ)² - E₄(3τ)) / 4`. -/
theorem D_E2_scale3 (τ : UpperHalfPlane) :
    Derivative.normalizedDerivOfComplex (fun z => EisensteinSeries.E2 (mulThree z)) τ =
      (EisensteinSeries.E2 (mulThree τ) ^ 2 - ModularForm.E₄ (mulThree τ)) / 4 := by
  rw [normalizedDeriv_comp_mulThree E2_mdifferentiable τ]
  have h := ramanujan_D_E2 (mulThree τ)
  linear_combination h / 4

/-- `24 * D a₂(τ) = 12 a₂(τ) E₂(3τ) - 4 a₂(τ)² + E₄(τ) - 9 E₄(3τ)`. -/
theorem D_a2Fun (τ : UpperHalfPlane) :
    24 * Derivative.normalizedDerivOfComplex a2Fun τ =
      12 * a2Fun τ * EisensteinSeries.E2 (mulThree τ) - 4 * a2Fun τ ^ 2 +
        ModularForm.E₄ τ - 9 * ModularForm.E₄ (mulThree τ) := by
  have hmd3 : MDiff (fun z => EisensteinSeries.E2 (mulThree z)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hE2 := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
    refine (hE2.comp ((differentiableOn_const 3).mul differentiableOn_id) fun z hz => ?_).congr
      fun z hz => ?_
    · simp only [Set.mem_ofPred_eq] at hz ⊢; simp; linarith
    · simp only [Set.mem_ofPred_eq] at hz
      have h3z : 0 < (3 * z).im := by simp; linarith
      change EisensteinSeries.E2 (mulThree (UpperHalfPlane.ofComplex z)) =
        EisensteinSeries.E2 (UpperHalfPlane.ofComplex (3 * z))
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos h3z]
      rfl
  have hmd3_3 : MDiff ((3 : ℂ) • fun z => EisensteinSeries.E2 (mulThree z)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (differentiableOn_const 3).mul (UpperHalfPlane.mdifferentiable_iff.mp hmd3)
  have hmd_sub : MDiff (((3 : ℂ) • fun z => EisensteinSeries.E2 (mulThree z)) - EisensteinSeries.E2) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (UpperHalfPlane.mdifferentiable_iff.mp hmd3_3).sub
      (UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable)
  have ha2_eq : a2Fun = (1 / 2 : ℂ) • (((3 : ℂ) • fun z => EisensteinSeries.E2 (mulThree z)) -
      EisensteinSeries.E2) := by
    funext z; simp [a2Fun, div_eq_inv_mul]
  have hDa2 : Derivative.normalizedDerivOfComplex a2Fun τ =
      (1 / 2 : ℂ) * (3 * Derivative.normalizedDerivOfComplex (fun z => EisensteinSeries.E2 (mulThree z)) τ -
        Derivative.normalizedDerivOfComplex EisensteinSeries.E2 τ) := by
    rw [ha2_eq,
      Derivative.normalizedDerivOfComplex_smul (1 / 2 : ℂ) _ hmd_sub,
      Derivative.normalizedDerivOfComplex_sub _ _ hmd3_3 E2_mdifferentiable,
      Derivative.normalizedDerivOfComplex_smul (3 : ℂ) _ hmd3]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [hDa2, D_E2_scale3 τ]
  have hE2_1 := ramanujan_D_E2 τ
  have hE2_rel : EisensteinSeries.E2 τ = 3 * EisensteinSeries.E2 (mulThree τ) - 2 * a2Fun τ := by
    unfold a2Fun; ring
  linear_combination -hE2_1 - (EisensteinSeries.E2 τ + 3 * EisensteinSeries.E2 (mulThree τ) - 2 * a2Fun τ) * hE2_rel

/-- **Pure 3rd-order Picard–Fuchs algebraic identity on `ℝ`:**
If `a, e, s, w, U0, U1, U2, U3` satisfy the first-order real ODE system along `y`
(with `d/dy = -2π D`), then `(d/dy)³ (U0 / a) = -8 π³ * a² * s * P_w(U)`. -/
theorem hasDerivAt3_div_a2_real
    {a e s w U0 U1 U2 U3 : ℝ → ℝ} {y : ℝ}
    (ha_ne : a y ≠ 0) (hw_ne : w y ≠ 0) (hs_sq : ∀ t, s t ^ 2 = 1 - 1 / w t)
    {I : Set ℝ} (hI : I ∈ nhds y)
    (ha_ne_I : ∀ t ∈ I, a t ≠ 0)
    (hw_ne_I : ∀ t ∈ I, w t ≠ 0)
    (hda : ∀ t ∈ I, HasDerivAt a (-2 * Real.pi * (a t * (e t / 2 - a t * (s t / 3 + 1 / 6)))) t)
    (hde : ∀ t ∈ I, HasDerivAt e (-2 * Real.pi * (e t ^ 2 / 4 - a t ^ 2 * (5 / 36 + s t / 9))) t)
    (hds : ∀ t ∈ I, HasDerivAt s (-2 * Real.pi * (-a t / (2 * w t))) t)
    (hdw : ∀ t ∈ I, HasDerivAt w (-2 * Real.pi * (-a t * s t * w t)) t)
    (hdU0 : ∀ t ∈ I, HasDerivAt U0 (U1 t * (-2 * Real.pi * (-a t * s t * w t))) t)
    (hdU1 : ∀ t ∈ I, HasDerivAt U1 (U2 t * (-2 * Real.pi * (-a t * s t * w t))) t)
    (hdU2 : ∀ t ∈ I, HasDerivAt U2 (U3 t * (-2 * Real.pi * (-a t * s t * w t))) t) :
    let F0 : ℝ → ℝ := fun t => U0 t / a t
    let F1 : ℝ → ℝ := fun t =>
      2 * Real.pi * (s t * w t * U1 t + U0 t * (e t / (2 * a t) - s t / 3 - 1 / 6))
    let F2 : ℝ → ℝ := fun t =>
      4 * Real.pi ^ 2 * (
        a t * s t ^ 2 * w t ^ 2 * U2 t +
        (e t * s t * w t / 2 + a t * (2 / 3 * w t - 1 / 6 - w t * s t / 6)) * U1 t +
        U0 t * (e t ^ 2 / (8 * a t) - e t * (s t / 6 + 1 / 12) +
          a t * (5 / 72 + s t / 18 - 1 / (6 * w t))))
    HasDerivAt F0 (F1 y) y ∧ HasDerivAt F1 (F2 y) y ∧
      HasDerivAt F2 (-8 * Real.pi ^ 3 * (a y ^ 2 * s y) *
        ((-1 / (9 * w y)) * U0 y + (2 / 9 - w y) * U1 y +
          (3 / 2 * w y - 3 * w y ^ 2) * U2 y + (w y ^ 2 - w y ^ 3) * U3 y)) y := by
  intro F0 F1 F2
  have hyI : y ∈ I := mem_of_mem_nhds hI
  have hF0 : ∀ t ∈ I, HasDerivAt F0 (F1 t) t := fun t ht => by
    have hq := (hdU0 t ht).div (hda t ht) (ha_ne_I t ht)
    refine hq.congr_deriv ?_
    have hat : a t ≠ 0 := ha_ne_I t ht
    dsimp only [F1]
    field_simp [hat]; ring
  have hF1 : ∀ t ∈ I, HasDerivAt F1 (F2 t) t := fun t ht => by
    have hat : a t ≠ 0 := ha_ne_I t ht
    have hwt : w t ≠ 0 := hw_ne_I t ht
    have hst : s t ^ 2 = 1 - 1 / w t := hs_sq t
    have h1 := ((hds t ht).mul (hdw t ht)).mul (hdU1 t ht)
    have hd2a := (hda t ht).const_mul 2
    have h_ea := (((hde t ht).div hd2a (mul_ne_zero (by norm_num) hat)).sub
      ((hds t ht).div_const 3)).sub_const (1 / 6)
    have h2 := (hdU0 t ht).mul h_ea
    have htot := (h1.add h2).const_mul (2 * Real.pi)
    refine htot.congr_deriv ?_
    dsimp only [F2]
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
    field_simp [hat, hwt]
    ring_nf
    rw [hst]
    field_simp [hwt]; ring
  have hF2 : HasDerivAt F2 (-8 * Real.pi ^ 3 * (a y ^ 2 * s y) *
      ((-1 / (9 * w y)) * U0 y + (2 / 9 - w y) * U1 y +
        (3 / 2 * w y - 3 * w y ^ 2) * U2 y + (w y ^ 2 - w y ^ 3) * U3 y)) y := by
    have hsy : s y ^ 2 = 1 - 1 / w y := hs_sq y
    have hsy3 : s y ^ 3 = s y * (1 - 1 / w y) := by rw [pow_succ', hsy]
    have ht1 := (((hda y hyI).mul ((hds y hyI).pow 2)).mul ((hdw y hyI).pow 2)).mul (hdU2 y hyI)
    have ht2a := ((((hde y hyI).mul (hds y hyI)).mul (hdw y hyI)).div_const 2).add
      ((hda y hyI).mul (((((hdw y hyI).const_mul (2 / 3)).sub_const (1 / 6)).sub
        (((hdw y hyI).mul (hds y hyI)).div_const 6))))
    have ht2 := ht2a.mul (hdU1 y hyI)
    have hp1 := ((hde y hyI).pow 2).div ((hda y hyI).const_mul 8) (mul_ne_zero (by norm_num) ha_ne)
    have hp2 := (hde y hyI).mul (((hds y hyI).div_const 6).add_const (1 / 12))
    have hp3_in := ((hasDerivAt_const y (5 / 72 : ℝ)).add ((hds y hyI).div_const 18)).sub
      ((hasDerivAt_const y (1 : ℝ)).div ((hdw y hyI).const_mul 6) (mul_ne_zero (by norm_num) hw_ne))
    have ht3a := (hp1.sub hp2).add ((hda y hyI).mul hp3_in)
    have ht3 := (hdU0 y hyI).mul ht3a
    have htot := ((ht1.add ht2).add ht3).const_mul (4 * Real.pi ^ 2)
    refine htot.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply]
    field_simp [ha_ne, hw_ne]
    ring_nf
    rw [hsy3, hsy]
    field_simp [hw_ne]; ring
  exact ⟨hF0 y hyI, hF1 y hyI, hF2⟩
end

section
open UpperHalfPlane ModularForm EisensteinSeries Derivative
open scoped Manifold ModularForm Pointwise

/-! ### Part 1: Real-valued restrictions along `tauOfY y hy = 1/2 + i * y` -/

noncomputable def a2Real (y : ℝ) : ℝ :=
  if h : 0 < y then (a2Fun (tauOfY y h)).re else 0

noncomputable def e2_3Real (y : ℝ) : ℝ :=
  if h : 0 < y then (EisensteinSeries.E2 (mulThree (tauOfY y h))).re else 0

noncomputable def E4Real (y : ℝ) : ℝ :=
  if h : 0 < y then (ModularForm.E₄ (tauOfY y h)).re else 0

noncomputable def E4_3Real (y : ℝ) : ℝ :=
  if h : 0 < y then (ModularForm.E₄ (mulThree (tauOfY y h))).re else 0

noncomputable def tReal (y : ℝ) : ℝ :=
  if h : 0 < y then (tFn (tauOfY y h)).re else 0

noncomputable def sReal (y : ℝ) : ℝ :=
  (tReal y - 27) / (tReal y + 27)

noncomputable def wReal (y : ℝ) : ℝ :=
  (tReal y + 27) ^ 2 / (108 * tReal y)

lemma mulThree_tauOfY_eq_T_smul {y : ℝ} (hy : 0 < y) :
    mulThree (tauOfY y hy) = Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T •
      tauOfY (3 * y) (by linarith) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul]
  have hdet := mapGL_det ModularGroup.T
  have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T)
      (tauOfY (3 * y) (by linarith) : ℂ) = (tauOfY (3 * y) (by linarith) : ℂ) + 1 := by
    simp only [UpperHalfPlane.num, mapGL_entry]; simp [ModularGroup.T]
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T)
      (tauOfY (3 * y) (by linarith) : ℂ) = 1 := by
    rw [mapGL_denom]; simp [ModularGroup.T]
  rw [hnum, hden, div_one]
  unfold UpperHalfPlane.σ
  rw [hdet]
  simp only [zero_lt_one, ↓reduceIte, ContinuousAlgEquiv.refl_apply, coe_mulThree, tauOfY]
  push_cast; ring

lemma E4_mulThree_tauOfY {y : ℝ} (hy : 0 < y) :
    ModularForm.E₄ (mulThree (tauOfY y hy)) = ModularForm.E₄ (tauOfY (3 * y) (by linarith)) := by
  rw [mulThree_tauOfY_eq_T_smul hy]
  have hT := congrFun (ModularForm.E₄.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩)
    (tauOfY (3 * y) (by linarith))
  rw [slash_mapGL_apply, mapGL_denom] at hT
  simpa [ModularGroup.T] using hT

lemma E2_mulThree_tauOfY {y : ℝ} (hy : 0 < y) :
    EisensteinSeries.E2 (mulThree (tauOfY y hy)) = EisensteinSeries.E2 (tauOfY (3 * y) (by linarith)) := by
  rw [mulThree_tauOfY_eq_T_smul hy]
  have hT := congrFun (EisensteinSeries.E2_slash_action ModularGroup.T)
    (tauOfY (3 * y) (by linarith))
  simp only [EisensteinSeries.D2_T, smul_zero, sub_zero] at hT
  rw [slash_SL2Z_apply, mapGL_denom] at hT
  simpa [ModularGroup.T] using hT

lemma E2_tauOfY_im_zero {y : ℝ} (hy : 0 < y) :
    (EisensteinSeries.E2 (tauOfY y hy)).im = 0 := by
  rw [EisensteinSeries.E2_eq_tsum_cexp, cexp_tauOfY hy]
  have hsum : Summable (fun n : ℕ+ =>
      ((ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * qOfY y ^ (n : ℕ) : ℝ)) := by
    have h1 : Summable (fun n : ℕ => (ArithmeticFunction.sigma 1 n : ℝ) * qOfY y ^ n) := by
      have hlt : ‖qOfY y‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_qOfY_lt_one hy
      refine Summable.of_norm_bounded (g := fun n => (n : ℝ) ^ 2 * ‖qOfY y‖ ^ n)
        (summable_pow_mul_geometric_of_norm_lt_one (k := 2) (by simpa using hlt)) fun n => ?_
      rw [norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hsig : ArithmeticFunction.sigma 1 n ≤ n ^ 2 := by
        rw [ArithmeticFunction.sigma_apply]
        calc ∑ d ∈ n.divisors, d ^ 1 ≤ ∑ _d ∈ n.divisors, n :=
              Finset.sum_le_sum fun d hd => by
                simpa using Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
                  (Nat.dvd_of_mem_divisors hd)
          _ = n.divisors.card * n := by simp
          _ ≤ n * n := Nat.mul_le_mul_right n (by
              by_cases hn0 : n = 0
              · subst hn0; simp
              · exact (Finset.card_le_card (fun d hd => Finset.mem_Icc.mpr
                  ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
                    (Nat.dvd_of_mem_divisors hd)⟩)).trans (by simp))
          _ = n ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsig) (by positivity)
    exact h1.comp_injective PNat.coe_injective
  have htsum : (∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℂ) * (qOfY y : ℂ) ^ (n : ℕ)) =
      ((∑' n : ℕ+, (ArithmeticFunction.sigma 1 (n : ℕ) : ℝ) * qOfY y ^ (n : ℕ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    push_cast; rfl
  rw [htsum]
  norm_cast

lemma a2Fun_tauOfY_eq {y : ℝ} (hy : 0 < y) :
    a2Fun (tauOfY y hy) = (a2Real y : ℂ) := by
  simp only [a2Real, hy, ↓reduceDIte]
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, a2Fun, E2_mulThree_tauOfY hy]
    simp [E2_tauOfY_im_zero hy, E2_tauOfY_im_zero (by linarith : 0 < 3 * y)]

lemma e2_3_tauOfY_eq {y : ℝ} (hy : 0 < y) :
    EisensteinSeries.E2 (mulThree (tauOfY y hy)) = (e2_3Real y : ℂ) := by
  simp only [e2_3Real, hy, ↓reduceDIte]
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im, E2_mulThree_tauOfY hy, E2_tauOfY_im_zero (by linarith)]

lemma E4_tauOfY_eq_real {y : ℝ} (hy : 0 < y) :
    ModularForm.E₄ (tauOfY y hy) = (E4Real y : ℂ) := by
  simp only [E4Real, hy, ↓reduceDIte]
  rw [E4_tauOfY_eq hy]; simp

lemma E4_scale3_tauOfY_eq_real {y : ℝ} (hy : 0 < y) :
    ModularForm.E₄ (mulThree (tauOfY y hy)) = (E4_3Real y : ℂ) := by
  simp only [E4_3Real, hy, ↓reduceDIte]
  rw [E4_mulThree_tauOfY hy, E4_tauOfY_eq (by linarith)]; simp

lemma tFn_tauOfY_eq_real_and_neg {y : ℝ} (hy : 0 < y) :
    tFn (tauOfY y hy) = (tReal y : ℂ) ∧ tReal y < 0 := by
  have hqnorm1 : ‖(qOfY y : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_qOfY_lt_one hy
  have hqnorm3 : ‖(qOfY y : ℂ) ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqnorm1 (by norm_num)
  have hprod_ofReal : ∀ {r : ℝ} (_hr : ‖(r : ℂ)‖ < 1),
      (∏' n : ℕ, (1 - (r : ℂ) ^ (n + 1))) = ((∏' n : ℕ, (1 - r ^ (n + 1)) : ℝ) : ℂ) := by
    intro r hr
    obtain ⟨a, ha⟩ := ModularForm.multipliable_one_sub_pow hr
    have hcast : ∀ s : Finset ℕ, (∏ n ∈ s, (1 - (r : ℂ) ^ (n + 1))) =
        ((∏ n ∈ s, (1 - r ^ (n + 1)) : ℝ) : ℂ) := by
      intro s; push_cast; rfl
    have hre : HasProd (fun n : ℕ => 1 - r ^ (n + 1)) a.re := by
      have h := (Complex.continuous_re.tendsto a).comp ha
      rw [HasProd]
      refine h.congr fun s => ?_
      simp only [Function.comp_apply, hcast, Complex.ofReal_re]
    have him : a.im = 0 := by
      have h := (Complex.continuous_im.tendsto a).comp ha
      have h0 : (fun s : Finset ℕ => (∏ n ∈ s, (1 - (r : ℂ) ^ (n + 1))).im) = fun _ => 0 := by
        funext s; rw [hcast, Complex.ofReal_im]
      rw [Function.comp_def, h0] at h
      exact tendsto_nhds_unique h tendsto_const_nhds
    rw [ha.tprod_eq, hre.tprod_eq]
    exact Complex.ext rfl him
  have hfactor : (Function.Periodic.qParam 24 (tauOfY y hy : ℂ) /
      Function.Periodic.qParam 24 (mulThree (tauOfY y hy) : ℂ)) ^ 12 = ((qOfY y)⁻¹ : ℂ) := by
    have h1 : Function.Periodic.qParam 1 (tauOfY y hy : ℂ) *
        (Function.Periodic.qParam 24 (tauOfY y hy : ℂ) /
          Function.Periodic.qParam 24 (mulThree (tauOfY y hy) : ℂ)) ^ 12 = 1 := by
      simp only [Function.Periodic.qParam, coe_mulThree, Complex.ofReal_one, div_one]
      rw [← Complex.exp_sub, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have harg : 2 * ↑Real.pi * Complex.I * (tauOfY y hy : ℂ) +
          (12 : ℕ) * (2 * ↑Real.pi * Complex.I * (tauOfY y hy : ℂ) / ((24 : ℝ) : ℂ) -
            2 * ↑Real.pi * Complex.I * (3 * (tauOfY y hy : ℂ)) / ((24 : ℝ) : ℂ)) = 0 := by
        push_cast; ring
      rw [harg, Complex.exp_zero]
    have hq1 : Function.Periodic.qParam 1 (tauOfY y hy : ℂ) = (qOfY y : ℂ) := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]; exact cexp_tauOfY hy
    rw [hq1] at h1
    have hqne : (qOfY y : ℂ) ≠ 0 := by
      have : qOfY y < 0 := qOfY_neg
      exact_mod_cast this.ne
    exact eq_inv_of_mul_eq_one_right h1
  have hprod1 : (∏' n : ℕ, (1 - ModularForm.eta_q n (tauOfY y hy : ℂ))) =
      ((∏' n : ℕ, (1 - qOfY y ^ (n + 1)) : ℝ) : ℂ) := by
    have heq : (∏' n : ℕ, (1 - ModularForm.eta_q n (tauOfY y hy : ℂ))) =
        ∏' n : ℕ, (1 - (qOfY y : ℂ) ^ (n + 1)) := by
      congr 1; funext n
      rw [ModularForm.eta_q_eq_pow, cexp_tauOfY hy]
    rw [heq, hprod_ofReal hqnorm1]
  have hprod3 : (∏' n : ℕ, (1 - ModularForm.eta_q n (mulThree (tauOfY y hy) : ℂ))) =
      ((∏' n : ℕ, (1 - (qOfY y ^ 3) ^ (n + 1)) : ℝ) : ℂ) := by
    have heq : (∏' n : ℕ, (1 - ModularForm.eta_q n (mulThree (tauOfY y hy) : ℂ))) =
        ∏' n : ℕ, (1 - ((qOfY y ^ 3 : ℝ) : ℂ) ^ (n + 1)) := by
      congr 1; funext n
      rw [ModularForm.eta_q_eq_pow, coe_mulThree]
      have hq3 : Complex.exp (2 * ↑Real.pi * Complex.I * (3 * (tauOfY y hy : ℂ))) =
          (qOfY y : ℂ) ^ 3 := by
        rw [← cexp_tauOfY hy, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hq3]; push_cast; rfl
    rw [heq, hprod_ofReal (by simpa using hqnorm3)]
  have ht_eq : tFn (tauOfY y hy) =
      (((qOfY y)⁻¹ * ((∏' n : ℕ, (1 - qOfY y ^ (n + 1))) /
        (∏' n : ℕ, (1 - (qOfY y ^ 3) ^ (n + 1)))) ^ 12 : ℝ) : ℂ) := by
    rw [tFn, ModularForm.eta, ModularForm.eta, mul_div_mul_comm, mul_pow, hfactor, hprod1, hprod3]
    push_cast; rfl
  have htR : tReal y = (qOfY y)⁻¹ * ((∏' n : ℕ, (1 - qOfY y ^ (n + 1))) /
      (∏' n : ℕ, (1 - (qOfY y ^ 3) ^ (n + 1)))) ^ 12 := by
    simp only [tReal, hy, ↓reduceDIte, ht_eq, Complex.ofReal_re]
  refine ⟨by rw [ht_eq, htR], ?_⟩
  rw [htR]
  have hqneg : (qOfY y)⁻¹ < 0 := inv_lt_zero.mpr qOfY_neg
  have hratio_ne : (∏' n : ℕ, (1 - qOfY y ^ (n + 1))) /
      (∏' n : ℕ, (1 - (qOfY y ^ 3) ^ (n + 1))) ≠ 0 := by
    have hne1 : (∏' n : ℕ, (1 - qOfY y ^ (n + 1))) ≠ 0 := by
      intro h0
      have hc := ModularForm.eta_tprod_ne_zero (tauOfY y hy).im_pos
      rw [hprod1, h0, Complex.ofReal_zero] at hc
      exact hc rfl
    have hne3 : (∏' n : ℕ, (1 - (qOfY y ^ 3) ^ (n + 1))) ≠ 0 := by
      intro h0
      have hc := ModularForm.eta_tprod_ne_zero (mulThree (tauOfY y hy)).im_pos
      rw [hprod3, h0, Complex.ofReal_zero] at hc
      exact hc rfl
    exact div_ne_zero hne1 hne3
  have hpow_pos : 0 < ((∏' n : ℕ, (1 - qOfY y ^ (n + 1))) /
      (∏' n : ℕ, (1 - (qOfY y ^ 3) ^ (n + 1)))) ^ 12 := by
    have hsq : ((∏' n : ℕ, (1 - qOfY y ^ (n + 1))) /
        (∏' n : ℕ, (1 - (qOfY y ^ 3) ^ (n + 1)))) ^ 12 =
        (((∏' n : ℕ, (1 - qOfY y ^ (n + 1))) /
          (∏' n : ℕ, (1 - (qOfY y ^ 3) ^ (n + 1)))) ^ 6) ^ 2 := by ring
    rw [hsq]
    exact sq_pos_of_ne_zero (pow_ne_zero 6 hratio_ne)
  exact mul_neg_of_neg_of_pos hqneg hpow_pos

lemma tFn_tauOfY_eq_real {y : ℝ} (hy : 0 < y) : tFn (tauOfY y hy) = (tReal y : ℂ) :=
  (tFn_tauOfY_eq_real_and_neg hy).1

lemma tReal_neg {y : ℝ} (hy : 0 < y) : tReal y < 0 :=
  (tFn_tauOfY_eq_real_and_neg hy).2

/-! ### Part 2: Exact CM evaluations at `yStar = 1 / (2 √3)` -/

noncomputable def rhoUHP : UpperHalfPlane :=
  ⟨(-1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ), by simp⟩

lemma E4_rhoUHP_eq_zero : ModularForm.E₄ rhoUHP = 0 := by
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ModularGroup.S * ModularGroup.T
  have hfix : Matrix.SpecialLinearGroup.mapGL ℝ γ • rhoUHP = rhoUHP := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul]
    have hdet := mapGL_det γ
    have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ γ) (rhoUHP : ℂ) = -1 := by
      simp only [UpperHalfPlane.num, mapGL_entry, γ, ModularGroup.S, ModularGroup.T]
      change (((!![0, -1; 1, 0] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℝ) : ℂ) *
        (rhoUHP : ℂ) + (((!![0, -1; 1, 0] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℝ) : ℂ) = -1
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (rhoUHP : ℂ) =
        (rhoUHP : ℂ) + 1 := by
      rw [mapGL_denom]
      have h10 : γ 1 0 = 1 := by decide
      have h11 : γ 1 1 = 1 := by decide
      rw [h10, h11]; simp
    rw [hnum, hden]
    unfold UpperHalfPlane.σ
    rw [hdet]
    simp only [zero_lt_one, ↓reduceIte, ContinuousAlgEquiv.refl_apply]
    have hne : (rhoUHP : ℂ) + 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp [rhoUHP] at this
    rw [div_eq_iff hne]
    simp only [rhoUHP]
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    push_cast; ring_nf
    rw [Complex.I_sq, hsq3]; ring
  have hslash := congrFun (ModularForm.E₄.slash_action_eq' _ ⟨γ, rfl⟩) rhoUHP
  rw [slash_mapGL_apply, hfix, mapGL_denom] at hslash
  have h10 : γ 1 0 = 1 := by decide
  have h11 : γ 1 1 = 1 := by decide
  rw [h10, h11] at hslash
  simp only [Int.cast_one, one_mul] at hslash
  have hne : (rhoUHP : ℂ) + 1 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [rhoUHP] at this
  have hpow : ((rhoUHP : ℂ) + 1) ^ 4 ≠ 1 := by
    intro h1
    have hval : ((rhoUHP : ℂ) + 1) ^ 4 = (-1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
      simp only [rhoUHP]
      have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      have hsq3_4 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 4 = 9 := by
        calc ((Real.sqrt 3 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 3 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
          _ = 9 := by rw [hsq3]; norm_num
      have hsq3_3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 3 = 3 * ((Real.sqrt 3 : ℝ) : ℂ) := by
        rw [pow_succ, hsq3]
      have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
      have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; simp
      push_cast; ring_nf; rw [hI4, hI3, Complex.I_sq, hsq3_4, hsq3_3, hsq3]; ring
    rw [hval] at h1
    have him := congrArg Complex.im h1
    simp at him
  have hmul : ModularForm.E₄ rhoUHP * (((rhoUHP : ℂ) + 1) ^ 4 - 1) = 0 := by
    rw [zpow_neg, zpow_ofNat] at hslash
    change ModularForm.E₄ rhoUHP * (((rhoUHP : ℂ) + 1) ^ 4)⁻¹ = ModularForm.E₄ rhoUHP at hslash
    have h2 : ModularForm.E₄ rhoUHP = ModularForm.E₄ rhoUHP * ((rhoUHP : ℂ) + 1) ^ 4 := by
      calc ModularForm.E₄ rhoUHP
          = ModularForm.E₄ rhoUHP * (((rhoUHP : ℂ) + 1) ^ 4)⁻¹ * ((rhoUHP : ℂ) + 1) ^ 4 := by
              field_simp [hne]
        _ = ModularForm.E₄ rhoUHP * ((rhoUHP : ℂ) + 1) ^ 4 := by rw [hslash]
    linear_combination -h2
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hpow)

lemma E4_scale3_tauStar_eq_zero :
    ModularForm.E₄ (mulThree (tauOfY yStar yStar_pos)) = 0 := by
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ModularGroup.T * ModularGroup.T
  have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ γ • rhoUHP = mulThree (tauOfY yStar yStar_pos) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul]
    have hdet := mapGL_det γ
    have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ γ) (rhoUHP : ℂ) =
        (rhoUHP : ℂ) + 2 := by
      simp only [UpperHalfPlane.num, mapGL_entry]
      have h00 : γ 0 0 = 1 := by decide
      have h01 : γ 0 1 = 2 := by decide
      rw [h00, h01]; simp
    have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (rhoUHP : ℂ) = 1 := by
      rw [mapGL_denom]
      have h10 : γ 1 0 = 0 := by decide
      have h11 : γ 1 1 = 1 := by decide
      rw [h10, h11]; simp
    rw [hnum, hden, div_one]
    unfold UpperHalfPlane.σ
    rw [hdet]
    simp only [zero_lt_one, ↓reduceIte, ContinuousAlgEquiv.refl_apply, rhoUHP, coe_mulThree,
      tauOfY, yStar]
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq3_2 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    push_cast
    field_simp [hsq3]
    linear_combination Complex.I * hsq3_2
  have hslash := congrFun (ModularForm.E₄.slash_action_eq' _ ⟨γ, rfl⟩) rhoUHP
  rw [slash_mapGL_apply, hsmul, mapGL_denom] at hslash
  have h10 : γ 1 0 = 0 := by decide
  have h11 : γ 1 1 = 1 := by decide
  rw [h10, h11] at hslash
  simpa [E4_rhoUHP_eq_zero] using hslash

lemma E4_tauStar_eq_zero :
    ModularForm.E₄ (tauOfY yStar yStar_pos) = 0 := by
  let γ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 1, 2], by decide⟩
  have h00 : γ 0 0 = 1 := rfl
  have h01 : γ 0 1 = 1 := rfl
  have h10 : γ 1 0 = 1 := rfl
  have h11 : γ 1 1 = 2 := rfl
  have hsmul : Matrix.SpecialLinearGroup.mapGL ℝ γ • rhoUHP = tauOfY yStar yStar_pos := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul]
    have hdet := mapGL_det γ
    have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ γ) (rhoUHP : ℂ) =
        (rhoUHP : ℂ) + 1 := by
      simp only [UpperHalfPlane.num, mapGL_entry, h00, h01]; simp
    have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (rhoUHP : ℂ) =
        (rhoUHP : ℂ) + 2 := by
      rw [mapGL_denom, h10, h11]; simp
    rw [hnum, hden]
    unfold UpperHalfPlane.σ
    rw [hdet]
    simp only [zero_lt_one, ↓reduceIte, ContinuousAlgEquiv.refl_apply]
    have hne : (rhoUHP : ℂ) + 2 ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp [rhoUHP] at this
    rw [div_eq_iff hne]
    simp only [rhoUHP, tauOfY, yStar]
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq3_2 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    push_cast; field_simp [hsq3]; ring_nf
    rw [Complex.I_sq, hsq3_2]; ring
  have hslash := congrFun (ModularForm.E₄.slash_action_eq' _ ⟨γ, rfl⟩) rhoUHP
  rw [slash_mapGL_apply, hsmul, mapGL_denom] at hslash
  change ModularForm.E₄ (tauOfY yStar yStar_pos) *
      ((γ 1 0 : ℂ) * (rhoUHP : ℂ) + (γ 1 1 : ℂ)) ^ (-4 : ℤ) = ModularForm.E₄ rhoUHP at hslash
  have hne : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) (rhoUHP : ℂ) ≠ 0 := by
    rw [mapGL_denom, h10, h11]; intro h0; have := congrArg Complex.im h0; simp [rhoUHP] at this
  rw [E4_rhoUHP_eq_zero] at hslash
  have hpow_ne : ((γ 1 0 : ℂ) * (rhoUHP : ℂ) + (γ 1 1 : ℂ)) ^ (-4 : ℤ) ≠ 0 := by
    refine zpow_ne_zero _ ?_
    rwa [← mapGL_denom]
  exact (mul_eq_zero.mp hslash).resolve_right hpow_ne

lemma a2_tauStar_eq_zero : a2Fun (tauOfY yStar yStar_pos) = 0 := by
  have h4 := weight4_identity (tauOfY yStar yStar_pos)
  rw [E4_tauStar_eq_zero, E4_scale3_tauStar_eq_zero] at h4
  have hsq : a2Fun (tauOfY yStar yStar_pos) ^ 2 = 0 := by linear_combination h4 / 10
  exact sq_eq_zero_iff.mp hsq

lemma a2Real_yStar_eq_zero : a2Real yStar = 0 := by
  have h := a2Fun_tauOfY_eq yStar_pos
  rw [a2_tauStar_eq_zero] at h
  exact_mod_cast h.symm

lemma tFn_tauStar_eq : tFn (tauOfY yStar yStar_pos) = -27 := by
  have hd := tFn_discriminant_eq (tauOfY yStar yStar_pos)
  rw [a2_tauStar_eq_zero] at hd
  have hD := ModularForm.discriminant_ne_zero (tauOfY yStar yStar_pos)
  have hpow0 : (tFn (tauOfY yStar yStar_pos) + 27) ^ 4 = 0 :=
    (mul_eq_zero.mp (by simpa using hd)).resolve_right hD
  have h0 : tFn (tauOfY yStar yStar_pos) + 27 = 0 := eq_zero_of_pow_eq_zero hpow0
  linear_combination h0

lemma tReal_yStar_eq : tReal yStar = -27 := by
  have h := tFn_tauOfY_eq_real yStar_pos
  rw [tFn_tauStar_eq] at h
  exact_mod_cast h.symm

/-! ### Part 3: Strict positivity on `(yStar, ∞)` -/

private noncomputable def E4SeriesReal (u : ℝ) : ℝ :=
  1 + 240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℝ) * (-u) ^ (n + 1)

private lemma E4_3Real_eq_E4SeriesReal {y : ℝ} (hy : 0 < y) :
    E4_3Real y = E4SeriesReal (Real.exp (-6 * Real.pi * y)) := by
  have h1 := E4_scale3_tauOfY_eq_real hy
  rw [E4_mulThree_tauOfY hy, E4_tauOfY_eq (by linarith)] at h1
  have h2 : E4_3Real y = 1 + 240 * d3psiSeries (qOfY (3 * y)) := by exact_mod_cast h1.symm
  rw [h2, d3psiSeries_eq_sigma3 (abs_qOfY_lt_one (by linarith)), E4SeriesReal]
  congr 2; refine tsum_congr fun n => ?_
  have hq : qOfY (3 * y) = -Real.exp (-6 * Real.pi * y) := by
    unfold qOfY; congr 2; ring
  rw [hq]

private lemma sigma3_le_pow_four (n : ℕ) : ArithmeticFunction.sigma 3 n ≤ n ^ 4 := by
  rw [ArithmeticFunction.sigma_apply]
  calc ∑ d ∈ n.divisors, d ^ 3 ≤ ∑ _d ∈ n.divisors, n ^ 3 :=
        Finset.sum_le_sum fun d hd => Nat.pow_le_pow_left
          (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd))
            (Nat.dvd_of_mem_divisors hd)) 3
    _ = n.divisors.card * n ^ 3 := by simp
    _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ (by
        by_cases hn0 : n = 0
        · subst hn0; simp
        · exact (Finset.card_le_card (fun d hd => Finset.mem_Icc.mpr
            ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
              (Nat.dvd_of_mem_divisors hd)⟩)).trans (by simp))
    _ = n ^ 4 := by ring

private lemma E4SeriesReal_deriv_neg {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 100) :
    ∃ d : ℝ, HasDerivAt E4SeriesReal d u ∧ d < 0 := by
  let f : ℕ → ℝ → ℝ := fun n x => (ArithmeticFunction.sigma 3 (n + 1) : ℝ) * (-x) ^ (n + 1)
  let f' : ℕ → ℝ → ℝ := fun n x =>
    -((ArithmeticFunction.sigma 3 (n + 1) : ℝ) * ((n : ℝ) + 1) * (-x) ^ n)
  let b : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ 5 * (1 / 100 : ℝ) ^ n
  have hb_sum : Summable b := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (k := 5) (by norm_num : ‖(1 / 100 : ℝ)‖ < 1)
    have hshift := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 5 * (1 / 100 : ℝ) ^ n) 1).mpr h
    refine (hshift.mul_left 100).congr fun n => ?_
    dsimp only [b]; push_cast; rw [pow_succ']; ring
  have hf_sum : Summable (fun n => f n u) := by
    refine Summable.of_norm_bounded (g := b) hb_sum fun n => ?_
    dsimp only [f, b]
    rw [norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hu0.le]
    have hs : (ArithmeticFunction.sigma 3 (n + 1) : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by
      exact_mod_cast sigma3_le_pow_four (n + 1)
    have hpow : u ^ (n + 1) ≤ (1 / 100 : ℝ) ^ n := by
      calc u ^ (n + 1) = u * u ^ n := pow_succ' u n
        _ ≤ 1 * (1 / 100 : ℝ) ^ n := mul_le_mul (by linarith) (pow_le_pow_left₀ hu0.le hu1.le n)
            (by positivity) (by norm_num)
        _ = (1 / 100 : ℝ) ^ n := one_mul _
    calc (ArithmeticFunction.sigma 3 (n + 1) : ℝ) * u ^ (n + 1)
        ≤ ((n : ℝ) + 1) ^ 4 * (1 / 100 : ℝ) ^ n := mul_le_mul hs hpow (by positivity) (by positivity)
      _ ≤ ((n : ℝ) + 1) ^ 5 * (1 / 100 : ℝ) ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) 4]
  have hderiv : HasDerivAt (fun x => ∑' n : ℕ, f n x) (∑' n : ℕ, f' n u) u := by
    refine hasDerivAt_tsum_of_isPreconnected (g := f) (g' := f') (u := b) (t := Set.Ioo 0 (1 / 100))
      hb_sum isOpen_Ioo isPreconnected_Ioo (fun n x _ => ?_) (fun n x hx => ?_)
      ⟨hu0, hu1⟩ hf_sum ⟨hu0, hu1⟩
    · have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      have hpow := (hneg.pow (n + 1)).const_mul (ArithmeticFunction.sigma 3 (n + 1) : ℝ)
      refine hpow.congr_deriv ?_
      dsimp only [f']; push_cast; ring
    · dsimp only [f', b]
      rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hx.1.le]
      have hs : (ArithmeticFunction.sigma 3 (n + 1) : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by
        exact_mod_cast sigma3_le_pow_four (n + 1)
      have hpow : x ^ n ≤ (1 / 100 : ℝ) ^ n := pow_le_pow_left₀ hx.1.le hx.2.le n
      calc (ArithmeticFunction.sigma 3 (n + 1) : ℝ) * ((n : ℝ) + 1) * x ^ n
          ≤ ((n : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) * (1 / 100 : ℝ) ^ n :=
            mul_le_mul (mul_le_mul_of_nonneg_right hs (by positivity)) hpow (pow_nonneg hx.1.le n) (by positivity)
        _ = ((n : ℝ) + 1) ^ 5 * (1 / 100 : ℝ) ^ n := by ring
  refine ⟨240 * ∑' n : ℕ, f' n u, (hderiv.const_mul 240).const_add 1, ?_⟩
  have hsum_f' : Summable (fun n => f' n u) := by
    refine Summable.of_norm_bounded (g := b) hb_sum fun n => ?_
    dsimp only [f', b]
    rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hu0.le]
    have hs : (ArithmeticFunction.sigma 3 (n + 1) : ℝ) ≤ ((n : ℝ) + 1) ^ 4 := by
      exact_mod_cast sigma3_le_pow_four (n + 1)
    calc (ArithmeticFunction.sigma 3 (n + 1) : ℝ) * ((n : ℝ) + 1) * u ^ n
        ≤ ((n : ℝ) + 1) ^ 4 * ((n : ℝ) + 1) * (1 / 100 : ℝ) ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_right hs (by positivity))
            (pow_le_pow_left₀ hu0.le hu1.le n) (by positivity) (by positivity)
      _ = ((n : ℝ) + 1) ^ 5 * (1 / 100 : ℝ) ^ n := by ring
  rw [hsum_f'.tsum_eq_zero_add]
  have hf'0 : f' 0 u = -1 := by
    dsimp only [f']
    have hs1 : ArithmeticFunction.sigma 3 1 = 1 := by rw [ArithmeticFunction.sigma_apply]; decide
    simp [hs1]
  rw [hf'0]
  have hpow5_le : ∀ n : ℕ, ((n : ℝ) + 2) ^ 5 ≤ 32 * (8 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hstep : ((n : ℝ) + 3) ^ 5 ≤ 8 * ((n : ℝ) + 2) ^ 5 := by
        have hdiff : 8 * ((n : ℝ) + 2) ^ 5 - ((n : ℝ) + 3) ^ 5 =
            7 * (n : ℝ) ^ 5 + 65 * (n : ℝ) ^ 4 + 230 * (n : ℝ) ^ 3 +
            370 * (n : ℝ) ^ 2 + 235 * (n : ℝ) + 13 := by ring
        have hpos : (0 : ℝ) ≤ 7 * (n : ℝ) ^ 5 + 65 * (n : ℝ) ^ 4 + 230 * (n : ℝ) ^ 3 +
            370 * (n : ℝ) ^ 2 + 235 * (n : ℝ) + 13 := by positivity
        linarith
      calc (((n + 1 : ℕ) : ℝ) + 2) ^ 5 = ((n : ℝ) + 3) ^ 5 := by push_cast; ring
        _ ≤ 8 * ((n : ℝ) + 2) ^ 5 := hstep
        _ ≤ 8 * (32 * (8 : ℝ) ^ n) := by linarith
        _ = 32 * (8 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have htail_le : ∑' n : ℕ, f' (n + 1) u ≤ (32 / 100 : ℝ) * (1 - 8 / 100 : ℝ)⁻¹ := by
    have hgeom : Summable (fun n : ℕ => (32 / 100 : ℝ) * (8 / 100 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_term : ∀ n : ℕ, f' (n + 1) u ≤ (32 / 100 : ℝ) * (8 / 100 : ℝ) ^ n := by
      intro n
      have h1 : f' (n + 1) u ≤ ‖f' (n + 1) u‖ := le_abs_self _
      have h2 : ‖f' (n + 1) u‖ ≤ b (n + 1) := by
        dsimp only [f', b]
        rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg (Nat.cast_nonneg _),
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hu0.le]
        have hs : (ArithmeticFunction.sigma 3 (n + 2) : ℝ) ≤ ((n : ℝ) + 2) ^ 4 := by
          exact_mod_cast sigma3_le_pow_four (n + 2)
        have hpow : u ^ (n + 1) ≤ (1 / 100 : ℝ) ^ (n + 1) := pow_le_pow_left₀ hu0.le hu1.le (n + 1)
        calc (ArithmeticFunction.sigma 3 (n + 2) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) * u ^ (n + 1)
            ≤ ((n : ℝ) + 2) ^ 4 * ((n : ℝ) + 2) * (1 / 100 : ℝ) ^ (n + 1) := by
              push_cast
              have hnn : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
              have hle1 : (ArithmeticFunction.sigma 3 (n + 2) : ℝ) * ((n : ℝ) + 1 + 1) ≤
                  ((n : ℝ) + 2) ^ 4 * ((n : ℝ) + 2) := by
                have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
                rw [h2]; exact mul_le_mul_of_nonneg_right hs hnn
              exact mul_le_mul hle1 hpow (by positivity) (by positivity)
          _ = (((n + 1 : ℕ) : ℝ) + 1) ^ 5 * (1 / 100 : ℝ) ^ (n + 1) := by push_cast; ring
      have h3 : b (n + 1) ≤ (32 / 100 : ℝ) * (8 / 100 : ℝ) ^ n := by
        dsimp only [b]
        calc (((n + 1 : ℕ) : ℝ) + 1) ^ 5 * (1 / 100 : ℝ) ^ (n + 1)
            = ((n : ℝ) + 2) ^ 5 * ((1 / 100 : ℝ) * (1 / 100 : ℝ) ^ n) := by
              push_cast; rw [pow_succ']; ring
          _ ≤ (32 * (8 : ℝ) ^ n) * ((1 / 100 : ℝ) * (1 / 100 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_right (hpow5_le n) (by positivity)
          _ = (32 / 100 : ℝ) * ((8 : ℝ) * (1 / 100 : ℝ)) ^ n := by rw [mul_pow]; ring
          _ = (32 / 100 : ℝ) * (8 / 100 : ℝ) ^ n := by ring
      exact h1.trans (h2.trans h3)
    calc ∑' n : ℕ, f' (n + 1) u
        ≤ ∑' n : ℕ, (32 / 100 : ℝ) * (8 / 100 : ℝ) ^ n :=
          Summable.tsum_le_tsum hle_term (hsum_f'.comp_injective Nat.succ_injective) hgeom
      _ = (32 / 100 : ℝ) * ∑' n : ℕ, (8 / 100 : ℝ) ^ n := tsum_mul_left
      _ = (32 / 100 : ℝ) * (1 - 8 / 100 : ℝ)⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hlt1 : (32 / 100 : ℝ) * (1 - 8 / 100 : ℝ)⁻¹ < 1 := by norm_num
  linarith

lemma E4_3Real_pos_of_gt_yStar {y : ℝ} (hy : yStar < y) : 0 < E4_3Real y := by
  have hy_pos : 0 < y := lt_trans yStar_pos hy
  have hu_star_lt : Real.exp (-6 * Real.pi * yStar) < 1 / 100 := by
    have h6pi : 5 < 6 * Real.pi * yStar := by
      unfold yStar
      have hsq3 : (1.7 : ℝ) < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have h1 : 6 * Real.pi * (1 / (2 * Real.sqrt 3)) = Real.pi * Real.sqrt 3 := by
        have hne : Real.sqrt 3 ≠ 0 := by positivity
        field_simp [hne]; rw [Real.sq_sqrt (by norm_num)]; ring
      rw [h1]; nlinarith
    have he5 : (100 : ℝ) < Real.exp 5 := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      have : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      linarith [show (100 : ℝ) < (2.7 : ℝ) ^ 5 by norm_num]
    rw [show -6 * Real.pi * yStar = -(6 * Real.pi * yStar) by ring, Real.exp_neg]
    have hlt : Real.exp 5 < Real.exp (6 * Real.pi * yStar) := Real.exp_lt_exp.mpr h6pi
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  set u := Real.exp (-6 * Real.pi * y)
  set uStar := Real.exp (-6 * Real.pi * yStar)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt : u < uStar := Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hanti : StrictAntiOn E4SeriesReal (Set.Icc u uStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc u uStar) ?_ ?_
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hu_pos hx.1
      have hx1 : x < 1 / 100 := lt_of_le_of_lt hx.2 hu_star_lt
      obtain ⟨d, hd, _⟩ := E4SeriesReal_deriv_neg hx0 hx1
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_trans hu_pos hx.1
      have hx1 : x < 1 / 100 := lt_trans hx.2 hu_star_lt
      obtain ⟨d, hd, hneg⟩ := E4SeriesReal_deriv_neg hx0 hx1
      rwa [hd.deriv]
  have hgt : E4SeriesReal uStar < E4SeriesReal u :=
    hanti (Set.left_mem_Icc.mpr hu_lt.le) (Set.right_mem_Icc.mpr hu_lt.le) hu_lt
  rw [← E4_3Real_eq_E4SeriesReal yStar_pos, ← E4_3Real_eq_E4SeriesReal hy_pos] at hgt
  have hstar0 : E4_3Real yStar = 0 := by
    have h := E4_scale3_tauOfY_eq_real yStar_pos
    rw [E4_scale3_tauStar_eq_zero] at h
    exact_mod_cast h.symm
  linarith

lemma hasDerivAt_re_of_mdiff {f : UpperHalfPlane → ℂ} (hmd : MDiff f)
    {g : ℝ → ℝ} (hg : ∀ {y : ℝ} (hy : 0 < y), g y = (f (tauOfY y hy)).re)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt g ((-2 * (Real.pi : ℂ) * Derivative.normalizedDerivOfComplex f (tauOfY y hy)).re) y := by
  have hdiff : DifferentiableOn ℂ (f ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp hmd
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz_mem : ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) ∈ {z : ℂ | 0 < z.im} := by
    simp [hy]
  have hdiffAt : DifferentiableAt ℂ (f ∘ UpperHalfPlane.ofComplex)
      ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) :=
    hdiff.differentiableAt (hopen.mem_nhds hz_mem)
  have hγ : HasDerivAt (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) Complex.I y := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I
    have h2 := h1.const_add (1 / 2 : ℂ)
    simpa using h2
  have hcomp : HasDerivAt (fun t : ℝ => (f ∘ UpperHalfPlane.ofComplex) ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))
      (Complex.I * deriv (f ∘ UpperHalfPlane.ofComplex) ((1 / 2 : ℂ) + Complex.I * (y : ℂ))) y := by
    have h := (hdiffAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hγ
    refine h.congr_deriv ?_
    simp [smul_eq_mul]
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hcomp
  have heq : g =ᶠ[nhds y]
      (fun t : ℝ => ((f ∘ UpperHalfPlane.ofComplex) ((1 / 2 : ℂ) + Complex.I * (t : ℂ))).re) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    have ht0 : 0 < t := ht
    rw [hg ht0]
    have hof : UpperHalfPlane.ofComplex ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = tauOfY t ht0 := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [ht0])]
      rfl
    simp only [Function.comp_apply, hof]
  refine (hre.congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [Complex.reCLM_apply]
  congr 1
  have hD : Derivative.normalizedDerivOfComplex f (tauOfY y hy) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        deriv (f ∘ UpperHalfPlane.ofComplex) ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) := rfl
  rw [hD]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma hasDerivAt_tReal {y : ℝ} (hy : 0 < y) :
    HasDerivAt tReal (2 * Real.pi * a2Real y * tReal y) y := by
  have h := hasDerivAt_re_of_mdiff mdifferentiable_tFn (g := tReal)
    (fun {t} ht => by simp [tReal, ht]) hy
  refine h.congr_deriv ?_
  rw [D_tFn, a2Fun_tauOfY_eq hy, tFn_tauOfY_eq_real hy]
  have hC : (-2 * (Real.pi : ℂ) * (-(a2Real y : ℂ) * (tReal y : ℂ))) =
      ((2 * Real.pi * a2Real y * tReal y : ℝ) : ℂ) := by
    push_cast; ring
  rw [hC, Complex.ofReal_re]

lemma continuousOn_tReal : ContinuousOn tReal (Set.Ioi 0) :=
  fun _y hy => (hasDerivAt_tReal hy).continuousAt.continuousWithinAt

lemma continuousOn_a2Real : ContinuousOn a2Real (Set.Ioi 0) := by
  intro _y hy
  exact (hasDerivAt_re_of_mdiff mdifferentiable_a2Fun (g := a2Real)
    (fun {t} ht => by simp [a2Real, ht]) hy).continuousAt.continuousWithinAt

lemma tReal_lt_neg_27 {y : ℝ} (hy : yStar < y) : tReal y < -27 := by
  have hne : ∀ x : ℝ, yStar < x → tReal x ≠ -27 := by
    intro x hx h27
    have hx0 : 0 < x := lt_trans yStar_pos hx
    have hj := tFn_j_scale3_eq (tauOfY x hx0)
    rw [tFn_tauOfY_eq_real hx0, E4_scale3_tauOfY_eq_real hx0, h27] at hj
    have h0 : (-27 : ℂ) * (E4_3Real x : ℂ) ^ 3 = 0 := by
      calc (-27 : ℂ) * (E4_3Real x : ℂ) ^ 3
          = ((-27 : ℝ) : ℂ) * (E4_3Real x : ℂ) ^ 3 := by push_cast; rfl
        _ = (((-27 : ℝ) : ℂ) + 27) * (((-27 : ℝ) : ℂ) + 3) ^ 3 *
            ModularForm.discriminant (mulThree (tauOfY x hx0)) := hj
        _ = 0 := by norm_num
    have hE0 : E4_3Real x = 0 := by
      have hpow0 : (E4_3Real x : ℂ) ^ 3 = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
      exact_mod_cast eq_zero_of_pow_eq_zero hpow0
    linarith [E4_3Real_pos_of_gt_yStar hx]
  have hex : ∃ y₁ : ℝ, yStar < y₁ ∧ tReal y₁ < -27 := by
    have htend : Filter.Tendsto (fun x : ℝ =>
        if h : 0 < x then Function.Periodic.qParam 1 (tauOfY x h : ℂ) * tFn (tauOfY x h) else 0)
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun x : ℝ => tauOfY (max x 1) (by positivity))
          Filter.atTop UpperHalfPlane.atImInfty := by
        rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
        have hcomp : (UpperHalfPlane.im ∘ fun x : ℝ => tauOfY (max x 1) (by positivity)) =
            fun x : ℝ => max x 1 := by
          funext x; simp [tauOfY]
        rw [hcomp]
        exact Filter.tendsto_atTop_mono (fun x => le_max_left x 1) Filter.tendsto_id
      have h2 := q_mul_tFn_tendsto_one.comp h1
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
      simp only [Function.comp_apply, max_eq_left hx, hx0, ↓reduceDIte]
    have hev1 : ∀ᶠ x : ℝ in Filter.atTop, (1 / 2 : ℝ) < qOfY x * tReal x := by
      have hre := (Complex.continuous_re.tendsto (1 : ℂ)).comp htend
      simp only [Complex.one_re] at hre
      filter_upwards [hre.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
      simp only [Function.comp_apply, hx0, ↓reduceDIte] at hx
      have hq : Function.Periodic.qParam 1 (tauOfY x hx0 : ℂ) = (qOfY x : ℂ) := by
        simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]; exact cexp_tauOfY hx0
      rw [hq, tFn_tauOfY_eq_real hx0] at hx
      simpa using hx
    have hev2 : ∀ᶠ x : ℝ in Filter.atTop, Real.exp (-2 * Real.pi * x) < 1 / 60 := by
      have ht : Filter.Tendsto (fun x : ℝ => Real.exp (-2 * Real.pi * x)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) Filter.tendsto_id)
      exact ht.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨y₁, hy₁_gt, hy₁_prod, hy₁_exp⟩ :=
      ((Filter.eventually_gt_atTop yStar).and (hev1.and hev2)).exists
    refine ⟨y₁, hy₁_gt, ?_⟩
    have hq_eq : qOfY y₁ = -Real.exp (-2 * Real.pi * y₁) := rfl
    have hexp_pos : 0 < Real.exp (-2 * Real.pi * y₁) := Real.exp_pos _
    rw [hq_eq] at hy₁_prod
    nlinarith
  obtain ⟨y₁, hy₁_gt, hy₁_lt⟩ := hex
  by_contra hnot
  push Not at hnot
  have hgt : -27 < tReal y := lt_of_le_of_ne hnot (hne y hy).symm
  have hsub : Set.uIcc y₁ y ⊆ Set.Ioi 0 := by
    intro x hx
    have hmin : yStar < min y₁ y := lt_min hy₁_gt hy
    exact lt_trans yStar_pos (lt_of_lt_of_le hmin hx.1)
  have hmem : (-27 : ℝ) ∈ Set.Icc (tReal y₁) (tReal y) := ⟨hy₁_lt.le, hgt.le⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_uIcc (continuousOn_tReal.mono hsub) (Set.Icc_subset_uIcc hmem)
  have hc_gt : yStar < c := lt_of_lt_of_le (lt_min hy₁_gt hy) hc_mem.1
  exact hne c hc_gt hc_eq

lemma a2Real_pos {y : ℝ} (hy : yStar < y) : 0 < a2Real y := by
  have hne : ∀ x : ℝ, yStar < x → a2Real x ≠ 0 := by
    intro x hx h0
    have hx0 : 0 < x := lt_trans yStar_pos hx
    have h4 := tFn_E4_scale3_eq (tauOfY x hx0)
    rw [tFn_tauOfY_eq_real hx0, a2Fun_tauOfY_eq hx0, E4_scale3_tauOfY_eq_real hx0, h0] at h4
    have hmul : (tReal x + 27) * E4_3Real x = 0 := by
      have : ((tReal x + 27) * E4_3Real x : ℂ) = 0 := by
        simpa [Complex.ofReal_add, Complex.ofReal_mul] using h4
      exact_mod_cast this
    have ht_lt : tReal x < -27 := tReal_lt_neg_27 hx
    have hE_pos : 0 < E4_3Real x := E4_3Real_pos_of_gt_yStar hx
    nlinarith
  have hex : ∃ y₁ : ℝ, yStar < y₁ ∧ 0 < a2Real y₁ := by
    have htend : Filter.Tendsto a2Real Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun x : ℝ => tauOfY (max x 1) (by positivity))
          Filter.atTop UpperHalfPlane.atImInfty := by
        rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
        have hcomp : (UpperHalfPlane.im ∘ fun x : ℝ => tauOfY (max x 1) (by positivity)) =
            fun x : ℝ => max x 1 := by
          funext x; simp [tauOfY]
        rw [hcomp]
        exact Filter.tendsto_atTop_mono (fun x => le_max_left x 1) Filter.tendsto_id
      have hre := (Complex.continuous_re.tendsto (1 : ℂ)).comp (a2Fun_tendsto_one.comp h1)
      simp only [Complex.one_re] at hre
      refine hre.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
      simp only [Function.comp_apply, max_eq_left hx, a2Real, hx0, ↓reduceDIte]
    obtain ⟨y₁, hy₁_gt, hy₁_pos⟩ :=
      ((Filter.eventually_gt_atTop yStar).and
        (htend.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
    exact ⟨y₁, hy₁_gt, hy₁_pos⟩
  obtain ⟨y₁, hy₁_gt, hy₁_pos⟩ := hex
  by_contra hnot
  push Not at hnot
  have hlt : a2Real y < 0 := lt_of_le_of_ne hnot (hne y hy)
  have hsub : Set.uIcc y y₁ ⊆ Set.Ioi 0 := by
    intro x hx
    exact lt_trans yStar_pos (lt_of_lt_of_le (lt_min hy hy₁_gt) hx.1)
  have hmem : (0 : ℝ) ∈ Set.Icc (a2Real y) (a2Real y₁) := ⟨hlt.le, hy₁_pos.le⟩
  obtain ⟨c, hc_mem, hc_eq⟩ :=
    intermediate_value_uIcc (continuousOn_a2Real.mono hsub) (Set.Icc_subset_uIcc hmem)
  have hc_gt : yStar < c := lt_of_lt_of_le (lt_min hy hy₁_gt) hc_mem.1
  exact hne c hc_gt hc_eq

lemma sReal_sq_eq {y : ℝ} (hy : yStar < y) : sReal y ^ 2 = 1 - 1 / wReal y := by
  have ht27 : tReal y + 27 ≠ 0 := by linarith [tReal_lt_neg_27 hy]
  have ht0 : tReal y ≠ 0 := (tReal_neg (lt_trans yStar_pos hy)).ne
  unfold sReal wReal
  field_simp [ht27, ht0]
  ring

lemma hasDerivAt_a2Real_of_gt_yStar {y : ℝ} (hy : yStar < y) :
    HasDerivAt a2Real
      (-2 * Real.pi * (a2Real y * (e2_3Real y / 2 - a2Real y * (sReal y / 3 + 1 / 6)))) y := by
  have hy0 : 0 < y := lt_trans yStar_pos hy
  have h := hasDerivAt_re_of_mdiff mdifferentiable_a2Fun (g := a2Real)
    (fun {t} ht => by simp [a2Real, ht]) hy0
  refine h.congr_deriv ?_
  have hD := D_a2Fun (tauOfY y hy0)
  have h9 := tFn_nine_E4_scale3_sub_E4 (tauOfY y hy0)
  have ht27 : tReal y + 27 ≠ 0 := by linarith [tReal_lt_neg_27 hy]
  rw [tFn_tauOfY_eq_real hy0, a2Fun_tauOfY_eq hy0, E4_tauOfY_eq_real hy0,
    E4_scale3_tauOfY_eq_real hy0] at h9
  have h9R : (tReal y + 27) * (9 * E4_3Real y - E4Real y) = 8 * a2Real y ^ 2 * (tReal y - 27) := by
    have : (((tReal y + 27) * (9 * E4_3Real y - E4Real y) : ℝ) : ℂ) =
        (((8 * a2Real y ^ 2 * (tReal y - 27) : ℝ) : ℂ)) := by
      push_cast; exact h9
    exact_mod_cast this
  have hdiffE4 : E4Real y - 9 * E4_3Real y = -8 * a2Real y ^ 2 * sReal y := by
    unfold sReal
    field_simp [ht27]
    linarith
  rw [a2Fun_tauOfY_eq hy0, e2_3_tauOfY_eq hy0, E4_tauOfY_eq_real hy0,
    E4_scale3_tauOfY_eq_real hy0] at hD
  have hDval : Derivative.normalizedDerivOfComplex a2Fun (tauOfY y hy0) =
      ((a2Real y * (e2_3Real y / 2 - a2Real y * (sReal y / 3 + 1 / 6)) : ℝ) : ℂ) := by
    have hD1 : (24 : ℂ) * Derivative.normalizedDerivOfComplex a2Fun (tauOfY y hy0) =
        ((24 * (a2Real y * (e2_3Real y / 2 - a2Real y * (sReal y / 3 + 1 / 6))) : ℝ) : ℂ) := by
      rw [hD]
      have hdiffC : (E4Real y : ℂ) - 9 * (E4_3Real y : ℂ) =
          ((-8 * a2Real y ^ 2 * sReal y : ℝ) : ℂ) := by
        rw [← hdiffE4]; push_cast; ring
      push_cast at hdiffC ⊢
      linear_combination hdiffC
    push_cast at hD1 ⊢
    linear_combination hD1 / 24
  rw [hDval]
  norm_cast

lemma hasDerivAt_e2_3Real_of_gt_yStar {y : ℝ} (hy : yStar < y) :
    HasDerivAt e2_3Real
      (-2 * Real.pi * (e2_3Real y ^ 2 / 4 - a2Real y ^ 2 * (5 / 36 + sReal y / 9))) y := by
  have hy0 : 0 < y := lt_trans yStar_pos hy
  have hmd3 : MDiff (fun z => EisensteinSeries.E2 (mulThree z)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hE2 := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
    refine (hE2.comp ((differentiableOn_const 3).mul differentiableOn_id) fun z hz => ?_).congr
      fun z hz => ?_
    · simp only [Set.mem_ofPred_eq] at hz ⊢; simp; linarith
    · simp only [Set.mem_ofPred_eq] at hz
      have h3z : 0 < (3 * z).im := by simp; linarith
      change EisensteinSeries.E2 (mulThree (UpperHalfPlane.ofComplex z)) =
        EisensteinSeries.E2 (UpperHalfPlane.ofComplex (3 * z))
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos h3z]
      rfl
  have h := hasDerivAt_re_of_mdiff hmd3 (g := e2_3Real)
    (fun {t} ht => by simp [e2_3Real, ht]) hy0
  refine h.congr_deriv ?_
  rw [D_E2_scale3 (tauOfY y hy0), e2_3_tauOfY_eq hy0, E4_scale3_tauOfY_eq_real hy0]
  have ht27 : tReal y + 27 ≠ 0 := by linarith [tReal_lt_neg_27 hy]
  have h4 := tFn_E4_scale3_eq (tauOfY y hy0)
  rw [tFn_tauOfY_eq_real hy0, a2Fun_tauOfY_eq hy0, E4_scale3_tauOfY_eq_real hy0] at h4
  have h4R : (tReal y + 27) * E4_3Real y = (tReal y + 3) * a2Real y ^ 2 := by
    have : (((tReal y + 27) * E4_3Real y : ℝ) : ℂ) = (((tReal y + 3) * a2Real y ^ 2 : ℝ) : ℂ) := by
      push_cast; exact h4
    exact_mod_cast this
  have hE4_eq : E4_3Real y / 4 = a2Real y ^ 2 * (5 / 36 + sReal y / 9) := by
    have h5 : 5 / 36 + sReal y / 9 = (tReal y + 3) / (4 * (tReal y + 27)) := by
      unfold sReal; field_simp [ht27]; ring
    rw [h5]; field_simp [ht27]; linear_combination h4R
  have hC : ((e2_3Real y : ℂ) ^ 2 - (E4_3Real y : ℂ)) / 4 =
      ((e2_3Real y ^ 2 / 4 - a2Real y ^ 2 * (5 / 36 + sReal y / 9) : ℝ) : ℂ) := by
    have hE4C : (E4_3Real y : ℂ) / 4 = ((a2Real y ^ 2 * (5 / 36 + sReal y / 9) : ℝ) : ℂ) := by
      exact_mod_cast hE4_eq
    push_cast at hE4C ⊢
    linear_combination -hE4C
  rw [hC]
  norm_cast

lemma hasDerivAt_sReal_of_gt_yStar {y : ℝ} (hy : yStar < y) :
    HasDerivAt sReal (-2 * Real.pi * (-a2Real y / (2 * wReal y))) y := by
  have hy0 : 0 < y := lt_trans yStar_pos hy
  have ht27 : tReal y + 27 ≠ 0 := by linarith [tReal_lt_neg_27 hy]
  have ht0 : tReal y ≠ 0 := (tReal_neg hy0).ne
  have hdt := hasDerivAt_tReal hy0
  have h := (hdt.sub_const 27).div (hdt.add_const 27) ht27
  refine h.congr_deriv ?_
  unfold wReal
  field_simp [ht27, ht0]
  ring

lemma hasDerivAt_wReal_of_gt_yStar {y : ℝ} (hy : yStar < y) :
    HasDerivAt wReal (-2 * Real.pi * (-a2Real y * sReal y * wReal y)) y := by
  have hy0 : 0 < y := lt_trans yStar_pos hy
  have ht27 : tReal y + 27 ≠ 0 := by linarith [tReal_lt_neg_27 hy]
  have ht0 : tReal y ≠ 0 := (tReal_neg hy0).ne
  have hdt := hasDerivAt_tReal hy0
  have h := ((hdt.add_const 27).pow 2).div (hdt.const_mul 108) (mul_ne_zero (by norm_num) ht0)
  refine h.congr_deriv ?_
  unfold sReal wReal
  simp only [Pi.pow_apply]
  field_simp [ht27, ht0]
  ring

/-! ### Part 4: Exact CM evaluations at `tauA = (1 + i√11)/6` and `tauZero = 1/2 + i√11/6` -/

lemma yStar_lt_yZero : yStar < yZero := by
  unfold yStar yZero
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h11 : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hsq : (6 : ℝ) ^ 2 < (Real.sqrt 11 * (2 * Real.sqrt 3)) ^ 2 := by
    have : (Real.sqrt 11 * (2 * Real.sqrt 3)) ^ 2 = 4 * Real.sqrt 11 ^ 2 * Real.sqrt 3 ^ 2 := by ring
    rw [this, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have hpos : 0 < Real.sqrt 11 * (2 * Real.sqrt 3) := by positivity
  nlinarith

noncomputable def tauA : UpperHalfPlane :=
  ⟨(1 / 6 : ℂ) + Complex.I * ((Real.sqrt 11 / 6 : ℝ) : ℂ), by simp⟩

private def gammaA : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, -1], by decide⟩

private lemma gammaA_smul_mulThree_tauA :
    Matrix.SpecialLinearGroup.mapGL ℝ gammaA • mulThree tauA = tauA := by
  have h00 : gammaA 0 0 = 0 := rfl
  have h01 : gammaA 0 1 = -1 := rfl
  have h10 : gammaA 1 0 = 1 := rfl
  have h11 : gammaA 1 1 = -1 := rfl
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul]
  have hdet := mapGL_det gammaA
  have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ gammaA) (mulThree tauA : ℂ) = -1 := by
    simp only [UpperHalfPlane.num, mapGL_entry, h00, h01]; simp
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ gammaA) (mulThree tauA : ℂ) =
      (mulThree tauA : ℂ) - 1 := by
    rw [mapGL_denom, h10, h11]; simp [sub_eq_add_neg]
  rw [hnum, hden]
  unfold UpperHalfPlane.σ
  rw [hdet]
  simp only [zero_lt_one, ↓reduceIte, ContinuousAlgEquiv.refl_apply]
  have hne : (mulThree tauA : ℂ) - 1 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [coe_mulThree, tauA] at this
  rw [div_eq_iff hne]
  simp only [coe_mulThree, tauA]
  have hsq11 : ((Real.sqrt 11 : ℝ) : ℂ) ^ 2 = 11 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  push_cast; ring_nf
  rw [Complex.I_sq, hsq11]; ring

private lemma mulThree_tauZero_eq_T_smul_mulThree_tauA :
    mulThree (tauOfY yZero yZero_pos) =
      Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T • mulThree tauA := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul]
  have hdet := mapGL_det ModularGroup.T
  have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T)
      (mulThree tauA : ℂ) = (mulThree tauA : ℂ) + 1 := by
    simp only [UpperHalfPlane.num, mapGL_entry]; simp [ModularGroup.T]
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T)
      (mulThree tauA : ℂ) = 1 := by
    rw [mapGL_denom]; simp [ModularGroup.T]
  rw [hnum, hden, div_one]
  unfold UpperHalfPlane.σ
  rw [hdet]
  simp only [zero_lt_one, ↓reduceIte, ContinuousAlgEquiv.refl_apply, coe_mulThree, tauOfY, tauA, yZero]
  push_cast; ring

private lemma norm_prod_one_add_sub_one_le (a : ℕ → ℂ) (N : ℕ) :
    ‖(∏ n ∈ Finset.range N, (1 + a n)) - 1‖ ≤ Real.exp (∑ n ∈ Finset.range N, ‖a n‖) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    set P := ∏ n ∈ Finset.range N, (1 + a n)
    set s := ∑ n ∈ Finset.range N, ‖a n‖
    have hsplit : P * (1 + a N) - 1 = (P - 1) * (1 + a N) + a N := by ring
    have hnorm1 : ‖1 + a N‖ ≤ 1 + ‖a N‖ := by
      calc ‖1 + a N‖ ≤ ‖(1 : ℂ)‖ + ‖a N‖ := norm_add_le _ _
        _ = 1 + ‖a N‖ := by simp
    have hstep1 : ‖P * (1 + a N) - 1‖ ≤ ‖P - 1‖ * (1 + ‖a N‖) + ‖a N‖ := by
      rw [hsplit]
      calc ‖(P - 1) * (1 + a N) + a N‖
          ≤ ‖(P - 1) * (1 + a N)‖ + ‖a N‖ := norm_add_le _ _
        _ = ‖P - 1‖ * ‖1 + a N‖ + ‖a N‖ := by rw [norm_mul]
        _ ≤ ‖P - 1‖ * (1 + ‖a N‖) + ‖a N‖ := by
            gcongr
    have hstep2 : ‖P - 1‖ * (1 + ‖a N‖) + ‖a N‖ ≤ (Real.exp s - 1) * (1 + ‖a N‖) + ‖a N‖ := by
      gcongr
    have hexp : 1 + ‖a N‖ ≤ Real.exp ‖a N‖ := by
      linarith [Real.add_one_le_exp ‖a N‖]
    have hstep3 : (Real.exp s - 1) * (1 + ‖a N‖) + ‖a N‖ ≤ Real.exp s * Real.exp ‖a N‖ - 1 := by
      have : (Real.exp s - 1) * (1 + ‖a N‖) + ‖a N‖ = Real.exp s * (1 + ‖a N‖) - 1 := by ring
      rw [this]
      nlinarith [Real.exp_pos s]
    exact hstep1.trans (hstep2.trans hstep3)

private lemma norm_tprod_one_add_sub_one_le {a : ℕ → ℂ}
    (hm : Multipliable (fun n => 1 + a n)) (hs : Summable (fun n => ‖a n‖)) :
    ‖(∏' n : ℕ, (1 + a n)) - 1‖ ≤ Real.exp (∑' n : ℕ, ‖a n‖) - 1 := by
  have h1 : Filter.Tendsto (fun N => ‖(∏ n ∈ Finset.range N, (1 + a n)) - 1‖) Filter.atTop
      (nhds ‖(∏' n : ℕ, (1 + a n)) - 1‖) :=
    ((hm.hasProd.tendsto_prod_nat.sub tendsto_const_nhds).norm)
  have h2 : Filter.Tendsto (fun N => Real.exp (∑ n ∈ Finset.range N, ‖a n‖) - 1) Filter.atTop
      (nhds (Real.exp (∑' n : ℕ, ‖a n‖) - 1)) :=
    (Real.continuous_exp.tendsto _).comp hs.hasSum.tendsto_sum_nat |>.sub tendsto_const_nhds
  exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall (norm_prod_one_add_sub_one_le a))

private lemma norm_one_add_pow_sub_one_le (w : ℂ) (k : ℕ) :
    ‖(1 + w) ^ k - 1‖ ≤ (1 + ‖w‖) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have hsplit : (1 + w) ^ k * (1 + w) - 1 = ((1 + w) ^ k - 1) * (1 + w) + w := by ring
    rw [hsplit]
    have h1 : ‖1 + w‖ ≤ 1 + ‖w‖ := by
      calc ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ = 1 + ‖w‖ := by simp
    have hge : (1 : ℝ) ≤ (1 + ‖w‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg w])
    calc ‖((1 + w) ^ k - 1) * (1 + w) + w‖
        ≤ ‖((1 + w) ^ k - 1) * (1 + w)‖ + ‖w‖ := norm_add_le _ _
      _ = ‖(1 + w) ^ k - 1‖ * ‖1 + w‖ + ‖w‖ := by rw [norm_mul]
      _ ≤ ((1 + ‖w‖) ^ k - 1) * (1 + ‖w‖) + ‖w‖ := by
          have hnn : 0 ≤ (1 + ‖w‖) ^ k - 1 := by linarith
          gcongr
      _ = (1 + ‖w‖) ^ k * (1 + ‖w‖) - 1 := by ring

private lemma tFn_tauA_re_pos_im_neg : 0 < (tFn tauA).re ∧ (tFn tauA).im < 0 := by
  set qA : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (tauA : ℂ))
  set rA : ℝ := Real.exp (-Real.pi * Real.sqrt 11 / 3)
  have hqA_eq : qA = (rA : ℂ) * ((1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) := by
    have harg : 2 * ↑Real.pi * Complex.I * (tauA : ℂ) =
        ((-Real.pi * Real.sqrt 11 / 3 : ℝ) : ℂ) + ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      simp only [tauA]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [show qA = Complex.exp (2 * ↑Real.pi * Complex.I * (tauA : ℂ)) from rfl, harg,
      Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    dsimp only [rA]; push_cast; ring
  have hrA_pos : 0 < rA := Real.exp_pos _
  have hnorm_unit : ‖(1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : ((1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)).re = 1 / 2 := by simp
    have him : ((1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)).im = Real.sqrt 3 / 2 := by simp
    rw [hre, him]
    have : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [hsq]; norm_num
    rw [this, Real.sqrt_one]
  have hnorm_qA : ‖qA‖ = rA := by
    rw [hqA_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrA_pos.le, hnorm_unit, mul_one]
  have hrA_lt : rA < 1 / 32 := by
    have harg_gt : (3.47 : ℝ) < Real.pi * Real.sqrt 11 / 3 := by
      have hsq11 : (3.316 : ℝ) < Real.sqrt 11 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      nlinarith
    have hexp_gt : (32 : ℝ) < Real.exp 3.47 := by
      have hsplit : Real.exp (3.47 : ℝ) = Real.exp 1 ^ 3 * Real.exp 0.47 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      rw [hsplit]
      have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have he1_3 : (2.718 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      have he47 : (1 + 0.47 + 0.47 ^ 2 / 2 + 0.47 ^ 3 / 6 : ℝ) ≤ Real.exp 0.47 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.47) 4
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      nlinarith [show (32 : ℝ) < (2.718 : ℝ) ^ 3 * (1 + 0.47 + 0.47 ^ 2 / 2 + 0.47 ^ 3 / 6) by norm_num]
    have hlt : Real.exp 3.47 < Real.exp (Real.pi * Real.sqrt 11 / 3) := Real.exp_lt_exp.mpr harg_gt
    change Real.exp (-Real.pi * Real.sqrt 11 / 3) < 1 / 32
    rw [show -Real.pi * Real.sqrt 11 / 3 = -(Real.pi * Real.sqrt 11 / 3) by ring, Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hqnorm1 : ‖qA‖ < 1 := by rw [hnorm_qA]; linarith
  have hqnorm3 : ‖qA ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqnorm1 (by norm_num)
  set P1 : ℂ := ∏' n : ℕ, (1 - qA ^ (n + 1))
  set P3 : ℂ := ∏' n : ℕ, (1 - (qA ^ 3) ^ (n + 1))
  have hqt_eq : qA * tFn tauA = (P1 / P3) ^ 12 := by
    have hfactor : qA * (Function.Periodic.qParam 24 (tauA : ℂ) /
        Function.Periodic.qParam 24 (mulThree tauA : ℂ)) ^ 12 = 1 := by
      simp only [qA, Function.Periodic.qParam, coe_mulThree]
      rw [← Complex.exp_sub, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have harg : 2 * ↑Real.pi * Complex.I * (tauA : ℂ) +
          (12 : ℕ) * (2 * ↑Real.pi * Complex.I * (tauA : ℂ) / ((24 : ℝ) : ℂ) -
            2 * ↑Real.pi * Complex.I * (3 * (tauA : ℂ)) / ((24 : ℝ) : ℂ)) = 0 := by
        push_cast; ring
      rw [harg, Complex.exp_zero]
    have hP1 : (∏' n : ℕ, (1 - ModularForm.eta_q n (tauA : ℂ))) = P1 := by
      congr 1; funext n; rw [ModularForm.eta_q_eq_pow]
    have hP3 : (∏' n : ℕ, (1 - ModularForm.eta_q n (mulThree tauA : ℂ))) = P3 := by
      congr 1; funext n; rw [ModularForm.eta_q_eq_pow, coe_mulThree]
      have hq3 : Complex.exp (2 * ↑Real.pi * Complex.I * (3 * (tauA : ℂ))) = qA ^ 3 := by
        rw [show qA = Complex.exp (2 * ↑Real.pi * Complex.I * (tauA : ℂ)) from rfl,
          ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hq3]
    rw [tFn, ModularForm.eta, ModularForm.eta, mul_div_mul_comm, mul_pow, hP1, hP3, ← mul_assoc,
      hfactor, one_mul]
  have hexp_inv : ∀ x : ℝ, 0 ≤ x → x < 1 → Real.exp x - 1 ≤ x / (1 - x) := by
    intro x hx0 hx1
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    rw [Real.exp_neg] at h1
    have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [← inv_inv (Real.exp x)]
      exact inv_anti₀ (by linarith) h1
    have h3 : (1 - x)⁻¹ - 1 = x / (1 - x) := by
      have hne : 1 - x ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  have hP1_bound : ‖P1 - 1‖ ≤ 1 / 30 := by
    have hm1 : Multipliable (fun n : ℕ => 1 + (-qA ^ (n + 1))) := by
      simpa [sub_eq_add_neg] using ModularForm.multipliable_one_sub_pow hqnorm1
    have hs1 : Summable (fun n : ℕ => ‖-qA ^ (n + 1)‖) := by
      have h := (summable_geometric_of_lt_one (norm_nonneg qA) hqnorm1).mul_left ‖qA‖
      refine h.congr fun n => ?_
      rw [norm_neg, norm_pow, pow_succ']
    have hsum1 : ∑' n : ℕ, ‖-qA ^ (n + 1)‖ ≤ 1 / 31 := by
      have heq : (∑' n : ℕ, ‖-qA ^ (n + 1)‖) = rA * (1 - rA)⁻¹ := by
        have h1 : (fun n : ℕ => ‖-qA ^ (n + 1)‖) = fun n => rA * rA ^ n := by
          funext n; rw [norm_neg, norm_pow, hnorm_qA, pow_succ']
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hrA_pos.le (by linarith)]
      rw [heq]
      have hne : 0 < 1 - rA := by linarith
      rw [mul_inv_le_iff₀ hne]
      linarith
    have hle := norm_tprod_one_add_sub_one_le hm1 hs1
    have hP1_eq : (∏' n : ℕ, (1 + -qA ^ (n + 1))) = P1 := rfl
    rw [hP1_eq] at hle
    have hle2 : ‖P1 - 1‖ ≤ Real.exp (1 / 31) - 1 :=
      hle.trans (sub_le_sub_right (Real.exp_le_exp.mpr hsum1) 1)
    have hle3 := hexp_inv (1 / 31 : ℝ) (by norm_num) (by norm_num)
    linarith [show (1 / 31 : ℝ) / (1 - 1 / 31) = 1 / 30 by norm_num]
  have hP3_bound : ‖P3 - 1‖ ≤ 1 / 30000 := by
    have hm3 : Multipliable (fun n : ℕ => 1 + -(qA ^ 3) ^ (n + 1)) := by
      simpa [sub_eq_add_neg] using ModularForm.multipliable_one_sub_pow hqnorm3
    have hs3 : Summable (fun n : ℕ => ‖-(qA ^ 3) ^ (n + 1)‖) := by
      have h := (summable_geometric_of_lt_one (norm_nonneg (qA ^ 3)) hqnorm3).mul_left ‖qA ^ 3‖
      refine h.congr fun n => ?_
      rw [norm_neg, norm_pow (qA ^ 3) (n + 1), pow_succ' ‖qA ^ 3‖ n]
    have hr3_lt : rA ^ 3 < 1 / 32768 := by
      have : rA ^ 3 < (1 / 32 : ℝ) ^ 3 := pow_lt_pow_left₀ hrA_lt hrA_pos.le (by norm_num)
      linarith [show (1 / 32 : ℝ) ^ 3 = 1 / 32768 by norm_num]
    have hsum3 : ∑' n : ℕ, ‖-(qA ^ 3) ^ (n + 1)‖ ≤ 1 / 32000 := by
      have heq : (∑' n : ℕ, ‖-(qA ^ 3) ^ (n + 1)‖) = rA ^ 3 * (1 - rA ^ 3)⁻¹ := by
        have h1 : (fun n : ℕ => ‖-(qA ^ 3) ^ (n + 1)‖) = fun n => rA ^ 3 * (rA ^ 3) ^ n := by
          funext n; rw [norm_neg, norm_pow, norm_pow, hnorm_qA, pow_succ']
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
      rw [heq]
      rw [mul_inv_le_iff₀ (by linarith)]
      linarith
    have hle := norm_tprod_one_add_sub_one_le hm3 hs3
    have hP3_eq : (∏' n : ℕ, (1 + -(qA ^ 3) ^ (n + 1))) = P3 := rfl
    rw [hP3_eq] at hle
    have hle2 : ‖P3 - 1‖ ≤ Real.exp (1 / 32000) - 1 :=
      hle.trans (sub_le_sub_right (Real.exp_le_exp.mpr hsum3) 1)
    have hle3 := hexp_inv (1 / 32000 : ℝ) (by norm_num) (by norm_num)
    linarith [show (1 / 32000 : ℝ) / (1 - 1 / 32000) ≤ 1 / 30000 by norm_num]
  have hP3_ge : (29999 / 30000 : ℝ) ≤ ‖P3‖ := by
    have := norm_sub_norm_le (1 : ℂ) P3
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hP3_ne : P3 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hP3_ge; linarith
  have hratio_le : ‖P1 / P3 - 1‖ ≤ 34 / 1000 := by
    have hsub : P1 / P3 - 1 = ((P1 - 1) - (P3 - 1)) / P3 := by field_simp [hP3_ne]; ring
    rw [hsub, norm_div]
    have hnum : ‖(P1 - 1) - (P3 - 1)‖ ≤ 1 / 30 + 1 / 30000 :=
      (norm_sub_le _ _).trans (by linarith)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hdelta_lt : ‖qA * tFn tauA - 1‖ < 1 / 2 := by
    rw [hqt_eq]
    set w := P1 / P3 - 1
    have h1w : P1 / P3 = 1 + w := by ring
    rw [h1w]
    have h1 := norm_one_add_pow_sub_one_le w 12
    have h2 : (1 + ‖w‖) ^ 12 ≤ (1 + 34 / 1000 : ℝ) ^ 12 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 12
    have h3 : (1 + 34 / 1000 : ℝ) ^ 12 - 1 < 1 / 2 := by norm_num
    linarith
  set δ : ℂ := qA * tFn tauA - 1
  set uConj : ℂ := (1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  have hu_mul : ((1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) * uConj = 1 := by
    dsimp only [uConj]
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    push_cast; ring_nf; rw [Complex.I_sq, hsq3]; norm_num
  have hnorm_uConj : ‖uConj‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hre : uConj.re = 1 / 2 := by simp [uConj]
    have him : uConj.im = -(Real.sqrt 3 / 2) := by simp [uConj]
    rw [hre, him]
    have : (1 / 2 : ℝ) ^ 2 + (-(Real.sqrt 3 / 2)) ^ 2 = 1 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [hsq]; norm_num
    rw [this, Real.sqrt_one]
  have hrt : (rA : ℂ) * tFn tauA = uConj + uConj * δ := by
    have h1 : qA * tFn tauA = 1 + δ := by dsimp only [δ]; ring
    calc (rA : ℂ) * tFn tauA
        = (rA : ℂ) * tFn tauA * (((1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) * uConj) := by
            rw [hu_mul, mul_one]
      _ = (qA * tFn tauA) * uConj := by rw [hqA_eq]; ring
      _ = (1 + δ) * uConj := by rw [h1]
      _ = uConj + uConj * δ := by ring
  have hre_rt : rA * (tFn tauA).re = 1 / 2 + (uConj * δ).re := by
    have := congrArg Complex.re hrt
    simpa [uConj] using this
  have him_rt : rA * (tFn tauA).im = -(Real.sqrt 3 / 2) + (uConj * δ).im := by
    have := congrArg Complex.im hrt
    simpa [uConj] using this
  have hbound_re : |(uConj * δ).re| < 1 / 2 := by
    calc |(uConj * δ).re| ≤ ‖uConj * δ‖ := Complex.abs_re_le_norm _
      _ = ‖uConj‖ * ‖δ‖ := norm_mul _ _
      _ = ‖δ‖ := by rw [hnorm_uConj, one_mul]
      _ < 1 / 2 := hdelta_lt
  have hbound_im : |(uConj * δ).im| < 1 / 2 := by
    calc |(uConj * δ).im| ≤ ‖uConj * δ‖ := Complex.abs_im_le_norm _
      _ = ‖uConj‖ * ‖δ‖ := norm_mul _ _
      _ = ‖δ‖ := by rw [hnorm_uConj, one_mul]
      _ < 1 / 2 := hdelta_lt
  have hsq3_gt : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hre_pos : 0 < rA * (tFn tauA).re := by
    have := neg_abs_le (uConj * δ).re; linarith
  have him_neg : rA * (tFn tauA).im < 0 := by
    have := le_abs_self (uConj * δ).im; linarith
  exact ⟨pos_of_mul_pos_right hre_pos hrA_pos.le, neg_of_mul_neg_right him_neg hrA_pos.le⟩

lemma tFn_tauA_eq : tFn tauA = 5 - 8 * Complex.I * ((Real.sqrt 11 : ℝ) : ℂ) := by
  have hE4_slash := congrFun (ModularForm.E₄.slash_action_eq' _ ⟨gammaA, rfl⟩) (mulThree tauA)
  have hD_slash := congrFun
    ((ModularFormClass.modularForm CuspForm.discriminant).slash_action_eq' _ ⟨gammaA, rfl⟩)
    (mulThree tauA)
  rw [slash_mapGL_apply, gammaA_smul_mulThree_tauA, mapGL_denom] at hE4_slash hD_slash
  set d : ℂ := ((gammaA 1 0 : ℂ) * (mulThree tauA : ℂ) + (gammaA 1 1 : ℂ))
  have hd_ne : d ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp [d, gammaA, coe_mulThree, tauA] at this
  have hE4_rel : ModularForm.E₄ tauA = d ^ 4 * ModularForm.E₄ (mulThree tauA) := by
    rw [zpow_neg, zpow_ofNat] at hE4_slash
    change ModularForm.E₄ tauA * (d ^ 4)⁻¹ = ModularForm.E₄ (mulThree tauA) at hE4_slash
    calc ModularForm.E₄ tauA
        = ModularForm.E₄ tauA * (d ^ 4)⁻¹ * d ^ 4 := by field_simp [hd_ne]
      _ = ModularForm.E₄ (mulThree tauA) * d ^ 4 := by rw [hE4_slash]
      _ = d ^ 4 * ModularForm.E₄ (mulThree tauA) := by ring
  have hD_rel : ModularForm.discriminant tauA = d ^ 12 * ModularForm.discriminant (mulThree tauA) := by
    rw [zpow_neg, zpow_ofNat] at hD_slash
    have hD_slash' : ModularForm.discriminant tauA * (d ^ 12)⁻¹ =
        ModularForm.discriminant (mulThree tauA) := hD_slash
    calc ModularForm.discriminant tauA
        = ModularForm.discriminant tauA * (d ^ 12)⁻¹ * d ^ 12 := by field_simp [hd_ne]
      _ = ModularForm.discriminant (mulThree tauA) * d ^ 12 := by rw [hD_slash']
      _ = d ^ 12 * ModularForm.discriminant (mulThree tauA) := by ring
  have hj_eq : ModularForm.E₄ tauA ^ 3 * ModularForm.discriminant (mulThree tauA) =
      ModularForm.E₄ (mulThree tauA) ^ 3 * ModularForm.discriminant tauA := by
    rw [hE4_rel, hD_rel]; ring
  have hj1 := tFn_j_eq tauA
  have hj3 := tFn_j_scale3_eq tauA
  set t := tFn tauA
  have hpoly_mul : (t + 27) * (t ^ 2 * (t + 3) ^ 3 - (t + 243) ^ 3) *
      (ModularForm.discriminant tauA * ModularForm.discriminant (mulThree tauA)) = 0 := by
    linear_combination
      t ^ 2 * ModularForm.discriminant tauA * (-hj3) +
      ModularForm.discriminant (mulThree tauA) * hj1 +
      t ^ 3 * (-hj_eq)
  have hDD_ne : ModularForm.discriminant tauA * ModularForm.discriminant (mulThree tauA) ≠ 0 :=
    mul_ne_zero (ModularForm.discriminant_ne_zero tauA)
      (ModularForm.discriminant_ne_zero (mulThree tauA))
  have hpoly0 : (t + 27) * (t ^ 2 * (t + 3) ^ 3 - (t + 243) ^ 3) = 0 :=
    (mul_eq_zero.mp hpoly_mul).resolve_right hDD_ne
  have hfac : (t + 27) * (t - 27) * (t ^ 2 - 10 * t + 729) * (t ^ 2 + 46 * t + 729) = 0 := by
    linear_combination hpoly0
  obtain ⟨hre_pos, him_neg⟩ := tFn_tauA_re_pos_im_neg
  have h1_ne : t + 27 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have h2_ne : t - 27 ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this; linarith
  have h4_ne : t ^ 2 + 46 * t + 729 ≠ 0 := by
    intro h0
    have hsim : (2 * t.re + 46) * t.im = 0 := by
      have : (t * t + 46 * t + 729).im = (2 * t.re + 46) * t.im := by
        simp [Complex.mul_im]; ring
      rw [← this]; exact congrArg Complex.im (by simpa [sq] using h0)
    nlinarith
  have h3_eq : t ^ 2 - 10 * t + 729 = 0 := by
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact absurd h1 h1_ne
        · exact absurd h2 h2_ne
      · exact h3
    · exact absurd h4 h4_ne
  have hsq11 : ((Real.sqrt 11 : ℝ) : ℂ) ^ 2 = 11 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hquad : (t - (5 - 8 * Complex.I * ((Real.sqrt 11 : ℝ) : ℂ))) *
      (t - (5 + 8 * Complex.I * ((Real.sqrt 11 : ℝ) : ℂ))) = 0 := by
    calc (t - (5 - 8 * Complex.I * ((Real.sqrt 11 : ℝ) : ℂ))) *
          (t - (5 + 8 * Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)))
        = t ^ 2 - 10 * t + 25 - 64 * Complex.I ^ 2 * ((Real.sqrt 11 : ℝ) : ℂ) ^ 2 := by ring
      _ = t ^ 2 - 10 * t + 729 := by rw [Complex.I_sq, hsq11]; ring
      _ = 0 := h3_eq
  rcases mul_eq_zero.mp hquad with hminus | hplus
  · linear_combination hminus
  · exfalso
    have him := congrArg Complex.im hplus
    simp at him
    have h11 : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
    linarith

lemma E4_cube_mulThree_tauA :
    ModularForm.E₄ (mulThree tauA) ^ 3 = -32768 * ModularForm.discriminant (mulThree tauA) := by
  have hj := tFn_j_scale3_eq tauA
  have ht := tFn_tauA_eq
  have hsq11 : ((Real.sqrt 11 : ℝ) : ℂ) ^ 2 = 11 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hpoly : (tFn tauA + 27) * (tFn tauA + 3) ^ 3 = -32768 * tFn tauA := by
    rw [ht]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3]; simp
    have h11_3 : ((Real.sqrt 11 : ℝ) : ℂ) ^ 3 = 11 * ((Real.sqrt 11 : ℝ) : ℂ) := by
      rw [pow_succ, hsq11]
    have h11_4 : ((Real.sqrt 11 : ℝ) : ℂ) ^ 4 = 121 := by
      calc ((Real.sqrt 11 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 11 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
        _ = 121 := by rw [hsq11]; norm_num
    ring_nf
    rw [hI4, hI3, Complex.I_sq, h11_4, h11_3, hsq11]; ring
  rw [hpoly] at hj
  have hmul : tFn tauA * (ModularForm.E₄ (mulThree tauA) ^ 3 +
      32768 * ModularForm.discriminant (mulThree tauA)) = 0 := by
    linear_combination hj
  have h0 := (mul_eq_zero.mp hmul).resolve_left (tFn_ne_zero tauA)
  linear_combination h0

lemma E4_mulThree_tauZero_eq_tauA :
    ModularForm.E₄ (mulThree (tauOfY yZero yZero_pos)) = ModularForm.E₄ (mulThree tauA) := by
  rw [mulThree_tauZero_eq_T_smul_mulThree_tauA]
  have hT := congrFun (ModularForm.E₄.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩) (mulThree tauA)
  rw [slash_mapGL_apply, mapGL_denom] at hT
  simpa [ModularGroup.T] using hT

lemma E6_mulThree_tauZero_eq_tauA :
    ModularForm.E₆ (mulThree (tauOfY yZero yZero_pos)) = ModularForm.E₆ (mulThree tauA) := by
  rw [mulThree_tauZero_eq_T_smul_mulThree_tauA]
  have hT := congrFun (ModularForm.E₆.slash_action_eq' _ ⟨ModularGroup.T, rfl⟩) (mulThree tauA)
  rw [slash_mapGL_apply, mapGL_denom] at hT
  simpa [ModularGroup.T] using hT

lemma discriminant_mulThree_tauZero_eq_tauA :
    ModularForm.discriminant (mulThree (tauOfY yZero yZero_pos)) =
      ModularForm.discriminant (mulThree tauA) := by
  rw [mulThree_tauZero_eq_T_smul_mulThree_tauA]
  have hT := congrFun
    ((ModularFormClass.modularForm CuspForm.discriminant).slash_action_eq' _ ⟨ModularGroup.T, rfl⟩)
    (mulThree tauA)
  rw [slash_mapGL_apply, mapGL_denom] at hT
  simpa [ModularGroup.T] using hT

lemma tReal_yZero_eq : tReal yZero = -23 - 4 * Real.sqrt 33 := by
  have hj := tFn_j_scale3_eq (tauOfY yZero yZero_pos)
  rw [E4_mulThree_tauZero_eq_tauA, discriminant_mulThree_tauZero_eq_tauA,
    E4_cube_mulThree_tauA, tFn_tauOfY_eq_real yZero_pos] at hj
  have hmul : (((tReal yZero + 27) * (tReal yZero + 3) ^ 3 + 32768 * tReal yZero : ℝ) : ℂ) *
      ModularForm.discriminant (mulThree tauA) = 0 := by
    push_cast; linear_combination -hj
  have hpolyC : (((tReal yZero + 27) * (tReal yZero + 3) ^ 3 + 32768 * tReal yZero : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right (ModularForm.discriminant_ne_zero (mulThree tauA))
  have hpoly : (tReal yZero + 27) * (tReal yZero + 3) ^ 3 + 32768 * tReal yZero = 0 := by
    exact_mod_cast hpolyC
  have hfac : (tReal yZero ^ 2 - 10 * tReal yZero + 729) *
      (tReal yZero ^ 2 + 46 * tReal yZero + 1) = 0 := by
    linear_combination hpoly
  have hpos1 : 0 < tReal yZero ^ 2 - 10 * tReal yZero + 729 := by
    nlinarith [sq_nonneg (tReal yZero - 5)]
  have hquad : tReal yZero ^ 2 + 46 * tReal yZero + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hpos1.ne'
  have hsq33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hfac2 : (tReal yZero - (-23 - 4 * Real.sqrt 33)) *
      (tReal yZero - (-23 + 4 * Real.sqrt 33)) = 0 := by
    calc (tReal yZero - (-23 - 4 * Real.sqrt 33)) * (tReal yZero - (-23 + 4 * Real.sqrt 33))
        = tReal yZero ^ 2 + 46 * tReal yZero + 529 - 16 * Real.sqrt 33 ^ 2 := by ring
      _ = tReal yZero ^ 2 + 46 * tReal yZero + 1 := by rw [hsq33]; ring
      _ = 0 := hquad
  rcases mul_eq_zero.mp hfac2 with hminus | hplus
  · linarith
  · exfalso
    have hlt : tReal yZero < -27 := tReal_lt_neg_27 yStar_lt_yZero
    have h33 : 0 < Real.sqrt 33 := Real.sqrt_pos.mpr (by norm_num)
    linarith

lemma wReal_yZero_eq : 108 * wReal yZero = 32 * (91 * Real.sqrt 33 - 523) := by
  unfold wReal
  rw [tReal_yZero_eq]
  have hne : (-23 - 4 * Real.sqrt 33 : ℝ) ≠ 0 := by
    have : 0 < Real.sqrt 33 := Real.sqrt_pos.mpr (by norm_num); linarith
  have hsq33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  field_simp [hne]
  ring_nf; rw [hsq33]; ring

lemma sReal_yZero_eq : sReal yZero = (91 + 27 * Real.sqrt 33) / 64 := by
  unfold sReal
  rw [tReal_yZero_eq]
  have hne : (-23 - 4 * Real.sqrt 33 + 27 : ℝ) ≠ 0 := by
    have : (5 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hsq33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  field_simp [hne]
  ring_nf; rw [hsq33]; ring

/-- Non-holomorphic weight-2 Eisenstein series `E₂*(z) = E₂(z) - 3 / (π Im z)`. -/
noncomputable def E2Star (z : UpperHalfPlane) : ℂ :=
  EisensteinSeries.E2 z - 3 / ((Real.pi : ℂ) * (z.im : ℂ))

lemma a2Fun_eq_E2Star (τ : UpperHalfPlane) :
    a2Fun τ = (3 * E2Star (mulThree τ) - E2Star τ) / 2 := by
  unfold a2Fun E2Star
  have him : (mulThree τ).im = 3 * τ.im := by simp [mulThree]
  rw [him]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hτ : (τ.im : ℂ) ≠ 0 := by exact_mod_cast τ.im_pos.ne'
  push_cast
  field_simp [hpi, hτ]
  ring

lemma E2Star_T_smul (z : UpperHalfPlane) :
    E2Star (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T • z) = E2Star z := by
  have hE2 := congrFun (EisensteinSeries.E2_slash_action ModularGroup.T) z
  rw [EisensteinSeries.D2_T, smul_zero, sub_zero, slash_SL2Z_apply, mapGL_denom] at hE2
  have hE2' : EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T • z) =
      EisensteinSeries.E2 z := by
    simpa [ModularGroup.T] using hE2
  have him : (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T • z).im = z.im := by
    have hcoe : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T • z : UpperHalfPlane) : ℂ) =
        (z : ℂ) + 1 := by
      rw [UpperHalfPlane.coe_smul]
      have hdet := mapGL_det ModularGroup.T
      have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) (z : ℂ) =
          (z : ℂ) + 1 := by
        simp only [UpperHalfPlane.num, mapGL_entry]; simp [ModularGroup.T]
      have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) (z : ℂ) = 1 := by
        rw [mapGL_denom]; simp [ModularGroup.T]
      rw [hnum, hden, div_one]; unfold UpperHalfPlane.σ; rw [hdet]
      simp
    have := congrArg Complex.im hcoe
    simpa using this
  simp only [E2Star, hE2', him]

lemma E2Star_S_smul (z : UpperHalfPlane) :
    E2Star (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) = (z : ℂ) ^ 2 * E2Star z := by
  have hE2 := congrFun (EisensteinSeries.E2_slash_action ModularGroup.S) z
  rw [slash_SL2Z_apply, mapGL_denom] at hE2
  have hz_ne : (z : ℂ) ≠ 0 := UpperHalfPlane.ne_zero z
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have him_ne : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_pos.ne'
  have hconst : (1 : ℂ) / (2 * riemannZeta 2) * (2 * ↑Real.pi * Complex.I) =
      6 * Complex.I / ↑Real.pi := by
    rw [riemannZeta_two]; field_simp [hpi]
  have hD2S : (1 : ℂ) / (2 * riemannZeta 2) * EisensteinSeries.D2 ModularGroup.S z =
      6 * Complex.I / (↑Real.pi * (z : ℂ)) := by
    rw [EisensteinSeries.D2_S z, ← mul_div_assoc, hconst]; ring
  have hE2_S : EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) =
      (z : ℂ) ^ 2 * EisensteinSeries.E2 z - 6 * Complex.I * (z : ℂ) / ↑Real.pi := by
    have h10 : ModularGroup.S 1 0 = 1 := rfl
    have h11 : ModularGroup.S 1 1 = 0 := rfl
    rw [h10, h11, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hD2S] at hE2
    have h1 : EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) *
        ((z : ℂ) ^ 2)⁻¹ = EisensteinSeries.E2 z - 6 * Complex.I / (↑Real.pi * (z : ℂ)) := by
      simpa [zpow_neg, zpow_ofNat] using hE2
    calc EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z)
        = (EisensteinSeries.E2 (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z) *
            ((z : ℂ) ^ 2)⁻¹) * (z : ℂ) ^ 2 := by field_simp [hz_ne]
      _ = (EisensteinSeries.E2 z - 6 * Complex.I / (↑Real.pi * (z : ℂ))) * (z : ℂ) ^ 2 := by rw [h1]
      _ = (z : ℂ) ^ 2 * EisensteinSeries.E2 z - 6 * Complex.I * (z : ℂ) / ↑Real.pi := by
          field_simp [hpi, hz_ne]
  have hSz : ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z : UpperHalfPlane) : ℂ) =
      -(z : ℂ)⁻¹ := by
    rw [UpperHalfPlane.coe_smul]
    have hdet := mapGL_det ModularGroup.S
    have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) (z : ℂ) = -1 := by
      simp only [UpperHalfPlane.num, mapGL_entry]; simp [ModularGroup.S]
    have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) (z : ℂ) =
        (z : ℂ) := by
      rw [mapGL_denom]; simp [ModularGroup.S]
    rw [hnum, hden]; unfold UpperHalfPlane.σ; rw [hdet]
    simp [div_eq_mul_inv]
  have him_S : (((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z).im : ℝ) : ℂ) =
      (z.im : ℂ) / ((z : ℂ) * starRingEnd ℂ (z : ℂ)) := by
    have himR : (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • z).im =
        z.im / Complex.normSq (z : ℂ) := by
      have := congrArg Complex.im hSz
      simpa [Complex.inv_im, Complex.normSq_apply, neg_div] using this
    rw [himR]
    have hns : ((Complex.normSq (z : ℂ) : ℝ) : ℂ) = (z : ℂ) * starRingEnd ℂ (z : ℂ) := by
      rw [Complex.mul_conj]
    push_cast
    rw [hns]
  have hconj : (z : ℂ) - starRingEnd ℂ (z : ℂ) = 2 * Complex.I * (z.im : ℂ) := by
    rw [Complex.sub_conj]; change ((2 * z.im : ℝ) : ℂ) * Complex.I = _; push_cast; ring
  have hconj_ne : starRingEnd ℂ (z : ℂ) ≠ 0 := by
    intro h0; exact hz_ne (by simpa using congrArg (starRingEnd ℂ) h0)
  unfold E2Star
  rw [hE2_S, him_S]
  have hsub_term : 3 / ((Real.pi : ℂ) * ((z.im : ℂ) / ((z : ℂ) * starRingEnd ℂ (z : ℂ)))) =
      (z : ℂ) ^ 2 * (3 / ((Real.pi : ℂ) * (z.im : ℂ))) - 6 * Complex.I * (z : ℂ) / (Real.pi : ℂ) := by
    have h1 : 3 / ((Real.pi : ℂ) * ((z.im : ℂ) / ((z : ℂ) * starRingEnd ℂ (z : ℂ)))) =
        3 * (z : ℂ) * starRingEnd ℂ (z : ℂ) / ((Real.pi : ℂ) * (z.im : ℂ)) := by
      field_simp [hpi, him_ne, hz_ne, hconj_ne]
    rw [h1]
    field_simp [hpi, him_ne]
    linear_combination -3 * hconj
  rw [hsub_term]
  ring

private lemma linear_a2_rel {t0 tA a0 aA E4 E6 : ℂ}
    (hE4_0 : (t0 + 27) * E4 = (t0 + 3) * a0 ^ 2)
    (hE4_A : (tA + 27) * E4 = (tA + 3) * aA ^ 2)
    (hE6_0 : (t0 + 27) ^ 2 * E6 = (t0 ^ 2 + 18 * t0 - 27) * a0 ^ 3)
    (hE6_A : (tA + 27) ^ 2 * E6 = (tA ^ 2 + 18 * tA - 27) * aA ^ 3) :
    (a0 ^ 2 * aA ^ 2 * (t0 + 27) * (tA + 27)) *
      (a0 * (t0 ^ 2 + 18 * t0 - 27) * (tA + 27) * (tA + 3) -
        aA * (tA ^ 2 + 18 * tA - 27) * (t0 + 27) * (t0 + 3)) = 0 := by
  have hrel4 : (t0 + 27) * (tA + 3) * aA ^ 2 = (tA + 27) * (t0 + 3) * a0 ^ 2 := by
    linear_combination (tA + 27) * hE4_0 - (t0 + 27) * hE4_A
  have hrel6 : (t0 + 27) ^ 2 * (tA ^ 2 + 18 * tA - 27) * aA ^ 3 =
      (tA + 27) ^ 2 * (t0 ^ 2 + 18 * t0 - 27) * a0 ^ 3 := by
    linear_combination (tA + 27) ^ 2 * hE6_0 - (t0 + 27) ^ 2 * hE6_A
  linear_combination
    -aA ^ 2 * (t0 + 27) * (tA + 3) * hrel6 +
    (t0 + 27) ^ 2 * (tA ^ 2 + 18 * tA - 27) * aA ^ 3 * hrel4

lemma E2Star_div_a2_tauZero :
    E2Star (mulThree (tauOfY yZero yZero_pos)) / a2Fun (tauOfY yZero yZero_pos) =
      (((11 + 3 * Real.sqrt 33) / 44 : ℝ) : ℂ) := by
  let wA : UpperHalfPlane := ⟨(-1 / 2 : ℂ) + Complex.I * ((Real.sqrt 11 / 2 : ℝ) : ℂ), by simp⟩
  have hTwA : Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T • wA = mulThree tauA := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul]
    have hdet := mapGL_det ModularGroup.T
    have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) (wA : ℂ) =
        (wA : ℂ) + 1 := by
      simp only [UpperHalfPlane.num, mapGL_entry]; simp [ModularGroup.T]
    have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) (wA : ℂ) = 1 := by
      rw [mapGL_denom]; simp [ModularGroup.T]
    rw [hnum, hden, div_one]; unfold UpperHalfPlane.σ; rw [hdet]
    simp only [zero_lt_one, ↓reduceIte, ContinuousAlgEquiv.refl_apply, wA, coe_mulThree, tauA]
    push_cast; ring
  have hSwA : Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • wA = tauA := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul]
    have hdet := mapGL_det ModularGroup.S
    have hnum : UpperHalfPlane.num (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) (wA : ℂ) = -1 := by
      simp only [UpperHalfPlane.num, mapGL_entry]; simp [ModularGroup.S]
    have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) (wA : ℂ) =
        (wA : ℂ) := by
      rw [mapGL_denom]; simp [ModularGroup.S]
    rw [hnum, hden]; unfold UpperHalfPlane.σ; rw [hdet]
    simp only [zero_lt_one, ↓reduceIte, ContinuousAlgEquiv.refl_apply]
    have hne : (wA : ℂ) ≠ 0 := UpperHalfPlane.ne_zero wA
    rw [div_eq_iff hne]
    simp only [wA, tauA]
    have hsq11 : ((Real.sqrt 11 : ℝ) : ℂ) ^ 2 = 11 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    push_cast; ring_nf; rw [Complex.I_sq, hsq11]; ring
  have hE2S_wA : E2Star wA = E2Star (mulThree tauA) := by
    rw [← hTwA, E2Star_T_smul]
  have hE2S_tauA : E2Star tauA = (wA : ℂ) ^ 2 * E2Star (mulThree tauA) := by
    calc E2Star tauA
        = E2Star (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • wA) := by rw [hSwA]
      _ = (wA : ℂ) ^ 2 * E2Star wA := E2Star_S_smul wA
      _ = (wA : ℂ) ^ 2 * E2Star (mulThree tauA) := by rw [hE2S_wA]
  have hwA_sq : (wA : ℂ) ^ 2 = (-5 - Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 2 := by
    simp only [wA]
    have hsq11 : ((Real.sqrt 11 : ℝ) : ℂ) ^ 2 = 11 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    push_cast; ring_nf; rw [Complex.I_sq, hsq11]; ring
  have ha2_tauA : a2Fun tauA =
      ((11 + Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) / 4) * E2Star (mulThree tauA) := by
    rw [a2Fun_eq_E2Star tauA, hE2S_tauA, hwA_sq]; ring
  have hE2S_tauZero : E2Star (mulThree (tauOfY yZero yZero_pos)) = E2Star (mulThree tauA) := by
    rw [mulThree_tauZero_eq_T_smul_mulThree_tauA, E2Star_T_smul]
  have hE4_0 := tFn_E4_scale3_eq (tauOfY yZero yZero_pos)
  rw [E4_mulThree_tauZero_eq_tauA] at hE4_0
  have hE4_A := tFn_E4_scale3_eq tauA
  have hE6_0 := tFn_E6_scale3_eq (tauOfY yZero yZero_pos)
  rw [E6_mulThree_tauZero_eq_tauA] at hE6_0
  have hE6_A := tFn_E6_scale3_eq tauA
  set τ0 := tauOfY yZero yZero_pos
  set a0 := a2Fun τ0
  set aA := a2Fun tauA
  set t0 := tFn τ0
  set tA := tFn tauA
  have hlin_mul := linear_a2_rel hE4_0 hE4_A hE6_0 hE6_A
  have ha0_ne : a0 ≠ 0 := by
    dsimp only [a0]; rw [a2Fun_tauOfY_eq yZero_pos]
    exact_mod_cast (a2Real_pos yStar_lt_yZero).ne'
  have haA_ne : aA ≠ 0 := by
    intro h0
    have hE4_0' : (tA + 27) * ModularForm.E₄ (mulThree tauA) = 0 := by
      simpa [aA, h0] using hE4_A
    have htA27 : tA + 27 ≠ 0 := by
      dsimp only [tA]; rw [tFn_tauA_eq]
      intro hz; have := congrArg Complex.re hz; simp at this; norm_num at this
    have hE4_zero := (mul_eq_zero.mp hE4_0').resolve_left htA27
    have hc := E4_cube_mulThree_tauA
    rw [hE4_zero] at hc
    have hD0 : ModularForm.discriminant (mulThree tauA) = 0 := by
      linear_combination hc / 32768
    exact ModularForm.discriminant_ne_zero (mulThree tauA) hD0
  have ht0_eq : t0 = ((-23 - 4 * Real.sqrt 33 : ℝ) : ℂ) := by
    dsimp only [t0]; rw [tFn_tauOfY_eq_real yZero_pos, tReal_yZero_eq]
  have ht0_27_ne : t0 + 27 ≠ 0 := by
    rw [ht0_eq]
    have h33 : (5 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have htA_27_ne : tA + 27 ≠ 0 := by
    dsimp only [tA]; rw [tFn_tauA_eq]
    intro h0; have := congrArg Complex.re h0; simp at this; norm_num at this
  have hlin : a0 * (t0 ^ 2 + 18 * t0 - 27) * (tA + 27) * (tA + 3) =
      aA * (tA ^ 2 + 18 * tA - 27) * (t0 + 27) * (t0 + 3) := by
    have hpre : a0 ^ 2 * aA ^ 2 * (t0 + 27) * (tA + 27) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0_ne) (pow_ne_zero 2 haA_ne)) ht0_27_ne)
        htA_27_ne
    linear_combination (mul_eq_zero.mp hlin_mul).resolve_left hpre
  have hpoly_id : 176 * (t0 ^ 2 + 18 * t0 - 27) * (tA + 27) * (tA + 3) =
      ((11 + 3 * Real.sqrt 33 : ℝ) : ℂ) * (11 + Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) *
        (tA ^ 2 + 18 * tA - 27) * (t0 + 27) * (t0 + 3) := by
    rw [ht0_eq, show tA = 5 - 8 * Complex.I * ((Real.sqrt 11 : ℝ) : ℂ) from tFn_tauA_eq]
    have hsq11 : ((Real.sqrt 11 : ℝ) : ℂ) ^ 2 = 11 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hsq33 : ((Real.sqrt 33 : ℝ) : ℂ) ^ 2 = 33 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    have h11_3 : ((Real.sqrt 11 : ℝ) : ℂ) ^ 3 = 11 * ((Real.sqrt 11 : ℝ) : ℂ) := by
      rw [pow_succ, hsq11]
    have h33_3 : ((Real.sqrt 33 : ℝ) : ℂ) ^ 3 = 33 * ((Real.sqrt 33 : ℝ) : ℂ) := by
      rw [pow_succ, hsq33]
    push_cast
    ring_nf
    rw [hI3, Complex.I_sq, h11_3, hsq11, h33_3, hsq33]
    ring
  have hfac_ne : (11 + Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) * (tA ^ 2 + 18 * tA - 27) *
      (t0 + 27) * (t0 + 3) ≠ 0 := by
    have h1 : (11 + Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    have h2 : tA ^ 2 + 18 * tA - 27 ≠ 0 := by
      dsimp only [tA]; rw [tFn_tauA_eq]
      intro h0
      have hsq11 : ((Real.sqrt 11 : ℝ) : ℂ) ^ 2 = 11 := by exact_mod_cast Real.sq_sqrt (by norm_num)
      have hval : (5 - 8 * Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) ^ 2 +
          18 * (5 - 8 * Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) - 27 =
          -616 - 224 * Complex.I * ((Real.sqrt 11 : ℝ) : ℂ) := by
        ring_nf; rw [Complex.I_sq, hsq11]; ring
      rw [hval] at h0
      have := congrArg Complex.re h0; simp at this
    have h3 : t0 + 3 ≠ 0 := by
      rw [ht0_eq]
      have h33 : 0 < Real.sqrt 33 := Real.sqrt_pos.mpr (by norm_num)
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) ht0_27_ne) h3
  have hmain : 44 * E2Star (mulThree tauA) = ((11 + 3 * Real.sqrt 33 : ℝ) : ℂ) * a0 := by
    have hmul : ((11 + Complex.I * ((Real.sqrt 11 : ℝ) : ℂ)) * (tA ^ 2 + 18 * tA - 27) *
        (t0 + 27) * (t0 + 3)) * (44 * E2Star (mulThree tauA) - ((11 + 3 * Real.sqrt 33 : ℝ) : ℂ) * a0) = 0 := by
      linear_combination
        -176 * hlin -
        176 * (tA ^ 2 + 18 * tA - 27) * (t0 + 27) * (t0 + 3) * ha2_tauA +
        a0 * hpoly_id
    linear_combination (mul_eq_zero.mp hmul).resolve_left hfac_ne
  rw [hE2S_tauZero, div_eq_iff ha0_ne]
  push_cast at hmain ⊢
  linear_combination hmain / 44

lemma e2_3Real_sub_inv_div_a2Real_yZero :
    (e2_3Real yZero - 1 / (Real.pi * yZero)) / a2Real yZero = (11 + 3 * Real.sqrt 33) / 44 := by
  have h := E2Star_div_a2_tauZero
  have him : (mulThree (tauOfY yZero yZero_pos)).im = 3 * yZero := by simp [mulThree, tauOfY]
  have hE2S : E2Star (mulThree (tauOfY yZero yZero_pos)) =
      ((e2_3Real yZero - 1 / (Real.pi * yZero) : ℝ) : ℂ) := by
    unfold E2Star
    rw [e2_3_tauOfY_eq yZero_pos, him]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hy0 : (yZero : ℂ) ≠ 0 := by exact_mod_cast yZero_pos.ne'
    push_cast
    field_simp [hpi, hy0]
  rw [hE2S, a2Fun_tauOfY_eq yZero_pos, ← Complex.ofReal_div] at h
  exact_mod_cast h
end

section
open UpperHalfPlane ModularForm EisensteinSeries Derivative OMA.S_arxiv_2506_01870
open scoped Manifold ModularForm Pointwise

/-! ### Part 1: Monotonicity of `tReal` and range of `wReal` -/

lemma strictAntiOn_tReal_yStar_yZero : StrictAntiOn tReal (Set.Icc yStar yZero) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc yStar yZero) ?_ ?_
  · refine continuousOn_tReal.mono fun x hx => lt_of_lt_of_le yStar_pos hx.1
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans yStar_pos hx.1
    rw [(hasDerivAt_tReal hx0).deriv]
    have hpi : 0 < Real.pi := Real.pi_pos
    have ha : 0 < a2Real x := a2Real_pos hx.1
    have ht : tReal x < 0 := tReal_neg hx0
    have hpos : 0 < 2 * Real.pi * a2Real x := by positivity
    nlinarith

lemma wReal_neg_of_gt_yStar {y : ℝ} (hy : yStar < y) : wReal y < 0 := by
  have hy0 : 0 < y := lt_trans yStar_pos hy
  have ht27 : tReal y < -27 := tReal_lt_neg_27 hy
  have ht_neg : tReal y < 0 := tReal_neg hy0
  unfold wReal
  exact div_neg_of_pos_of_neg (sq_pos_of_ne_zero (by linarith)) (by linarith)

lemma wReal_gt_neg_half_on_Ioc {y : ℝ} (hy1 : yStar < y) (hy2 : y ≤ yZero) :
    -(1 / 2 : ℝ) < wReal y := by
  have ht_le : tReal yZero ≤ tReal y := by
    rcases eq_or_lt_of_le hy2 with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_tReal_yStar_yZero
        ⟨hy1.le, hy2⟩ ⟨yStar_lt_yZero.le, le_rfl⟩ hlt).le
  have ht_lt : tReal y < -27 := tReal_lt_neg_27 hy1
  have hsq33 : Real.sqrt 33 < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ht_gt : -47 < tReal y := by
    rw [tReal_yZero_eq] at ht_le
    linarith
  have hsq_lt : (tReal y + 27) ^ 2 < 400 := by nlinarith
  have hden_lt : 108 * tReal y < -2916 := by linarith
  unfold wReal
  rw [lt_div_iff_of_neg (by linarith)]
  linarith

lemma exists_yMax_wReal_in_Ioo :
    ∃ yMax : ℝ, yZero < yMax ∧ ∀ y ∈ Set.Ioo yStar yMax, -(1 / 2 : ℝ) < wReal y ∧ wReal y < 0 := by
  have hw0 : -(1 / 2 : ℝ) < wReal yZero := wReal_gt_neg_half_on_Ioc yStar_lt_yZero le_rfl
  have hcont : ContinuousAt wReal yZero :=
    (hasDerivAt_wReal_of_gt_yStar yStar_lt_yZero).continuousAt
  have hev : ∀ᶠ y in nhds yZero, -(1 / 2 : ℝ) < wReal y :=
    hcont.eventually (Ioi_mem_nhds hw0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨yZero + δ / 2, by linarith, fun y hy => ⟨?_, wReal_neg_of_gt_yStar hy.1⟩⟩
  by_cases hle : y ≤ yZero
  · exact wReal_gt_neg_half_on_Ioc hy.1 hle
  · push Not at hle
    have hdist : dist y yZero < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [hy.2]
    exact hδ hdist

/-! ### Part 2: Power series `gSeries` and Picard–Fuchs ODE `P_w(gSeries) = 1` -/

noncomputable def cCoeff (k : ℕ) : ℝ :=
  (108 : ℝ) ^ k /
    ((k : ℝ) ^ 3 * (Nat.choose (2 * k) k : ℝ) ^ 2 * (Nat.choose (3 * k) k : ℝ))

lemma cCoeff_one : cCoeff 1 = 9 := by
  unfold cCoeff
  have hc3 : Nat.choose 3 1 = 3 := by decide
  simp [hc3]
  norm_num

private lemma choose_two_succ (k : ℕ) :
    Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have hsub1 : 2 * (k + 1) - (k + 1) = k + 1 := by omega
  have hsub2 : 2 * k - k = k := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hfac_eq : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hmul : (Nat.choose (2 * (k + 1)) (k + 1) * (k + 1)) * (k.factorial * (k + 1).factorial) =
      ((4 * k + 2) * Nat.choose (2 * k) k) * (k.factorial * (k + 1).factorial) := by
    calc (Nat.choose (2 * (k + 1)) (k + 1) * (k + 1)) * (k.factorial * (k + 1).factorial)
        = Nat.choose (2 * (k + 1)) (k + 1) * ((k + 1) * k.factorial) * (k + 1).factorial := by ring
      _ = Nat.choose (2 * (k + 1)) (k + 1) * (k + 1).factorial * (k + 1).factorial := by
          rw [← Nat.factorial_succ]
      _ = (2 * (k + 1)).factorial := h1
      _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := hfac_eq
      _ = (2 * k + 2) * (2 * k + 1) * (Nat.choose (2 * k) k * k.factorial * k.factorial) := by rw [← h2]
      _ = (4 * k + 2) * Nat.choose (2 * k) k * (k.factorial * ((k + 1) * k.factorial)) := by ring
      _ = ((4 * k + 2) * Nat.choose (2 * k) k) * (k.factorial * (k + 1).factorial) := by
          rw [← Nat.factorial_succ]
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (k + 1))) hmul

private lemma choose_three_succ (k : ℕ) :
    Nat.choose (3 * (k + 1)) (k + 1) * (k + 1) * (2 * k + 2) * (2 * k + 1) =
      (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * Nat.choose (3 * k) k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 3 * (k + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
  have hsub1 : 3 * (k + 1) - (k + 1) = 2 * k + 2 := by omega
  have hsub2 : 3 * k - k = 2 * k := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hfac3 : (3 * (k + 1)).factorial =
      (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := by
    have : 3 * (k + 1) = ((3 * k + 1) + 1) + 1 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hfac2 : (2 * k + 2).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    have : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have hmul : (Nat.choose (3 * (k + 1)) (k + 1) * (k + 1) * (2 * k + 2) * (2 * k + 1)) *
        (k.factorial * (2 * k).factorial) =
      ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * Nat.choose (3 * k) k) *
        (k.factorial * (2 * k).factorial) := by
    calc (Nat.choose (3 * (k + 1)) (k + 1) * (k + 1) * (2 * k + 2) * (2 * k + 1)) *
            (k.factorial * (2 * k).factorial)
        = Nat.choose (3 * (k + 1)) (k + 1) * ((k + 1) * k.factorial) *
            ((2 * k + 2) * (2 * k + 1) * (2 * k).factorial) := by ring
      _ = Nat.choose (3 * (k + 1)) (k + 1) * (k + 1).factorial * (2 * k + 2).factorial := by
          rw [← Nat.factorial_succ, ← hfac2]
      _ = (3 * (k + 1)).factorial := h1
      _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k).factorial := hfac3
      _ = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
            (Nat.choose (3 * k) k * k.factorial * (2 * k).factorial) := by rw [← h2]
      _ = ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) * Nat.choose (3 * k) k) *
            (k.factorial * (2 * k).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (2 * k))) hmul

lemma cCoeff_pos (k : ℕ) (hk : 1 ≤ k) : 0 < cCoeff k := by
  unfold cCoeff
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hc2 : (0 : ℝ) < (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k)
  have hc3 : (0 : ℝ) < (Nat.choose (3 * k) k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ 3 * k)
  positivity

lemma cCoeff_succ (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) + 1 / 2) * ((k : ℝ) + 1 / 3) * ((k : ℝ) + 2 / 3) * cCoeff (k + 1) =
      (k : ℝ) ^ 3 * cCoeff k := by
  unfold cCoeff
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hc2_ne : (Nat.choose (2 * k) k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ 2 * k)).ne'
  have hc3_ne : (Nat.choose (3 * k) k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ 3 * k)).ne'
  have hc2s_ne : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k + 1 ≤ 2 * (k + 1))).ne'
  have hc3s_ne : (Nat.choose (3 * (k + 1)) (k + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k + 1 ≤ 3 * (k + 1))).ne'
  have h2R : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (4 * (k : ℝ) + 2) * (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast choose_two_succ k
  have h3R : (Nat.choose (3 * (k + 1)) (k + 1) : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 2) *
        (2 * (k : ℝ) + 1) =
      (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * (Nat.choose (3 * k) k : ℝ) := by
    exact_mod_cast choose_three_succ k
  have h2_eq : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      (4 * (k : ℝ) + 2) * (Nat.choose (2 * k) k : ℝ) / ((k : ℝ) + 1) := by
    rw [eq_div_iff (by positivity : (k : ℝ) + 1 ≠ 0)]; exact h2R
  have h3_eq : (Nat.choose (3 * (k + 1)) (k + 1) : ℝ) =
      (3 * (k : ℝ) + 3) * (3 * (k : ℝ) + 2) * (3 * (k : ℝ) + 1) * (Nat.choose (3 * k) k : ℝ) /
        (((k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) := by
    rw [eq_div_iff (by positivity : ((k : ℝ) + 1) * (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) ≠ 0)]
    linarith [h3R]
  rw [pow_succ (108 : ℝ) k, h2_eq, h3_eq]
  push_cast
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have h3k1 : (3 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h3k2 : (3 * (k : ℝ) + 2) ≠ 0 := by positivity
  have h3k3 : (3 * (k : ℝ) + 3) ≠ 0 := by positivity
  have h4k2 : (4 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hk1' : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hk_ne, hk1', hc2_ne, hc3_ne, h2k1, h2k2, h3k1, h3k2, h3k3, h4k2]
  ring

lemma cCoeff_le_nine (k : ℕ) : cCoeff (k + 1) ≤ 9 := by
  induction k with
  | zero => rw [cCoeff_one]
  | succ k ih =>
    have hrec := cCoeff_succ (k + 1) (by omega)
    have hpos : 0 < cCoeff (k + 2) := cCoeff_pos (k + 2) (by omega)
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hfac_gt : ((k + 1 : ℕ) : ℝ) ^ 3 <
        (((k + 1 : ℕ) : ℝ) + 1 / 2) * (((k + 1 : ℕ) : ℝ) + 1 / 3) * (((k + 1 : ℕ) : ℝ) + 2 / 3) := by
      have h1 : ((k + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 / 2 := by linarith
      have h2 : ((k + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 / 3 := by linarith
      have h3 : ((k + 1 : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) + 2 / 3 := by linarith
      nlinarith [mul_lt_mul'' h1 h2 hk_pos.le hk_pos.le]
    have hle : cCoeff (k + 2) ≤ cCoeff (k + 1) := by
      have h1 : ((k + 1 : ℕ) : ℝ) ^ 3 * cCoeff (k + 2) <
          ((k + 1 : ℕ) : ℝ) ^ 3 * cCoeff (k + 1) := by
        calc ((k + 1 : ℕ) : ℝ) ^ 3 * cCoeff (k + 2)
            < (((k + 1 : ℕ) : ℝ) + 1 / 2) * (((k + 1 : ℕ) : ℝ) + 1 / 3) *
                (((k + 1 : ℕ) : ℝ) + 2 / 3) * cCoeff (k + 2) :=
              mul_lt_mul_of_pos_right hfac_gt hpos
          _ = ((k + 1 : ℕ) : ℝ) ^ 3 * cCoeff (k + 1) := hrec
      exact ((mul_lt_mul_iff_right₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 3)).mp h1).le
    exact hle.trans ih

noncomputable def gSeries (w : ℝ) : ℝ :=
  ∑' k : ℕ, cCoeff (k + 1) * w ^ (k + 1)

noncomputable def gDivW (w : ℝ) : ℝ :=
  ∑' k : ℕ, cCoeff (k + 1) * w ^ k

noncomputable def gSeries1 (w : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 1) * cCoeff (k + 1) * w ^ k

noncomputable def gSeries2 (w : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 2) * w ^ k

noncomputable def gSeries3 (w : ℝ) : ℝ :=
  ∑' k : ℕ, ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 3) * w ^ k

private lemma summable_poly_half (p : ℕ) :
    Summable (fun k : ℕ => 9 * (((k : ℝ) + 3) ^ p) * (1 / 2 : ℝ) ^ k) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (k := p) (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hshift := (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ p * (1 / 2 : ℝ) ^ k) 3).mpr h
  refine (hshift.mul_left (9 * 8)).congr fun k => ?_
  push_cast
  have hpow : (1 / 2 : ℝ) ^ (k + 3) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [pow_add]; norm_num; ring
  rw [hpow]; ring

lemma summable_gDivW {w : ℝ} (hw : |w| < 1 / 2) :
    Summable (fun k : ℕ => cCoeff (k + 1) * w ^ k) := by
  refine Summable.of_norm_bounded (g := fun k => 9 * (((k : ℝ) + 3) ^ 0) * (1 / 2 : ℝ) ^ k)
    (summable_poly_half 0) fun k => ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (cCoeff_pos (k + 1) (by omega)).le, Real.norm_eq_abs, pow_zero, mul_one]
  exact mul_le_mul (cCoeff_le_nine k) (pow_le_pow_left₀ (abs_nonneg w) hw.le k) (by positivity) (by norm_num)

lemma summable_gSeries {w : ℝ} (hw : |w| < 1 / 2) :
    Summable (fun k : ℕ => cCoeff (k + 1) * w ^ (k + 1)) := by
  refine ((summable_gDivW hw).mul_left w).congr fun k => ?_
  rw [pow_succ']; ring

lemma gSeries_eq_mul_gDivW {w : ℝ} : gSeries w = w * gDivW w := by
  unfold gSeries gDivW
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [pow_succ']; ring

lemma summable_gSeries1 {w : ℝ} (hw : |w| < 1 / 2) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * cCoeff (k + 1) * w ^ k) := by
  refine Summable.of_norm_bounded (g := fun k => 9 * (((k : ℝ) + 3) ^ 1) * (1 / 2 : ℝ) ^ k)
    (summable_poly_half 1) fun k => ?_
  rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (cCoeff_pos (k + 1) (by omega)).le, Real.norm_eq_abs, pow_one]
  have h1 : ((k : ℝ) + 1) * cCoeff (k + 1) ≤ 9 * ((k : ℝ) + 3) := by
    nlinarith [cCoeff_le_nine k, cCoeff_pos (k + 1) (by omega)]
  exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg w) hw.le k) (by positivity) (by positivity)

lemma summable_gSeries2 {w : ℝ} (hw : |w| < 1 / 2) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 2) * w ^ k) := by
  refine Summable.of_norm_bounded (g := fun k => 9 * (((k : ℝ) + 3) ^ 2) * (1 / 2 : ℝ) ^ k)
    (summable_poly_half 2) fun k => ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (cCoeff_pos (k + 2) (by omega)).le,
    Real.norm_eq_abs]
  have h1 : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 3) ^ 2 := by nlinarith
  have h2 : ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 2) ≤ 9 * ((k : ℝ) + 3) ^ 2 := by
    nlinarith [cCoeff_le_nine (k + 1), cCoeff_pos (k + 2) (by omega)]
  exact mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg w) hw.le k) (by positivity) (by positivity)

lemma summable_gSeries3 {w : ℝ} (hw : |w| < 1 / 2) :
    Summable (fun k : ℕ => ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 3) * w ^ k) := by
  refine Summable.of_norm_bounded (g := fun k => 9 * (((k : ℝ) + 3) ^ 3) * (1 / 2 : ℝ) ^ k)
    (summable_poly_half 3) fun k => ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (cCoeff_pos (k + 3) (by omega)).le, Real.norm_eq_abs]
  have h1 : ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 3) ^ 3 := by
    have ha : (0 : ℝ) ≤ (k : ℝ) + 3 := by positivity
    have hb : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 3) ^ 2 := by nlinarith
    nlinarith
  have h2 : ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 3) ≤
      9 * ((k : ℝ) + 3) ^ 3 := by
    calc ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 3)
        ≤ ((k : ℝ) + 3) ^ 3 * 9 :=
          mul_le_mul h1 (cCoeff_le_nine (k + 2)) (cCoeff_pos (k + 3) (by omega)).le (by positivity)
      _ = 9 * ((k : ℝ) + 3) ^ 3 := by ring
  exact mul_le_mul h2 (pow_le_pow_left₀ (abs_nonneg w) hw.le k) (by positivity) (by positivity)

lemma continuousOn_gDivW : ContinuousOn gDivW (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
  refine continuousOn_tsum (u := fun k : ℕ => 9 * (((k : ℝ) + 3) ^ 0) * (1 / 2 : ℝ) ^ k)
    (fun k : ℕ => (continuous_const.mul (continuous_pow k)).continuousOn) (summable_poly_half 0)
    fun k w hw => ?_
  have habs : |w| < 1 / 2 := abs_lt.mpr hw
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (cCoeff_pos (k + 1) (by omega)).le, Real.norm_eq_abs,
    pow_zero, mul_one]
  exact mul_le_mul (cCoeff_le_nine k) (pow_le_pow_left₀ (abs_nonneg w) habs.le k) (by positivity) (by norm_num)

lemma hasDerivAt_gSeries {w : ℝ} (hw : |w| < 1 / 2) :
    HasDerivAt gSeries (gSeries1 w) w := by
  have hmem : w ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := abs_lt.mp hw
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (k : ℕ) (x : ℝ) => cCoeff (k + 1) * x ^ (k + 1))
    (g' := fun (k : ℕ) (x : ℝ) => ((k : ℝ) + 1) * cCoeff (k + 1) * x ^ k)
    (u := fun k : ℕ => 9 * (((k : ℝ) + 3) ^ 1) * (1 / 2 : ℝ) ^ k)
    (t := Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
    (summable_poly_half 1) isOpen_Ioo isPreconnected_Ioo
    (fun k x _ => ?_) (fun k x hx => ?_) hmem (summable_gSeries hw) hmem
  · refine ((hasDerivAt_pow (k + 1) x).const_mul (cCoeff (k + 1))).congr_deriv ?_
    push_cast; ring
  · have habs : |x| < 1 / 2 := abs_lt.mpr hx
    rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (cCoeff_pos (k + 1) (by omega)).le, Real.norm_eq_abs, pow_one]
    have h1 : ((k : ℝ) + 1) * cCoeff (k + 1) ≤ 9 * ((k : ℝ) + 3) := by
      nlinarith [cCoeff_le_nine k, cCoeff_pos (k + 1) (by omega)]
    exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg x) habs.le k) (by positivity) (by positivity)

lemma hasDerivAt_gSeries1 {w : ℝ} (hw : |w| < 1 / 2) :
    HasDerivAt gSeries1 (gSeries2 w) w := by
  have hmem : w ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := abs_lt.mp hw
  let g' : ℕ → ℝ → ℝ := fun k x =>
    match k with
    | 0 => 0
    | k + 1 => ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 2) * x ^ k
  have hsum_g' : ∑' k : ℕ, g' k w = gSeries2 w := by
    have hs : Summable (fun k : ℕ => g' k w) := by
      rw [← summable_nat_add_iff 1]
      exact summable_gSeries2 hw
    rw [hs.tsum_eq_zero_add]
    simp [g', gSeries2]
  rw [← hsum_g']
  have hu : Summable (fun k : ℕ => 18 * (((k : ℝ) + 3) ^ 2) * (1 / 2 : ℝ) ^ k) :=
    ((summable_poly_half 2).mul_left 2).congr fun k => by ring
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (k : ℕ) (x : ℝ) => ((k : ℝ) + 1) * cCoeff (k + 1) * x ^ k)
    (g' := g')
    (u := fun k : ℕ => 18 * (((k : ℝ) + 3) ^ 2) * (1 / 2 : ℝ) ^ k)
    (t := Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun k x _ => ?_) (fun k x hx => ?_) hmem (summable_gSeries1 hw) hmem
  · cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one, g']
      exact hasDerivAt_const x _
    | succ k =>
      dsimp only [g']
      refine ((hasDerivAt_pow (k + 1) x).const_mul ((((k + 1 : ℕ) : ℝ) + 1) * cCoeff (k + 2))).congr_deriv ?_
      push_cast; ring
  · cases k with
    | zero => simp [g']
    | succ k =>
      dsimp only [g']
      have habs : |x| < 1 / 2 := abs_lt.mpr hx
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (cCoeff_pos (k + 2) (by omega)).le,
        Real.norm_eq_abs]
      have h1 : ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 2) ≤ 9 * (((k + 1 : ℕ) : ℝ) + 3) ^ 2 := by
        push_cast; nlinarith [cCoeff_le_nine (k + 1), cCoeff_pos (k + 2) (by omega)]
      have hpow : |x| ^ k ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; linarith [pow_le_pow_left₀ (abs_nonneg x) habs.le k]
      calc ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 2) * |x| ^ k
          ≤ (9 * (((k + 1 : ℕ) : ℝ) + 3) ^ 2) * (2 * (1 / 2 : ℝ) ^ (k + 1)) :=
            mul_le_mul h1 hpow (by positivity) (by positivity)
        _ = 18 * (((k + 1 : ℕ) : ℝ) + 3) ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring

lemma hasDerivAt_gSeries2 {w : ℝ} (hw : |w| < 1 / 2) :
    HasDerivAt gSeries2 (gSeries3 w) w := by
  have hmem : w ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := abs_lt.mp hw
  let g' : ℕ → ℝ → ℝ := fun k x =>
    match k with
    | 0 => 0
    | k + 1 => ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 3) * x ^ k
  have hsum_g' : ∑' k : ℕ, g' k w = gSeries3 w := by
    have hs : Summable (fun k : ℕ => g' k w) := by
      rw [← summable_nat_add_iff 1]
      exact summable_gSeries3 hw
    rw [hs.tsum_eq_zero_add]
    simp [g', gSeries3]
  rw [← hsum_g']
  have hu : Summable (fun k : ℕ => 18 * (((k : ℝ) + 3) ^ 3) * (1 / 2 : ℝ) ^ k) :=
    ((summable_poly_half 3).mul_left 2).congr fun k => by ring
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun (k : ℕ) (x : ℝ) => ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 2) * x ^ k)
    (g' := g')
    (u := fun k : ℕ => 18 * (((k : ℝ) + 3) ^ 3) * (1 / 2 : ℝ) ^ k)
    (t := Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun k x _ => ?_) (fun k x hx => ?_) hmem (summable_gSeries2 hw) hmem
  · cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, g']
      exact hasDerivAt_const x _
    | succ k =>
      dsimp only [g']
      refine ((hasDerivAt_pow (k + 1) x).const_mul
        ((((k + 1 : ℕ) : ℝ) + 2) * (((k + 1 : ℕ) : ℝ) + 1) * cCoeff (k + 3))).congr_deriv ?_
      push_cast; ring
  · cases k with
    | zero => simp [g']
    | succ k =>
      dsimp only [g']
      have habs : |x| < 1 / 2 := abs_lt.mpr hx
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (cCoeff_pos (k + 3) (by omega)).le, Real.norm_eq_abs]
      have h1 : ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ (((k + 1 : ℕ) : ℝ) + 3) ^ 3 := by
        push_cast
        have ha : (0 : ℝ) ≤ (k : ℝ) + 3 := by positivity
        have hb : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 4) ^ 2 := by nlinarith
        nlinarith
      have h2 : ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 3) ≤
          9 * (((k + 1 : ℕ) : ℝ) + 3) ^ 3 := by
        calc ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 3)
            ≤ (((k + 1 : ℕ) : ℝ) + 3) ^ 3 * 9 :=
              mul_le_mul h1 (cCoeff_le_nine (k + 2)) (cCoeff_pos (k + 3) (by omega)).le (by positivity)
          _ = 9 * (((k + 1 : ℕ) : ℝ) + 3) ^ 3 := by ring
      have hpow : |x| ^ k ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; linarith [pow_le_pow_left₀ (abs_nonneg x) habs.le k]
      calc ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * cCoeff (k + 3) * |x| ^ k
          ≤ (9 * (((k + 1 : ℕ) : ℝ) + 3) ^ 3) * (2 * (1 / 2 : ℝ) ^ (k + 1)) :=
            mul_le_mul h2 hpow (by positivity) (by positivity)
        _ = 18 * (((k + 1 : ℕ) : ℝ) + 3) ^ 3 * (1 / 2 : ℝ) ^ (k + 1) := by ring

/-- Exact Picard–Fuchs inhomogeneity `P_w(gSeries)(w) = 1` for `0 < |w| < 1/2`. -/
theorem picardFuchs_gSeries {w : ℝ} (hw : |w| < 1 / 2) (hw_ne : w ≠ 0) :
    (-1 / (9 * w)) * gSeries w + (2 / 9 - w) * gSeries1 w +
      (3 / 2 * w - 3 * w ^ 2) * gSeries2 w + (w ^ 2 - w ^ 3) * gSeries3 w = 1 := by
  have hs0 := summable_gDivW hw
  have hs1 := summable_gSeries1 hw
  have hs2 := summable_gSeries2 hw
  have hs3 := summable_gSeries3 hw
  have hsplit : (-1 / (9 * w)) * gSeries w + (2 / 9 - w) * gSeries1 w +
      (3 / 2 * w - 3 * w ^ 2) * gSeries2 w + (w ^ 2 - w ^ 3) * gSeries3 w =
      ((-1 / 9 : ℝ) * gDivW w + (2 / 9 : ℝ) * gSeries1 w + (3 / 2 * w) * gSeries2 w + w ^ 2 * gSeries3 w) +
      ((-w) * gSeries1 w + (-3 * w ^ 2) * gSeries2 w + (-w ^ 3) * gSeries3 w) := by
    rw [gSeries_eq_mul_gDivW]; field_simp [hw_ne]; ring
  rw [hsplit]
  have hA1 : (-1 / 9 : ℝ) * gDivW w = ∑' m : ℕ, (-1 / 9 : ℝ) * cCoeff (m + 1) * w ^ m := by
    unfold gDivW; rw [← tsum_mul_left]; refine tsum_congr fun m => by ring
  have hA2 : (2 / 9 : ℝ) * gSeries1 w = ∑' m : ℕ, (2 / 9 : ℝ) * ((m : ℝ) + 1) * cCoeff (m + 1) * w ^ m := by
    unfold gSeries1; rw [← tsum_mul_left]; refine tsum_congr fun m => by ring
  have hA3 : (3 / 2 * w) * gSeries2 w =
      ∑' m : ℕ, (3 / 2 : ℝ) * ((m : ℝ) + 1) * (m : ℝ) * cCoeff (m + 1) * w ^ m := by
    have hsum : Summable (fun m : ℕ => (3 / 2 : ℝ) * ((m : ℝ) + 1) * (m : ℝ) * cCoeff (m + 1) * w ^ m) := by
      rw [← summable_nat_add_iff 1]
      refine (hs2.mul_left (3 / 2 * w)).congr fun m => ?_
      push_cast; rw [pow_succ']; ring
    rw [hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    unfold gSeries2; rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    push_cast; rw [pow_succ']; ring
  have hA4 : w ^ 2 * gSeries3 w =
      ∑' m : ℕ, ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1) * cCoeff (m + 1) * w ^ m := by
    have hsum : Summable (fun m : ℕ =>
        ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1) * cCoeff (m + 1) * w ^ m) := by
      rw [← summable_nat_add_iff 2]
      refine (hs3.mul_left (w ^ 2)).congr fun m => ?_
      push_cast; rw [pow_add]; ring
    rw [hsum.tsum_eq_zero_add]
    have hsum1 : Summable (fun m : ℕ =>
        (((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) *
          cCoeff (m + 2) * w ^ (m + 1)) := (summable_nat_add_iff 1).mpr hsum
    rw [hsum1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.cast_one, sub_self]
    unfold gSeries3; rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    push_cast; rw [pow_add]; ring
  have hAsum1 : Summable (fun m : ℕ => (-1 / 9 : ℝ) * cCoeff (m + 1) * w ^ m) :=
    (hs0.mul_left (-1 / 9)).congr fun m => by ring
  have hAsum2 : Summable (fun m : ℕ => (2 / 9 : ℝ) * ((m : ℝ) + 1) * cCoeff (m + 1) * w ^ m) :=
    (hs1.mul_left (2 / 9)).congr fun m => by ring
  have hAsum3 : Summable (fun m : ℕ => (3 / 2 : ℝ) * ((m : ℝ) + 1) * (m : ℝ) * cCoeff (m + 1) * w ^ m) := by
    rw [← summable_nat_add_iff 1]
    exact (hs2.mul_left (3 / 2 * w)).congr fun m => by push_cast; rw [pow_succ']; ring
  have hAsum4 : Summable (fun m : ℕ =>
      ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1) * cCoeff (m + 1) * w ^ m) := by
    rw [← summable_nat_add_iff 2]
    exact (hs3.mul_left (w ^ 2)).congr fun m => by push_cast; rw [pow_add]; ring
  have hA_total : (-1 / 9 : ℝ) * gDivW w + (2 / 9 : ℝ) * gSeries1 w + (3 / 2 * w) * gSeries2 w +
      w ^ 2 * gSeries3 w =
      1 + ∑' m : ℕ, (((m : ℝ) + 1) + 1 / 2) * (((m : ℝ) + 1) + 1 / 3) * (((m : ℝ) + 1) + 2 / 3) *
        cCoeff (m + 2) * w ^ (m + 1) := by
    rw [hA1, hA2, hA3, hA4, ← hAsum1.tsum_add hAsum2,
      ← (hAsum1.add hAsum2).tsum_add hAsum3,
      ← ((hAsum1.add hAsum2).add hAsum3).tsum_add hAsum4]
    have hcomb : (fun m : ℕ =>
        (-1 / 9 : ℝ) * cCoeff (m + 1) * w ^ m +
        (2 / 9 : ℝ) * ((m : ℝ) + 1) * cCoeff (m + 1) * w ^ m +
        (3 / 2 : ℝ) * ((m : ℝ) + 1) * (m : ℝ) * cCoeff (m + 1) * w ^ m +
        ((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1) * cCoeff (m + 1) * w ^ m) =
        fun m : ℕ => ((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 3) * ((m : ℝ) + 2 / 3) *
          cCoeff (m + 1) * w ^ m := by
      funext m; ring
    have hsumA : Summable (fun m : ℕ =>
        ((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 3) * ((m : ℝ) + 2 / 3) * cCoeff (m + 1) * w ^ m) := by
      rw [← hcomb]; exact ((hAsum1.add hAsum2).add hAsum3).add hAsum4
    rw [hcomb, hsumA.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, cCoeff_one]
    norm_num
  have hB1 : (-w) * gSeries1 w = ∑' m : ℕ, -((m : ℝ) + 1) * cCoeff (m + 1) * w ^ (m + 1) := by
    unfold gSeries1; rw [← tsum_mul_left]; refine tsum_congr fun m => by rw [pow_succ']; ring
  have hB2 : (-3 * w ^ 2) * gSeries2 w =
      ∑' m : ℕ, -3 * ((m : ℝ) + 1) * (m : ℝ) * cCoeff (m + 1) * w ^ (m + 1) := by
    have hsum : Summable (fun m : ℕ => -3 * ((m : ℝ) + 1) * (m : ℝ) * cCoeff (m + 1) * w ^ (m + 1)) := by
      rw [← summable_nat_add_iff 1]
      exact (hs2.mul_left (-3 * w ^ 2)).congr fun m => by push_cast; rw [pow_add]; ring
    rw [hsum.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
    unfold gSeries2; rw [← tsum_mul_left]
    refine tsum_congr fun m => by push_cast; rw [pow_add]; ring
  have hB3 : (-w ^ 3) * gSeries3 w =
      ∑' m : ℕ, -(((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1)) * cCoeff (m + 1) * w ^ (m + 1) := by
    have hsum : Summable (fun m : ℕ =>
        -(((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1)) * cCoeff (m + 1) * w ^ (m + 1)) := by
      rw [← summable_nat_add_iff 2]
      exact (hs3.mul_left (-w ^ 3)).congr fun m => by push_cast; rw [pow_add]; ring
    rw [hsum.tsum_eq_zero_add]
    have hsum1 : Summable (fun m : ℕ =>
        -((((m + 1 : ℕ) : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1)) *
          cCoeff (m + 2) * w ^ (m + 2)) := (summable_nat_add_iff 1).mpr hsum
    rw [hsum1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.cast_one, sub_self, neg_zero]
    unfold gSeries3; rw [← tsum_mul_left]
    refine tsum_congr fun m => by push_cast; rw [pow_add]; ring
  have hBsum1 : Summable (fun m : ℕ => -((m : ℝ) + 1) * cCoeff (m + 1) * w ^ (m + 1)) :=
    (hs1.mul_left (-w)).congr fun m => by rw [pow_succ']; ring
  have hBsum2 : Summable (fun m : ℕ => -3 * ((m : ℝ) + 1) * (m : ℝ) * cCoeff (m + 1) * w ^ (m + 1)) := by
    rw [← summable_nat_add_iff 1]
    exact (hs2.mul_left (-3 * w ^ 2)).congr fun m => by push_cast; rw [pow_add]; ring
  have hBsum3 : Summable (fun m : ℕ =>
      -(((m : ℝ) + 1) * (m : ℝ) * ((m : ℝ) - 1)) * cCoeff (m + 1) * w ^ (m + 1)) := by
    rw [← summable_nat_add_iff 2]
    exact (hs3.mul_left (-w ^ 3)).congr fun m => by push_cast; rw [pow_add]; ring
  have hB_total : (-w) * gSeries1 w + (-3 * w ^ 2) * gSeries2 w + (-w ^ 3) * gSeries3 w =
      ∑' m : ℕ, -(((m : ℝ) + 1) ^ 3 * cCoeff (m + 1)) * w ^ (m + 1) := by
    rw [hB1, hB2, hB3, ← hBsum1.tsum_add hBsum2, ← (hBsum1.add hBsum2).tsum_add hBsum3]
    refine tsum_congr fun m => by ring
  rw [hA_total, hB_total, add_assoc]
  have hcancel : (∑' m : ℕ, (((m : ℝ) + 1) + 1 / 2) * (((m : ℝ) + 1) + 1 / 3) *
        (((m : ℝ) + 1) + 2 / 3) * cCoeff (m + 2) * w ^ (m + 1)) +
      (∑' m : ℕ, -(((m : ℝ) + 1) ^ 3 * cCoeff (m + 1)) * w ^ (m + 1)) = 0 := by
    have hsumB : Summable (fun m : ℕ => -(((m : ℝ) + 1) ^ 3 * cCoeff (m + 1)) * w ^ (m + 1)) :=
      ((hBsum1.add hBsum2).add hBsum3).congr fun m => by ring
    have hsumA_tail : Summable (fun m : ℕ => (((m : ℝ) + 1) + 1 / 2) * (((m : ℝ) + 1) + 1 / 3) *
        (((m : ℝ) + 1) + 2 / 3) * cCoeff (m + 2) * w ^ (m + 1)) := by
      refine hsumB.neg.congr fun m => ?_
      have hrec := cCoeff_succ (m + 1) (by omega)
      push_cast at hrec
      linear_combination -w ^ (m + 1) * hrec
    rw [← hsumA_tail.tsum_add hsumB]
    have hzero : ∀ m : ℕ, (((m : ℝ) + 1) + 1 / 2) * (((m : ℝ) + 1) + 1 / 3) *
        (((m : ℝ) + 1) + 2 / 3) * cCoeff (m + 2) * w ^ (m + 1) +
        -(((m : ℝ) + 1) ^ 3 * cCoeff (m + 1)) * w ^ (m + 1) = 0 := by
      intro m
      have hrec := cCoeff_succ (m + 1) (by omega)
      push_cast at hrec
      linear_combination w ^ (m + 1) * hrec
    rw [tsum_congr hzero, tsum_zero]
  rw [hcancel, add_zero]

/-! ### Part 3: Matching `Phi` and `Psi` on `(yStar, yMax)` and `y → yStar⁺` limits -/

noncomputable def Phi0 (y : ℝ) : ℝ :=
  gSeries (wReal y) / a2Real y

noncomputable def Phi1 (y : ℝ) : ℝ :=
  2 * Real.pi * (sReal y * wReal y * gSeries1 (wReal y) +
    gSeries (wReal y) * (e2_3Real y / (2 * a2Real y) - sReal y / 3 - 1 / 6))

noncomputable def Phi2 (y : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * (
    a2Real y * sReal y ^ 2 * wReal y ^ 2 * gSeries2 (wReal y) +
    (e2_3Real y * sReal y * wReal y / 2 +
      a2Real y * (2 / 3 * wReal y - 1 / 6 - wReal y * sReal y / 6)) * gSeries1 (wReal y) +
    gSeries (wReal y) * (e2_3Real y ^ 2 / (8 * a2Real y) - e2_3Real y * (sReal y / 6 + 1 / 12) +
      a2Real y * (5 / 72 + sReal y / 18 - 1 / (6 * wReal y))))

lemma d3Psi_eq_neg_eight_pi_cube {y : ℝ} (hy : yStar < y) :
    d3Psi y = -8 * Real.pi ^ 3 * (a2Real y ^ 2 * sReal y) := by
  have hy0 : 0 < y := lt_trans yStar_pos hy
  have h1 := d3Psi_eq_E4 hy0
  rw [← E4_mulThree_tauOfY hy0] at h1
  have h9 := tFn_nine_E4_scale3_sub_E4 (tauOfY y hy0)
  rw [tFn_tauOfY_eq_real hy0, a2Fun_tauOfY_eq hy0, E4_tauOfY_eq_real hy0,
    E4_scale3_tauOfY_eq_real hy0] at h9
  have ht27 : tReal y + 27 ≠ 0 := by linarith [tReal_lt_neg_27 hy]
  have h9R : (tReal y + 27) * (9 * E4_3Real y - E4Real y) = 8 * a2Real y ^ 2 * (tReal y - 27) := by
    have : (((tReal y + 27) * (9 * E4_3Real y - E4Real y) : ℝ) : ℂ) =
        (((8 * a2Real y ^ 2 * (tReal y - 27) : ℝ) : ℂ)) := by
      push_cast; exact h9
    exact_mod_cast this
  have hE4_diff : 9 * E4_3Real y - E4Real y = 8 * a2Real y ^ 2 * sReal y := by
    unfold sReal; field_simp [ht27]; linarith
  rw [E4_tauOfY_eq_real hy0, E4_scale3_tauOfY_eq_real hy0] at h1
  have h1R : d3Psi y = -Real.pi ^ 3 * (9 * E4_3Real y - E4Real y) := by
    have : (d3Psi y : ℂ) = ((-Real.pi ^ 3 * (9 * E4_3Real y - E4Real y) : ℝ) : ℂ) := by
      rw [h1]; push_cast; ring
    exact_mod_cast this
  rw [h1R, hE4_diff]; ring

lemma continuousOn_e2_3Real : ContinuousOn e2_3Real (Set.Ioi 0) := by
  have hmd3 : MDiff (fun z => EisensteinSeries.E2 (mulThree z)) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    have hE2 := UpperHalfPlane.mdifferentiable_iff.mp E2_mdifferentiable
    refine (hE2.comp ((differentiableOn_const 3).mul differentiableOn_id) fun z hz => ?_).congr
      fun z hz => ?_
    · simp only [Set.mem_ofPred_eq] at hz ⊢; simp; linarith
    · simp only [Set.mem_ofPred_eq] at hz
      have h3z : 0 < (3 * z).im := by simp; linarith
      change EisensteinSeries.E2 (mulThree (UpperHalfPlane.ofComplex z)) =
        EisensteinSeries.E2 (UpperHalfPlane.ofComplex (3 * z))
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos h3z]
      rfl
  intro _y hy
  exact (hasDerivAt_re_of_mdiff hmd3 (g := e2_3Real)
    (fun {t} ht => by simp [e2_3Real, ht]) hy).continuousAt.continuousWithinAt

lemma wReal_div_a2Real_tendsto_zero :
    Filter.Tendsto (fun y : ℝ => wReal y / a2Real y)
      (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
  let D3Fun : ℝ → ℝ := fun y =>
    ‖((scale3 (ModularFormClass.modularForm CuspForm.discriminant)) ∘ UpperHalfPlane.ofComplex)
      ((1 / 2 : ℂ) + Complex.I * (y : ℂ))‖
  have hD3_cont : ContinuousAt D3Fun yStar := by
    have hmd := UpperHalfPlane.mdifferentiable_iff.mp
      (scale3 (ModularFormClass.modularForm CuspForm.discriminant)).holo'
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hmem : ((1 / 2 : ℂ) + Complex.I * (yStar : ℂ)) ∈ {z : ℂ | 0 < z.im} := by
      simp [yStar_pos]
    have hdiff := hmd.differentiableAt (hopen.mem_nhds hmem)
    have hγ : ContinuousAt (fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) yStar :=
      continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
    have hcomp : ContinuousAt
        (((scale3 (ModularFormClass.modularForm CuspForm.discriminant)) ∘ UpperHalfPlane.ofComplex) ∘
          fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) yStar :=
      hdiff.continuousAt.comp (f := fun t : ℝ => (1 / 2 : ℂ) + Complex.I * (t : ℂ)) hγ
    exact hcomp.norm
  have hD3_pos : 0 < D3Fun yStar := by
    have hof : UpperHalfPlane.ofComplex ((1 / 2 : ℂ) + Complex.I * (yStar : ℂ)) =
        tauOfY yStar yStar_pos := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [yStar_pos])]; rfl
    have hval : D3Fun yStar = ‖ModularForm.discriminant (mulThree (tauOfY yStar yStar_pos))‖ := by
      dsimp only [D3Fun, Function.comp_apply]; rw [hof, scale3_apply]; rfl
    rw [hval]
    exact norm_pos_iff.mpr (ModularForm.discriminant_ne_zero _)
  have hsq_eq : ∀ᶠ y in nhdsWithin yStar (Set.Ioi yStar),
      (wReal y / a2Real y) ^ 2 = a2Real y ^ 4 / (11664 * (-tReal y) * D3Fun y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := lt_trans yStar_pos hy
    have hof : UpperHalfPlane.ofComplex ((1 / 2 : ℂ) + Complex.I * (y : ℂ)) = tauOfY y hy0 := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simp [hy0])]; rfl
    have hD3_val : D3Fun y = ‖ModularForm.discriminant (mulThree (tauOfY y hy0))‖ := by
      dsimp only [D3Fun, Function.comp_apply]; rw [hof, scale3_apply]; rfl
    have hD3_ne : D3Fun y ≠ 0 := by
      rw [hD3_val]; exact (norm_pos_iff.mpr (ModularForm.discriminant_ne_zero _)).ne'
    have hd := tFn_discriminant_scale3_eq (tauOfY y hy0)
    rw [tFn_tauOfY_eq_real hy0, a2Fun_tauOfY_eq hy0] at hd
    have hnorm := congrArg norm hd
    have ha_pos : 0 < a2Real y := a2Real_pos hy
    have ht_neg : tReal y < 0 := tReal_neg hy0
    have hnorm_lhs : ‖((tReal y : ℂ) + 27) ^ 4 * ModularForm.discriminant (mulThree (tauOfY y hy0))‖ =
        (tReal y + 27) ^ 4 * D3Fun y := by
      rw [norm_mul, norm_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, ← hD3_val]
      have hsq : |tReal y + 27| ^ 4 = (tReal y + 27) ^ 4 := by
        calc |tReal y + 27| ^ 4 = (|tReal y + 27| ^ 2) ^ 2 := by ring
          _ = ((tReal y + 27) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (tReal y + 27) ^ 4 := by ring
      rw [hsq]
    have hnorm_rhs : ‖(a2Real y : ℂ) ^ 6 * (tReal y : ℂ)‖ = a2Real y ^ 6 * (-tReal y) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
        Real.norm_eq_abs, abs_of_neg ht_neg]
    rw [hnorm_lhs, hnorm_rhs] at hnorm
    unfold wReal
    field_simp [ha_pos.ne', ht_neg.ne, hD3_ne]
    linear_combination 11664 * hnorm
  have hsq_tendsto : Filter.Tendsto (fun y : ℝ => (wReal y / a2Real y) ^ 2)
      (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
    have ha_t : Filter.Tendsto a2Real (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
      rw [← a2Real_yStar_eq_zero]
      exact (continuousOn_a2Real.continuousAt (Ioi_mem_nhds yStar_pos)).tendsto.mono_left
        nhdsWithin_le_nhds
    have ht_t : Filter.Tendsto (fun y => -tReal y) (nhdsWithin yStar (Set.Ioi yStar)) (nhds 27) := by
      have h1 : Filter.Tendsto tReal (nhdsWithin yStar (Set.Ioi yStar)) (nhds (tReal yStar)) :=
        (continuousOn_tReal.continuousAt (Ioi_mem_nhds yStar_pos)).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa [tReal_yStar_eq] using h1.neg
    have hD_t : Filter.Tendsto D3Fun (nhdsWithin yStar (Set.Ioi yStar)) (nhds (D3Fun yStar)) :=
      hD3_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hden_ne : 11664 * 27 * D3Fun yStar ≠ 0 := by positivity
    have hquot := (ha_t.pow 4).div ((ht_t.const_mul 11664).mul hD_t) hden_ne
    simp only [zero_pow (by norm_num : 4 ≠ 0), zero_div] at hquot
    exact hquot.congr' (hsq_eq.mono fun _ hy => hy.symm)
  have habs_t : Filter.Tendsto (fun y : ℝ => |wReal y / a2Real y|)
      (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at h1
    refine h1.congr fun y => ?_
    simp [Real.sqrt_sq_eq_abs]
  exact tendsto_zero_iff_abs_tendsto_zero _ |>.mpr habs_t

lemma Phi_tendsto_zero_at_yStar :
    Filter.Tendsto Phi0 (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) ∧
    Filter.Tendsto Phi1 (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) ∧
    Filter.Tendsto Phi2 (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
  have ha_t : Filter.Tendsto a2Real (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
    rw [← a2Real_yStar_eq_zero]
    exact (continuousOn_a2Real.continuousAt (Ioi_mem_nhds yStar_pos)).tendsto.mono_left
      nhdsWithin_le_nhds
  have ht_t : Filter.Tendsto tReal (nhdsWithin yStar (Set.Ioi yStar)) (nhds (-27)) := by
    rw [← tReal_yStar_eq]
    exact (continuousOn_tReal.continuousAt (Ioi_mem_nhds yStar_pos)).tendsto.mono_left
      nhdsWithin_le_nhds
  have he_t : Filter.Tendsto e2_3Real (nhdsWithin yStar (Set.Ioi yStar)) (nhds (e2_3Real yStar)) :=
    (continuousOn_e2_3Real.continuousAt (Ioi_mem_nhds yStar_pos)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hw_t : Filter.Tendsto wReal (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
    have h := ((ht_t.add (tendsto_const_nhds (x := (27 : ℝ)))).pow 2).div
      (ht_t.const_mul 108) (by norm_num)
    have h0 : ((-27 : ℝ) + 27) ^ 2 / (108 * -27) = 0 := by norm_num
    rw [h0] at h
    exact h.congr fun y => rfl
  have hwa_t : Filter.Tendsto (fun y => wReal y / a2Real y)
      (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := wReal_div_a2Real_tendsto_zero
  have hsw_t : Filter.Tendsto (fun y => sReal y * wReal y)
      (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
    have hev : ∀ᶠ y in nhdsWithin yStar (Set.Ioi yStar),
        sReal y * wReal y = (tReal y - 27) * (tReal y + 27) / (108 * tReal y) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have ht27 : tReal y + 27 ≠ 0 := by linarith [tReal_lt_neg_27 hy]
      have ht0 : tReal y ≠ 0 := (tReal_neg (lt_trans yStar_pos hy)).ne
      unfold sReal wReal; field_simp [ht27, ht0]
    have h := ((ht_t.sub (tendsto_const_nhds (x := (27 : ℝ)))).mul
      (ht_t.add (tendsto_const_nhds (x := (27 : ℝ))))).div
      (ht_t.const_mul 108) (by norm_num)
    simpa using h.congr' (hev.mono fun _ hy => hy.symm)
  have hgDiv_t : Filter.Tendsto (fun y => gDivW (wReal y))
      (nhdsWithin yStar (Set.Ioi yStar)) (nhds (gDivW 0)) :=
    (continuousOn_gDivW.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))).tendsto.comp hw_t
  have hg1_t : Filter.Tendsto (fun y => gSeries1 (wReal y))
      (nhdsWithin yStar (Set.Ioi yStar)) (nhds (gSeries1 0)) :=
    (hasDerivAt_gSeries1 (by norm_num : |(0 : ℝ)| < 1 / 2)).continuousAt.tendsto.comp hw_t
  have hg2_t : Filter.Tendsto (fun y => gSeries2 (wReal y))
      (nhdsWithin yStar (Set.Ioi yStar)) (nhds (gSeries2 0)) :=
    (hasDerivAt_gSeries2 (by norm_num : |(0 : ℝ)| < 1 / 2)).continuousAt.tendsto.comp hw_t
  have hPhi0 : Filter.Tendsto Phi0 (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
    have h := hgDiv_t.mul hwa_t
    rw [mul_zero] at h
    refine h.congr fun y => ?_
    unfold Phi0; rw [gSeries_eq_mul_gDivW]; ring
  have hPhi1 : Filter.Tendsto Phi1 (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
    have hterm1 := hsw_t.mul hg1_t
    have hterm2 := hgDiv_t.mul (((hwa_t.mul (he_t.div_const 2)).sub (hsw_t.div_const 3)).sub
      (hw_t.div_const 6))
    have h := (hterm1.add hterm2).const_mul (2 * Real.pi)
    simp only [zero_mul, sub_zero, zero_div, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have ha_ne : a2Real y ≠ 0 := (a2Real_pos hy).ne'
    unfold Phi1; rw [gSeries_eq_mul_gDivW]
    field_simp [ha_ne]
  have hPhi2 : Filter.Tendsto Phi2 (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
    have hp1 := ((ha_t.mul (hw_t.sub (tendsto_const_nhds (x := (1 : ℝ))))).mul hw_t).mul hg2_t
    have hp2 := (((he_t.mul hsw_t).div_const 2).add
      (ha_t.mul ((((hw_t.const_mul (2 / 3)).sub (tendsto_const_nhds (x := (1 / 6 : ℝ)))).sub
        (hsw_t.div_const 6))))).mul hg1_t
    have hp3_in := ((hwa_t.mul ((he_t.pow 2).div_const 8)).sub
      (he_t.mul ((hsw_t.div_const 6).add (hw_t.div_const 12)))).add
      (ha_t.mul (((hw_t.const_mul (5 / 72)).add (hsw_t.div_const 18)).sub
        (tendsto_const_nhds (x := (1 / 6 : ℝ)))))
    have hp3 := hgDiv_t.mul hp3_in
    have h := ((hp1.add hp2).add hp3).const_mul (4 * Real.pi ^ 2)
    simp only [zero_mul, mul_zero, zero_div, sub_zero, zero_sub, add_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have ha_ne : a2Real y ≠ 0 := (a2Real_pos hy).ne'
    have hw_ne : wReal y ≠ 0 := (wReal_neg_of_gt_yStar hy).ne
    have hssq : sReal y ^ 2 = 1 - 1 / wReal y := sReal_sq_eq hy
    unfold Phi2
    rw [gSeries_eq_mul_gDivW, hssq]
    field_simp [ha_ne, hw_ne]
  exact ⟨hPhi0, hPhi1, hPhi2⟩

theorem Phi_L_yZero_eq_LPsi_yZero :
    Phi0 yZero - yZero * Phi1 yZero = LPsi yZero := by
  obtain ⟨yMax, hyMax_gt, hyMax_w⟩ := exists_yMax_wReal_in_Ioo
  let I : Set ℝ := Set.Ioo yStar yMax
  have hI_open : IsOpen I := isOpen_Ioo
  have hderiv_Phi : ∀ y ∈ I,
      HasDerivAt Phi0 (Phi1 y) y ∧ HasDerivAt Phi1 (Phi2 y) y ∧ HasDerivAt Phi2 (d3Psi y) y := by
    intro y hy
    let sLoc : ℝ → ℝ := fun t => if yStar < t then sReal t else 0
    let wLoc : ℝ → ℝ := fun t => if yStar < t then wReal t else 1
    have hsLoc_eq : ∀ t, yStar < t → sLoc t = sReal t := fun t ht => if_pos ht
    have hwLoc_eq : ∀ t, yStar < t → wLoc t = wReal t := fun t ht => if_pos ht
    have hsLoc_ev : ∀ t ∈ I, sLoc =ᶠ[nhds t] sReal := fun t ht => by
      filter_upwards [Ioi_mem_nhds ht.1] with x hx; exact if_pos hx
    have hwLoc_ev : ∀ t ∈ I, wLoc =ᶠ[nhds t] wReal := fun t ht => by
      filter_upwards [Ioi_mem_nhds ht.1] with x hx; exact if_pos hx
    have hsLoc_sq : ∀ t : ℝ, sLoc t ^ 2 = 1 - 1 / wLoc t := fun t => by
      by_cases ht : yStar < t
      · simp only [sLoc, wLoc, ht, ↓reduceIte]; exact sReal_sq_eq ht
      · simp [sLoc, wLoc, ht]
    have hw_abs : ∀ t ∈ I, |wReal t| < 1 / 2 := fun t ht =>
      abs_lt.mpr ⟨(hyMax_w t ht).1, lt_trans (hyMax_w t ht).2 (by norm_num)⟩
    have hPF := hasDerivAt3_div_a2_real
      (a := a2Real) (e := e2_3Real) (s := sLoc) (w := wLoc)
      (U0 := fun t => gSeries (wLoc t)) (U1 := fun t => gSeries1 (wLoc t))
      (U2 := fun t => gSeries2 (wLoc t)) (U3 := fun t => gSeries3 (wLoc t))
      (ha_ne := (a2Real_pos hy.1).ne')
      (hw_ne := by rw [hwLoc_eq y hy.1]; exact (wReal_neg_of_gt_yStar hy.1).ne)
      (hs_sq := hsLoc_sq)
      (I := I) (hI := hI_open.mem_nhds hy)
      (ha_ne_I := fun t ht => (a2Real_pos ht.1).ne')
      (hw_ne_I := fun t ht => by rw [hwLoc_eq t ht.1]; exact (wReal_neg_of_gt_yStar ht.1).ne)
      (hda := fun t ht => by
        simpa [hsLoc_eq t ht.1] using hasDerivAt_a2Real_of_gt_yStar ht.1)
      (hde := fun t ht => by
        simpa [hsLoc_eq t ht.1] using hasDerivAt_e2_3Real_of_gt_yStar ht.1)
      (hds := fun t ht => by
        rw [hwLoc_eq t ht.1]
        exact (hasDerivAt_sReal_of_gt_yStar ht.1).congr_of_eventuallyEq (hsLoc_ev t ht))
      (hdw := fun t ht => by
        rw [hsLoc_eq t ht.1, hwLoc_eq t ht.1]
        exact (hasDerivAt_wReal_of_gt_yStar ht.1).congr_of_eventuallyEq (hwLoc_ev t ht))
      (hdU0 := fun t ht => by
        have hw' : HasDerivAt wLoc (-2 * Real.pi * (-a2Real t * sLoc t * wLoc t)) t := by
          rw [hsLoc_eq t ht.1, hwLoc_eq t ht.1]
          exact (hasDerivAt_wReal_of_gt_yStar ht.1).congr_of_eventuallyEq (hwLoc_ev t ht)
        have hcomp := (hasDerivAt_gSeries (by rw [hwLoc_eq t ht.1]; exact hw_abs t ht)).comp t hw'
        exact hcomp)
      (hdU1 := fun t ht => by
        have hw' : HasDerivAt wLoc (-2 * Real.pi * (-a2Real t * sLoc t * wLoc t)) t := by
          rw [hsLoc_eq t ht.1, hwLoc_eq t ht.1]
          exact (hasDerivAt_wReal_of_gt_yStar ht.1).congr_of_eventuallyEq (hwLoc_ev t ht)
        exact (hasDerivAt_gSeries1 (by rw [hwLoc_eq t ht.1]; exact hw_abs t ht)).comp t hw')
      (hdU2 := fun t ht => by
        have hw' : HasDerivAt wLoc (-2 * Real.pi * (-a2Real t * sLoc t * wLoc t)) t := by
          rw [hsLoc_eq t ht.1, hwLoc_eq t ht.1]
          exact (hasDerivAt_wReal_of_gt_yStar ht.1).congr_of_eventuallyEq (hwLoc_ev t ht)
        exact (hasDerivAt_gSeries2 (by rw [hwLoc_eq t ht.1]; exact hw_abs t ht)).comp t hw')
    have hF0_ev : Phi0 =ᶠ[nhds y] (fun t => gSeries (wLoc t) / a2Real t) := by
      filter_upwards [Ioi_mem_nhds hy.1] with t ht
      simp only [Phi0, hwLoc_eq t ht]
    have hF1_ev : Phi1 =ᶠ[nhds y] (fun t =>
        2 * Real.pi * (sLoc t * wLoc t * gSeries1 (wLoc t) +
          gSeries (wLoc t) * (e2_3Real t / (2 * a2Real t) - sLoc t / 3 - 1 / 6))) := by
      filter_upwards [Ioi_mem_nhds hy.1] with t ht
      simp only [Phi1, hsLoc_eq t ht, hwLoc_eq t ht]
    have hF2_ev : Phi2 =ᶠ[nhds y] (fun t =>
        4 * Real.pi ^ 2 * (
          a2Real t * sLoc t ^ 2 * wLoc t ^ 2 * gSeries2 (wLoc t) +
          (e2_3Real t * sLoc t * wLoc t / 2 +
            a2Real t * (2 / 3 * wLoc t - 1 / 6 - wLoc t * sLoc t / 6)) * gSeries1 (wLoc t) +
          gSeries (wLoc t) * (e2_3Real t ^ 2 / (8 * a2Real t) - e2_3Real t * (sLoc t / 6 + 1 / 12) +
            a2Real t * (5 / 72 + sLoc t / 18 - 1 / (6 * wLoc t))))) := by
      filter_upwards [Ioi_mem_nhds hy.1] with t ht
      simp only [Phi2, hsLoc_eq t ht, hwLoc_eq t ht]
    have hd0 : HasDerivAt Phi0 (Phi1 y) y := by
      have h := hPF.1.congr_of_eventuallyEq hF0_ev
      simpa only [Phi1, hsLoc_eq y hy.1, hwLoc_eq y hy.1] using h
    have hd1 : HasDerivAt Phi1 (Phi2 y) y := by
      have h := hPF.2.1.congr_of_eventuallyEq hF1_ev
      simpa only [Phi2, hsLoc_eq y hy.1, hwLoc_eq y hy.1] using h
    have hd2 : HasDerivAt Phi2 (d3Psi y) y := by
      have h := hPF.2.2.congr_of_eventuallyEq hF2_ev
      refine h.congr_deriv ?_
      rw [hsLoc_eq y hy.1, hwLoc_eq y hy.1,
        picardFuchs_gSeries (hw_abs y hy) (wReal_neg_of_gt_yStar hy.1).ne,
        d3Psi_eq_neg_eight_pi_cube hy.1]
      ring
    exact ⟨hd0, hd1, hd2⟩
  have heq_of_zero : ∀ {f : ℝ → ℝ}, (∀ t ∈ I, HasDerivAt f 0 t) →
      ∀ x ∈ I, ∀ y ∈ I, f x = f y := by
    intro f hf x hx y hy
    wlog hlt : x < y generalizing x y
    · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
      · rfl
      · exact (this y hy x hx hgt).symm
    have hcont : ContinuousOn f (Set.Icc x y) := fun t ht =>
      (hf t ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hy.2⟩).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt f 0 t := fun t ht =>
      hf t ⟨lt_trans hx.1 ht.1, lt_trans ht.2 hy.2⟩
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont hdiff
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have h0 : (f y - f x) / (y - x) = 0 := hc.symm
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hne)).symm
  let H2 : ℝ → ℝ := fun y => Phi2 y - d2Psi y
  have hH2_deriv : ∀ y ∈ I, HasDerivAt H2 0 y := fun y hy => by
    have h1 := (hderiv_Phi y hy).2.2
    have h2 := hasDerivAt_d2Psi (lt_trans yStar_pos hy.1)
    exact (h1.sub h2).congr_deriv (sub_self _)
  have hH2_const : ∀ x ∈ I, ∀ y ∈ I, H2 x = H2 y := heq_of_zero hH2_deriv
  have hH2_tendsto : Filter.Tendsto H2 (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
    have h1 := Phi_tendsto_zero_at_yStar.2.2
    have h2 : Filter.Tendsto d2Psi (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
      rw [← d2Psi_yStar_eq_zero]
      exact (hasDerivAt_d2Psi yStar_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [H2] using h1.sub h2
  have hH2_zero : ∀ y ∈ I, H2 y = 0 := by
    intro y hy
    have hev : ∀ᶠ x in nhdsWithin yStar (Set.Ioi yStar), H2 x = H2 y := by
      have hmem : Set.Ioo yStar yMax ∈ nhdsWithin yStar (Set.Ioi yStar) := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        refine ⟨Set.Iio yMax, Iio_mem_nhds (lt_trans yStar_lt_yZero hyMax_gt), fun x hx => ⟨hx.2, hx.1⟩⟩
      filter_upwards [hmem] with x hx
      exact hH2_const x hx y hy
    have hconst_t : Filter.Tendsto H2 (nhdsWithin yStar (Set.Ioi yStar)) (nhds (H2 y)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ hx => hx.symm)
    have : (nhdsWithin yStar (Set.Ioi yStar)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique hconst_t hH2_tendsto
  let LH : ℝ → ℝ := fun y => (Phi0 y - y * Phi1 y) - LPsi y
  have hLH_deriv : ∀ y ∈ I, HasDerivAt LH 0 y := fun y hy => by
    have h0 := (hderiv_Phi y hy).1
    have h1 := (hderiv_Phi y hy).2.1
    have hL := hasDerivAt_LPsi (lt_trans yStar_pos hy.1)
    have hsub := (h0.sub ((hasDerivAt_id y).mul h1)).sub hL
    refine hsub.congr_deriv ?_
    have h20 : Phi2 y - d2Psi y = 0 := hH2_zero y hy
    simp only [id_eq]
    linear_combination -y * h20
  have hLH_const : ∀ x ∈ I, ∀ y ∈ I, LH x = LH y := heq_of_zero hLH_deriv
  have hLH_tendsto : Filter.Tendsto LH (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
    have h0 := Phi_tendsto_zero_at_yStar.1
    have h1 := Phi_tendsto_zero_at_yStar.2.1
    have hid : Filter.Tendsto (fun y : ℝ => y) (nhdsWithin yStar (Set.Ioi yStar)) (nhds yStar) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hL : Filter.Tendsto LPsi (nhdsWithin yStar (Set.Ioi yStar)) (nhds 0) := by
      rw [← LPsi_yStar_eq_zero]
      exact (hasDerivAt_LPsi yStar_pos).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [LH] using (h0.sub (hid.mul h1)).sub hL
  have hy0_mem : yZero ∈ I := ⟨yStar_lt_yZero, hyMax_gt⟩
  have hLH_yZero : LH yZero = 0 := by
    have hev : ∀ᶠ x in nhdsWithin yStar (Set.Ioi yStar), LH x = LH yZero := by
      have hmem : Set.Ioo yStar yMax ∈ nhdsWithin yStar (Set.Ioi yStar) := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        refine ⟨Set.Iio yMax, Iio_mem_nhds (lt_trans yStar_lt_yZero hyMax_gt), fun x hx => ⟨hx.2, hx.1⟩⟩
      filter_upwards [hmem] with x hx
      exact hLH_const x hx yZero hy0_mem
    have hconst_t : Filter.Tendsto LH (nhdsWithin yStar (Set.Ioi yStar)) (nhds (LH yZero)) :=
      tendsto_const_nhds.congr' (hev.mono fun _ hx => hx.symm)
    have : (nhdsWithin yStar (Set.Ioi yStar)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique hconst_t hLH_tendsto
  dsimp only [LH] at hLH_yZero
  linarith

/-! ### Part 4: Final theorem `main_proof` -/

theorem main_proof :
    HasSum (fun k : ℕ => OMA.S_arxiv_2506_01870.term (k + 1))
      (320 * (11 / 3 * Real.sqrt 33 * LNeg11 - 27 * LNeg3)) := by
  set w0 := wReal yZero
  set s0 := sReal yZero
  set a0 := a2Real yZero
  set e0 := e2_3Real yZero
  have hw0_abs : |w0| < 1 / 2 :=
    abs_lt.mpr ⟨wReal_gt_neg_half_on_Ioc yStar_lt_yZero le_rfl,
      lt_trans (wReal_neg_of_gt_yStar yStar_lt_yZero) (by norm_num)⟩
  have hA_coeff : 64 * Real.sqrt 33 * s0 = 91 * Real.sqrt 33 + 891 := by
    dsimp only [s0]; rw [sReal_yZero_eq]
    have hsq33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq33]; ring
  have hB_coeff : 64 * Real.sqrt 33 *
      ((e0 - 1 / (Real.pi * yZero)) / (2 * a0) - s0 / 3 - 1 / 6) =
      -(33 * Real.sqrt 33 + 225) := by
    have he := e2_3Real_sub_inv_div_a2Real_yZero
    have hdiv2 : (e0 - 1 / (Real.pi * yZero)) / (2 * a0) = (11 + 3 * Real.sqrt 33) / 88 := by
      calc (e0 - 1 / (Real.pi * yZero)) / (2 * a0)
          = ((e0 - 1 / (Real.pi * yZero)) / a0) / 2 := by ring
        _ = ((11 + 3 * Real.sqrt 33) / 44) / 2 := by rw [he]
        _ = (11 + 3 * Real.sqrt 33) / 88 := by ring
    rw [hdiv2]
    dsimp only [s0]; rw [sReal_yZero_eq]
    have hsq33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
    ring_nf; rw [hsq33]; ring
  have hsum_val : (91 * Real.sqrt 33 + 891) * (w0 * gSeries1 w0) +
      (-(33 * Real.sqrt 33 + 225)) * gSeries w0 =
      320 * (11 / 3 * Real.sqrt 33 * LNeg11 - 27 * LNeg3) := by
    rw [← hA_coeff, ← hB_coeff, ← LPsi_yZero_eq, ← Phi_L_yZero_eq_LPsi_yZero]
    unfold Phi0 Phi1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have ha0_ne : a0 ≠ 0 := (a2Real_pos yStar_lt_yZero).ne'
    have hy0_ne : yZero ≠ 0 := yZero_pos.ne'
    have h3_11 : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hpref : -192 * Real.sqrt 3 / Real.pi * (-2 * Real.pi * yZero) = 64 * Real.sqrt 33 := by
      unfold yZero
      field_simp [hpi]
      linear_combination 384 * h3_11
    have hcancel : gSeries w0 / a0 - yZero * (2 * Real.pi * (s0 * w0 * gSeries1 w0 +
        gSeries w0 * (e0 / (2 * a0) - s0 / 3 - 1 / 6))) =
        -2 * Real.pi * yZero * (s0 * (w0 * gSeries1 w0) +
          ((e0 - 1 / (Real.pi * yZero)) / (2 * a0) - s0 / 3 - 1 / 6) * gSeries w0) := by
      field_simp [hpi, ha0_ne, hy0_ne]; ring
    rw [hcancel]
    calc 64 * Real.sqrt 33 * s0 * (w0 * gSeries1 w0) +
          64 * Real.sqrt 33 * ((e0 - 1 / (Real.pi * yZero)) / (2 * a0) - s0 / 3 - 1 / 6) * gSeries w0
        = 64 * Real.sqrt 33 * (s0 * (w0 * gSeries1 w0) +
            ((e0 - 1 / (Real.pi * yZero)) / (2 * a0) - s0 / 3 - 1 / 6) * gSeries w0) := by ring
      _ = (-192 * Real.sqrt 3 / Real.pi * (-2 * Real.pi * yZero)) * (s0 * (w0 * gSeries1 w0) +
            ((e0 - 1 / (Real.pi * yZero)) / (2 * a0) - s0 / 3 - 1 / 6) * gSeries w0) := by rw [hpref]
      _ = -192 * Real.sqrt 3 / Real.pi * (-2 * Real.pi * yZero * (s0 * (w0 * gSeries1 w0) +
            ((e0 - 1 / (Real.pi * yZero)) / (2 * a0) - s0 / 3 - 1 / 6) * gSeries w0)) := by ring
  have h1 : HasSum (fun k : ℕ => ((k : ℝ) + 1) * cCoeff (k + 1) * w0 ^ (k + 1)) (w0 * gSeries1 w0) := by
    have hs := ((summable_gSeries1 hw0_abs).hasSum.mul_left w0)
    refine hs.congr_fun fun k => ?_
    rw [pow_succ']; ring
  have h2 : HasSum (fun k : ℕ => cCoeff (k + 1) * w0 ^ (k + 1)) (gSeries w0) :=
    (summable_gSeries hw0_abs).hasSum
  have htot := (h1.mul_left (91 * Real.sqrt 33 + 891)).add
    (h2.mul_left (-(33 * Real.sqrt 33 + 225)))
  rw [hsum_val] at htot
  refine htot.congr_fun fun k => ?_
  unfold OMA.S_arxiv_2506_01870.term cCoeff
  have hw0_108 : (32 * (91 * Real.sqrt 33 - 523)) ^ (k + 1) = (108 : ℝ) ^ (k + 1) * w0 ^ (k + 1) := by
    rw [← mul_pow, ← wReal_yZero_eq]
  rw [hw0_108]
  push_cast
  ring
end

end Arxiv2506_01870

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_01870.main :=
  Arxiv2506_01870.main_proof
