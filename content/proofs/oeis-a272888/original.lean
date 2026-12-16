import OMAStatements.S_oeis_a272888

-- Problem: A272888 (n = w^2 + x^2 + y^2 + z^2 with w * (x^2 + 8 y^2 - z^2) a square, z > 0)
-- Upstream: statements/oeis-a272888.lean (declaration OMA.S_oeis_a272888.main)
-- Credit: the disproof and its checker are from the previous proof.
--
-- Disproof. The statement says a(n) = 1 only for n in {1, 7, 39, 63, 87, 5116} or
-- n = 2^(4k+2) * m with m in {1, 7}. But a(81856) = 1, with the single tuple (260, 36, 36, 108),
-- and 81856 = 16 * 5116 = 2^6 * 1279 is in neither family.
--
-- Uniqueness: 81856 = 0 mod 8 forces w, x, y, z all even, and so does 81856 / 4 = 20464, so
-- every tuple is 4 times a tuple for 5116 (the square condition is unchanged, as it scales by
-- 64). For 5116 = 4 mod 8 the four numbers share a parity, and a kernel-checked search over
-- w, x, y < 72 of that parity (one slice per w) leaves only (65, 9, 9, 27). Non-squares are
-- certified by k^2 < m < (k + 1)^2.

namespace A272888

open OMA.S_oeis_a272888

/-! ### Squares modulo 8 -/

lemma sq8 (a : ℕ) : ∃ t r, a ^ 2 = 8 * t + r ∧ (a % 2 = 1 → r = 1) ∧ (a % 2 = 0 → r = 0 ∨ r = 4) := by
  obtain ⟨q, hq | hq | hq | hq⟩ : ∃ q, a = 4 * q ∨ a = 4 * q + 1 ∨ a = 4 * q + 2 ∨ a = 4 * q + 3 :=
    ⟨a / 4, by omega⟩
  · exact ⟨2 * q * q, 0, by subst hq; ring, by omega, by omega⟩
  · exact ⟨2 * q * q + q, 1, by subst hq; ring, by omega, by omega⟩
  · exact ⟨2 * q * q + 2 * q, 4, by subst hq; ring, by omega, by omega⟩
  · exact ⟨2 * q * q + 3 * q + 1, 1, by subst hq; ring, by omega, by omega⟩

/-- Four squares summing to a multiple of 8 are all even. -/
lemma all_even (a b c d M : ℕ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 8 * M) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 := by
  obtain ⟨t1, r1, e1, o1, v1⟩ := sq8 a
  obtain ⟨t2, r2, e2, o2, v2⟩ := sq8 b
  obtain ⟨t3, r3, e3, o3, v3⟩ := sq8 c
  obtain ⟨t4, r4, e4, o4, v4⟩ := sq8 d
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
  first
    | exact ⟨ha, hb, hc, hd⟩
    | (exfalso
       have q1 := o1; have q2 := o2; have q3 := o3; have q4 := o4
       have p1 := v1; have p2 := v2; have p3 := v3; have p4 := v4
       rw [ha] at q1 p1; rw [hb] at q2 p2; rw [hc] at q3 p3; rw [hd] at q4 p4
       omega)

/-- Four squares summing to `4 mod 8` all have the same parity. -/
lemma same_parity (a b c d M : ℕ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 8 * M + 4) :
    a % 2 = b % 2 ∧ a % 2 = c % 2 ∧ a % 2 = d % 2 := by
  obtain ⟨t1, r1, e1, o1, v1⟩ := sq8 a
  obtain ⟨t2, r2, e2, o2, v2⟩ := sq8 b
  obtain ⟨t3, r3, e3, o3, v3⟩ := sq8 c
  obtain ⟨t4, r4, e4, o4, v4⟩ := sq8 d
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
  rcases Nat.mod_two_eq_zero_or_one d with hd | hd <;>
  (have q1 := o1; have q2 := o2; have q3 := o3; have q4 := o4
   have p1 := v1; have p2 := v2; have p3 := v3; have p4 := v4
   rw [ha] at q1 p1; rw [hb] at q2 p2; rw [hc] at q3 p3; rw [hd] at q4 p4
   refine ⟨?_, ?_, ?_⟩ <;> omega)

/-! ### The search at `n = 5116` -/

/-- One binary step of a candidate integer square root. -/
def bstep (r w b : ℕ) : ℕ := cond (Nat.ble ((w + b) * (w + b)) r) (w + b) w

def bs7 (r : ℕ) : ℕ :=
  bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r 0 64) 32) 16) 8) 4) 2) 1

def bs12 (r : ℕ) : ℕ :=
  bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r
    (bstep r (bstep r 0 2048) 1024) 512) 256) 128) 64) 32) 16) 8) 4) 2) 1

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

def g (w x y z : ℕ) : Bool :=
  (Nat.blt (x * x + 8 * (y * y)) (z * z) && Nat.blt 0 w) ||
    notSqB (bs12 (w * (x * x + 8 * (y * y) - z * z))) (w * (x * x + 8 * (y * y) - z * z)) ||
    (Nat.beq w 65 && Nat.beq x 9 && Nat.beq y 9 && Nat.beq z 27)

def f2 (w x y r k : ℕ) : Bool := notSqB k r || (Nat.beq (k * k) r && g w x y k)

def f (w x y s : ℕ) : Bool := cond (Nat.blt s 5116) (f2 w x y (5116 - s) (bs7 (5116 - s))) true

/-- All `x, y < 72` of parity `p`, for `w = p + 2 i`. -/
def chkW (p i : ℕ) : Bool :=
  (List.range 36).all fun j => (List.range 36).all fun l =>
    f (p + 2 * i) (p + 2 * j) (p + 2 * l)
      ((p + 2 * i) * (p + 2 * i) + (p + 2 * j) * (p + 2 * j) + (p + 2 * l) * (p + 2 * l))









































































set_option maxHeartbeats 400000000 in
lemma chk_all (p i : ℕ) (hp : p < 2) (hi : i < 36) : chkW p i = true := by
  interval_cases p <;> interval_cases i <;> decide +kernel

lemma f_true (w x y : ℕ) (hw : w < 72) (hx : x < 72) (hy : y < 72)
    (hpx : w % 2 = x % 2) (hpy : w % 2 = y % 2) :
    f w x y (w * w + x * x + y * y) = true := by
  have h := chk_all (w % 2) (w / 2) (by omega) (by omega)
  unfold chkW at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h2 := h (x / 2) (by omega) (y / 2) (by omega)
  have ew : w % 2 + 2 * (w / 2) = w := by omega
  have ex : w % 2 + 2 * (x / 2) = x := by omega
  have ey : w % 2 + 2 * (y / 2) = y := by omega
  rw [ew, ex, ey] at h2
  exact h2

lemma lt72 (a : ℕ) (h : a * a ≤ 5116) : a < 72 := by
  by_contra hh
  have := Nat.mul_le_mul (not_lt.1 hh) (not_lt.1 hh)
  omega

/-- The only admissible tuple for `n = 5116`. -/
lemma only5116 (w x y z : ℕ) (hz : 0 < z)
    (hsq : IsSquare ((w : ℤ) * ((x : ℤ) ^ 2 + 8 * (y : ℤ) ^ 2 - (z : ℤ) ^ 2)))
    (hsum : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 5116) :
    w = 65 ∧ x = 9 ∧ y = 9 ∧ z = 27 := by
  obtain ⟨p1, p2, p3⟩ := same_parity w x y z 639 (by omega)
  have hsum' : w * w + x * x + y * y + z * z = 5116 := by rw [← hsum]; ring
  have hzz : 1 * 1 ≤ z * z := Nat.mul_le_mul hz hz
  have hw := lt72 w (by omega)
  have hx := lt72 x (by omega)
  have hy := lt72 y (by omega)
  have hf := f_true w x y hw hx hy p1 p2
  have hs : w * w + x * x + y * y < 5116 := by omega
  have hr : 5116 - (w * w + x * x + y * y) = z * z := by omega
  unfold f at hf
  have hblt : Nat.blt (w * w + x * x + y * y) 5116 = true := Nat.ble_eq_true_of_le hs
  rw [hblt, cond_true, hr] at hf
  unfold f2 at hf
  rw [Bool.or_eq_true] at hf
  rcases hf with hf | hf
  · exact (notSq_sound _ _ z hf rfl).elim
  · rw [Bool.and_eq_true] at hf
    obtain ⟨hb, hg⟩ := hf
    have hbz : bs7 (z * z) = z := Nat.mul_self_inj.1 (Nat.eq_of_beq_eq_true hb)
    rw [hbz] at hg
    unfold g at hg
    rw [Bool.or_eq_true, Bool.or_eq_true] at hg
    rcases hg with (h1 | h1) | h1
    · exfalso
      rw [Bool.and_eq_true] at h1
      have a1 : x * x + 8 * (y * y) < z * z := Nat.le_of_ble_eq_true h1.1
      have a2 : 0 < w := Nat.le_of_ble_eq_true h1.2
      have hneg : (w : ℤ) * ((x : ℤ) ^ 2 + 8 * (y : ℤ) ^ 2 - (z : ℤ) ^ 2) < 0 := by
        have b1 : (x : ℤ) ^ 2 + 8 * (y : ℤ) ^ 2 - (z : ℤ) ^ 2 < 0 := by
          have : ((x * x + 8 * (y * y) : ℕ) : ℤ) < ((z * z : ℕ) : ℤ) := by exact_mod_cast a1
          push_cast at this
          linarith
        have b2 : (0 : ℤ) < (w : ℤ) := by exact_mod_cast a2
        exact mul_neg_of_pos_of_neg b2 b1
      exact absurd hsq.nonneg (not_le.2 hneg)
    · exfalso
      obtain ⟨r, hr'⟩ := hsq
      obtain ⟨u, hu | hu⟩ := Int.eq_nat_or_neg r
      all_goals
        have hm : u * u = w * (x * x + 8 * (y * y) - z * z) := by
          rcases Nat.lt_or_ge (x * x + 8 * (y * y)) (z * z) with hlt | hge
          · have e0 : x * x + 8 * (y * y) - z * z = 0 := by omega
            rw [e0, Nat.mul_zero]
            have hnn : (0 : ℤ) ≤ (w : ℤ) * ((x : ℤ) ^ 2 + 8 * (y : ℤ) ^ 2 - (z : ℤ) ^ 2) := by
              rw [hr']; exact mul_self_nonneg r
            have b1 : (x : ℤ) ^ 2 + 8 * (y : ℤ) ^ 2 - (z : ℤ) ^ 2 < 0 := by
              have : ((x * x + 8 * (y * y) : ℕ) : ℤ) < ((z * z : ℕ) : ℤ) := by exact_mod_cast hlt
              push_cast at this
              linarith
            have hw0 : (w : ℤ) ≤ 0 := by
              by_contra hpos
              exact absurd hnn (not_le.2 (mul_neg_of_pos_of_neg (not_le.1 hpos) b1))
            have hw0' : w = 0 := by omega
            have hr0 : r * r = 0 := by rw [← hr', hw0']; simp
            have : r = 0 := by simpa using hr0
            have hu0 : u = 0 := by omega
            rw [hu0]
          · have : ((u * u : ℕ) : ℤ) = ((w * (x * x + 8 * (y * y) - z * z) : ℕ) : ℤ) := by
              rw [Nat.cast_mul w, Nat.cast_sub hge]
              push_cast
              rw [hu] at hr'
              linarith [hr']
            exact_mod_cast this
        exact notSq_sound _ _ u h1 hm
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h1
      exact ⟨Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2, Nat.eq_of_beq_eq_true e3,
        Nat.eq_of_beq_eq_true e4⟩

/-! ### Descent from `81856 = 16 * 5116` -/

lemma isSquare_of_64 (m : ℤ) (h : IsSquare (64 * m)) : IsSquare m := by
  obtain ⟨r, hr⟩ := h
  have h8 : (8 : ℤ) ∣ r := by
    have : (8 : ℤ) ^ 2 ∣ r ^ 2 := ⟨m, by rw [sq r, ← hr]; ring⟩
    exact (Int.pow_dvd_pow_iff (by norm_num)).1 this
  obtain ⟨u, rfl⟩ := h8
  exact ⟨u, by linarith [hr]⟩

lemma only (w x y z : ℕ) (h : P 81856 w x y z) : w = 260 ∧ x = 36 ∧ y = 36 ∧ z = 108 := by
  obtain ⟨hz, hsq, hsum⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := all_even w x y z 10232 (by omega)
  obtain ⟨w1, rfl⟩ : ∃ k, w = 2 * k := ⟨w / 2, by omega⟩
  obtain ⟨x1, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
  obtain ⟨y1, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
  obtain ⟨z1, rfl⟩ : ∃ k, z = 2 * k := ⟨z / 2, by omega⟩
  have hsum1 : w1 ^ 2 + x1 ^ 2 + y1 ^ 2 + z1 ^ 2 = 20464 := by
    have : 4 * (w1 ^ 2 + x1 ^ 2 + y1 ^ 2 + z1 ^ 2) = 81856 := by rw [← hsum]; ring
    omega
  obtain ⟨b1, b2, b3, b4⟩ := all_even w1 x1 y1 z1 2558 (by omega)
  obtain ⟨w2, rfl⟩ : ∃ k, w1 = 2 * k := ⟨w1 / 2, by omega⟩
  obtain ⟨x2, rfl⟩ : ∃ k, x1 = 2 * k := ⟨x1 / 2, by omega⟩
  obtain ⟨y2, rfl⟩ : ∃ k, y1 = 2 * k := ⟨y1 / 2, by omega⟩
  obtain ⟨z2, rfl⟩ : ∃ k, z1 = 2 * k := ⟨z1 / 2, by omega⟩
  have hsum2 : w2 ^ 2 + x2 ^ 2 + y2 ^ 2 + z2 ^ 2 = 5116 := by
    have : 4 * (w2 ^ 2 + x2 ^ 2 + y2 ^ 2 + z2 ^ 2) = 20464 := by rw [← hsum1]; ring
    omega
  have hsq2 : IsSquare ((w2 : ℤ) * ((x2 : ℤ) ^ 2 + 8 * (y2 : ℤ) ^ 2 - (z2 : ℤ) ^ 2)) := by
    apply isSquare_of_64
    have e : (64 : ℤ) * ((w2 : ℤ) * ((x2 : ℤ) ^ 2 + 8 * (y2 : ℤ) ^ 2 - (z2 : ℤ) ^ 2)) =
        ((2 * (2 * w2) : ℕ) : ℤ) * ((((2 * (2 * x2) : ℕ) : ℤ)) ^ 2 +
          8 * (((2 * (2 * y2) : ℕ) : ℤ)) ^ 2 - (((2 * (2 * z2) : ℕ) : ℤ)) ^ 2) := by
      push_cast; ring
    rw [e]; exact hsq
  obtain ⟨e1, e2, e3, e4⟩ := only5116 w2 x2 y2 z2 (by omega) hsq2 hsum2
  subst e1; subst e2; subst e3; subst e4
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma a_eq : a 81856 = 1 := by
  have hset : {t : ℕ × ℕ × ℕ × ℕ | P 81856 t.1 t.2.1 t.2.2.1 t.2.2.2} =
      {((260 : ℕ), (36 : ℕ), (36 : ℕ), (108 : ℕ))} := by
    ext ⟨w, x, y, z⟩
    constructor
    · intro h
      obtain ⟨e1, e2, e3, e4⟩ := only w x y z h
      subst e1; subst e2; subst e3; subst e4
      rfl
    · intro h
      obtain ⟨e1, e2, e3, e4⟩ : w = 260 ∧ x = 36 ∧ y = 36 ∧ z = 108 := by
        simpa [Prod.ext_iff] using h
      subst e1; subst e2; subst e3; subst e4
      exact ⟨by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  unfold a
  rw [hset, Set.ncard_singleton]

end A272888

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272888.main) := by
  intro h
  obtain ⟨-, h2⟩ := h 81856 (by norm_num)
  rcases h2 A272888.a_eq with h3 | ⟨k, m, hm, hk⟩
  · exact absurd h3 (by decide)
  · have hk4 : k < 4 := by
      by_contra hge
      have h16 : 2 ^ (4 * 4 + 2) ≤ 2 ^ (4 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp at hm
        · exact h0
      have : 2 ^ (4 * 4 + 2) * 1 ≤ 2 ^ (4 * k + 2) * m := Nat.mul_le_mul h16 hm1
      norm_num at this
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    interval_cases k <;> rcases hm with rfl | rfl <;> omega
