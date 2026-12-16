import OMAStatements.S_oeis_a272977

-- Problem: A272977 (representations n = x^2 + y^2 + z^2 + w^2 with 3 x^2 y + z^2 w a square)
-- Upstream: statements/oeis-a272977.lean (declaration OMA.S_oeis_a272977.main)
-- Credit: @Coglizer
--
-- Disproof. The statement says a(n) = 1 only for n in a finite list or n = 16^k * m with m in a
-- second finite list. But a(13884) = 1: the only admissible tuple is (x, y, z, w) =
-- (41, 51, 41, -89), where 41^2 + 51^2 + 41^2 + 89^2 = 13884 and
-- 3 * 41^2 * 51 - 41^2 * 89 = 107584 = 328^2, while 13884 is in neither list.
--
-- Uniqueness is a finite search. Since 13884 = 0 mod 4, the four numbers share a parity, so the
-- search runs over x < 118, z <= x and y < 118 of that parity (one kernel-checked slice per x).
-- Non-squares are certified by k^2 < m < (k + 1)^2, so no square-root correctness is needed.

namespace A272977

open OMA.S_oeis_a272977

/-- One binary step of an integer square root. -/
def bstep (r w b : ℕ) : ℕ := cond (Nat.ble ((w + b) * (w + b)) r) (w + b) w

/-- Candidate square root, 7 binary steps. Used only through certificates. -/
def bs7 (r : ℕ) : ℕ :=
  bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r 0 64) 32) 16) 8) 4) 2) 1

/-- Candidate square root, 12 binary steps. Used only through certificates. -/
def bs12 (r : ℕ) : ℕ :=
  bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r (bstep r
    (bstep r (bstep r 0 2048) 1024) 512) 256) 128) 64) 32) 16) 8) 4) 2) 1

/-- Certificate that `m` is not a square: `k ^ 2 < m < (k + 1) ^ 2`. -/
def notSqB (k m : ℕ) : Bool := Nat.blt (k * k) m && Nat.blt m ((k + 1) * (k + 1))

def g2 (x y z w p q : ℕ) : Bool :=
  notSqB (bs12 (p + q)) (p + q) &&
    (Nat.blt p q || notSqB (bs12 (p - q)) (p - q) ||
      (Nat.beq x 41 && Nat.beq y 51 && Nat.beq z 41 && Nat.beq w 89))

def f2 (x y z r k : ℕ) : Bool :=
  notSqB k r || (Nat.beq (k * k) r && g2 x y z k (3 * x * x * y) (z * z * k))

def f1 (x y z s : ℕ) : Bool :=
  cond (Nat.blt s 13884) (f2 x y z (13884 - s) (bs7 (13884 - s))) true

/-- All `z ≤ x` and `y < 118` with the parity of `x`. -/
def chk (x : ℕ) : Bool :=
  (List.range ((x - x % 2) / 2 + 1)).all fun i => (List.range 59).all fun j =>
    f1 x (x % 2 + 2 * j) (x % 2 + 2 * i)
      (x * x + (x % 2 + 2 * j) * (x % 2 + 2 * j) + (x % 2 + 2 * i) * (x % 2 + 2 * i))

/-- `chk x` for all `x < 118`, in four kernel-checked chunks of similar cost. -/
lemma k0 : ∀ x ∈ Finset.Ico 0 59, chk x = true := by decide +kernel

lemma k1 : ∀ x ∈ Finset.Ico 59 84, chk x = true := by decide +kernel

lemma k2 : ∀ x ∈ Finset.Ico 84 102, chk x = true := by decide +kernel

lemma k3 : ∀ x ∈ Finset.Ico 102 118, chk x = true := by decide +kernel

lemma chk_all : ∀ x < 118, chk x = true := fun x hx =>
  if a : x < 59 then k0 x (Finset.mem_Ico.2 ⟨x.zero_le, a⟩)
  else if b : x < 84 then k1 x (Finset.mem_Ico.2 ⟨by omega, b⟩)
  else if c : x < 102 then k2 x (Finset.mem_Ico.2 ⟨by omega, c⟩)
  else k3 x (Finset.mem_Ico.2 ⟨by omega, hx⟩)

lemma blt_lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

lemma lt_blt {a b : ℕ} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

lemma notSq_sound (k m : ℕ) (h : notSqB k m = true) : ¬ IsSquare ((m : ℕ) : ℤ) := by
  unfold notSqB at h
  rw [Bool.and_eq_true] at h
  have h1 := blt_lt h.1
  have h2 := blt_lt h.2
  rintro ⟨r, hr⟩
  obtain ⟨u, hu | hu⟩ := Int.eq_nat_or_neg r
  all_goals
    have hm : m = u * u := by
      have : ((m : ℕ) : ℤ) = ((u * u : ℕ) : ℤ) := by rw [hr, hu]; push_cast; ring
      exact_mod_cast this
    rw [hm] at h1 h2
    have a1 : k < u := by
      by_contra hh
      have := Nat.mul_le_mul (not_lt.1 hh) (not_lt.1 hh)
      omega
    have a2 : u < k + 1 := by
      by_contra hh
      have := Nat.mul_le_mul (not_lt.1 hh) (not_lt.1 hh)
      omega
    omega

lemma sqmod (a : ℕ) : ∃ t, a * a = 4 * t + a % 2 := by
  obtain ⟨q, hq | hq⟩ : ∃ q, a = 2 * q ∨ a = 2 * q + 1 := ⟨a / 2, by omega⟩
  · exact ⟨q * q, by subst hq; have : 2 * q % 2 = 0 := by omega
                     rw [this]; ring⟩
  · exact ⟨q * q + q, by subst hq; have : (2 * q + 1) % 2 = 1 := by omega
                         rw [this]; ring⟩

lemma chk_sound (x y z : ℕ) (hx : x < 118) (hy : y < 118) (hz : z ≤ x)
    (hpy : x % 2 = y % 2) (hpz : x % 2 = z % 2) :
    f1 x y z (x * x + y * y + z * z) = true := by
  have h := chk_all x hx
  unfold chk at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h2 := h (z / 2) (by omega) (y / 2) (by omega)
  have ey : x % 2 + 2 * (y / 2) = y := by omega
  have ez : x % 2 + 2 * (z / 2) = z := by omega
  rw [ey, ez] at h2
  exact h2

lemma core (x y z v : ℕ) (hv : 1 ≤ v) (hzx : z ≤ x)
    (hsum : x * x + y * y + z * z + v * v = 13884) :
    ¬ IsSquare (((3 * x * x * y + z * z * v : ℕ)) : ℤ) ∧
      ((3 * x * x * y < z * z * v ∨ ¬ IsSquare (((3 * x * x * y - z * z * v : ℕ)) : ℤ)) ∨
        ((x = 41 ∧ y = 51) ∧ z = 41) ∧ v = 89) := by
  have hx : x < 118 := by
    by_contra hh
    have := Nat.mul_le_mul (not_lt.1 hh) (not_lt.1 hh)
    omega
  have hy : y < 118 := by
    by_contra hh
    have := Nat.mul_le_mul (not_lt.1 hh) (not_lt.1 hh)
    omega
  have hvv : 1 * 1 ≤ v * v := Nat.mul_le_mul hv hv
  have hs : x * x + y * y + z * z < 13884 := by omega
  have hr : 13884 - (x * x + y * y + z * z) = v * v := by omega
  have hpar : x % 2 = y % 2 ∧ x % 2 = z % 2 := by
    obtain ⟨t1, e1⟩ := sqmod x
    obtain ⟨t2, e2⟩ := sqmod y
    obtain ⟨t3, e3⟩ := sqmod z
    obtain ⟨t4, e4⟩ := sqmod v
    rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2 <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz2 | hz2 <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv2 | hv2 <;>
    rw [hx2] at e1 <;> rw [hy2] at e2 <;> rw [hz2] at e3 <;> rw [hv2] at e4 <;>
    rw [hx2, hy2, hz2] <;> omega
  have hf := chk_sound x y z hx hy hzx hpar.1 hpar.2
  unfold f1 at hf
  rw [lt_blt hs, cond_true, hr] at hf
  unfold f2 at hf
  rw [Bool.or_eq_true] at hf
  rcases hf with hf | hf
  · exfalso
    exact notSq_sound _ (v * v) hf ⟨(v : ℤ), by push_cast; ring⟩
  · rw [Bool.and_eq_true] at hf
    obtain ⟨hb, hg⟩ := hf
    have hbv : bs7 (v * v) = v := Nat.mul_self_inj.1 (Nat.eq_of_beq_eq_true hb)
    rw [hbv] at hg
    unfold g2 at hg
    rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hg
    obtain ⟨hg1, hg2⟩ := hg
    refine ⟨notSq_sound _ _ hg1, ?_⟩
    rcases hg2 with (h1 | h1) | h1
    · exact Or.inl (Or.inl (blt_lt h1))
    · exact Or.inl (Or.inr (notSq_sound _ _ h1))
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h1
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h1
      exact Or.inr ⟨⟨⟨Nat.eq_of_beq_eq_true e1, Nat.eq_of_beq_eq_true e2⟩,
        Nat.eq_of_beq_eq_true e3⟩, Nat.eq_of_beq_eq_true e4⟩

lemma only (x y z : ℕ) (w : ℤ) (h : P 13884 x y z w) :
    x = 41 ∧ y = 51 ∧ z = 41 ∧ w = -89 := by
  obtain ⟨hw, hzx, hsq, hsum⟩ := h
  have h' : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 + w ^ 2 = 13884 := by exact_mod_cast hsum
  obtain ⟨v, hwv | hwv⟩ := Int.eq_nat_or_neg w
  · subst hwv
    exfalso
    have hv : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · subst h0; exact absurd rfl hw
      · exact h0
    have hsumN : x * x + y * y + z * z + v * v = 13884 := by
      have : ((x * x + y * y + z * z + v * v : ℕ) : ℤ) = ((13884 : ℕ) : ℤ) := by
        push_cast; linear_combination h'
      exact_mod_cast this
    obtain ⟨hf1, -⟩ := core x y z v hv hzx hsumN
    apply hf1
    have e : (((3 * x * x * y + z * z * v : ℕ)) : ℤ) =
        3 * (x : ℤ) ^ 2 * (y : ℤ) + (z : ℤ) ^ 2 * (v : ℤ) := by push_cast; ring
    rw [e]; exact hsq
  · subst hwv
    have hv : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · subst h0; exact absurd (by simp) hw
      · exact h0
    have hsumN : x * x + y * y + z * z + v * v = 13884 := by
      have : ((x * x + y * y + z * z + v * v : ℕ) : ℤ) = ((13884 : ℕ) : ℤ) := by
        push_cast; linear_combination h'
      exact_mod_cast this
    obtain ⟨-, hf2⟩ := core x y z v hv hzx hsumN
    have hval : 3 * (x : ℤ) ^ 2 * (y : ℤ) + (z : ℤ) ^ 2 * (-(v : ℤ)) =
        ((3 * x * x * y : ℕ) : ℤ) - ((z * z * v : ℕ) : ℤ) := by push_cast; ring
    have hnn : (0 : ℤ) ≤ ((3 * x * x * y : ℕ) : ℤ) - ((z * z * v : ℕ) : ℤ) := by
      rw [← hval]; exact hsq.nonneg
    have hle : z * z * v ≤ 3 * x * x * y := by
      have : ((z * z * v : ℕ) : ℤ) ≤ ((3 * x * x * y : ℕ) : ℤ) := by linarith
      exact_mod_cast this
    have hsq' : IsSquare (((3 * x * x * y - z * z * v : ℕ)) : ℤ) := by
      rw [Nat.cast_sub hle, ← hval]; exact hsq
    rcases hf2 with (h1 | h1) | h1
    · omega
    · exact absurd hsq' h1
    · obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h1
      refine ⟨e1, e2, e3, ?_⟩
      rw [e4]; rfl

lemma a_eq : a 13884 = 1 := by
  have hset : {t : ℕ × ℕ × ℕ × ℤ | P 13884 t.1 t.2.1 t.2.2.1 t.2.2.2} =
      {((41 : ℕ), (51 : ℕ), (41 : ℕ), (-89 : ℤ))} := by
    ext ⟨x, y, z, w⟩
    constructor
    · intro h
      obtain ⟨e1, e2, e3, e4⟩ := only x y z w h
      subst e1; subst e2; subst e3; subst e4
      rfl
    · intro h
      obtain ⟨e1, e2, e3, e4⟩ : x = 41 ∧ y = 51 ∧ z = 41 ∧ w = -89 := by
        simpa [Prod.ext_iff] using h
      subst e1; subst e2; subst e3; subst e4
      exact ⟨by norm_num, le_rfl, ⟨328, by norm_num⟩, by norm_num⟩
  unfold a
  rw [hset, Set.ncard_singleton]

end A272977

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272977.main) := by
  intro h
  obtain ⟨-, h2⟩ := h 13884 (by norm_num)
  rcases h2 A272977.a_eq with h3 | ⟨k, m, hm, hk⟩
  · exact absurd h3 (by decide)
  · have hk4 : k < 4 := by
      by_contra hge
      have h16 : 16 ^ 4 ≤ 16 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp at hm
        · exact h0
      nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    interval_cases k <;> rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
