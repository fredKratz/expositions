import OMAStatements.S_oeis_a302179
-- oeis-a302179: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace OMA.S_oeis_a302179




/-! ### Free walks and the reflection principle -/

/-- The ±1 sequences of length k with sum -u. -/
def bin1 : ℕ → ℤ → ℤ
  | 0, u => if u = 0 then 1 else 0
  | k + 1, u => bin1 k (u + 1) + bin1 k (u - 1)

lemma bin1_neg : ∀ (k : ℕ) (u : ℤ), bin1 k (-u) = bin1 k u
  | 0, u => by simp [bin1]
  | k + 1, u => by
    rw [bin1, bin1, show -u + 1 = -(u - 1) by ring, show -u - 1 = -(u + 1) by ring, bin1_neg k, bin1_neg k,
      add_comm]

lemma bin1_high : ∀ (k q : ℕ), bin1 k (k + 2 * q + 2) = 0
  | 0, q => by
    rw [bin1, if_neg (by omega)]
  | k + 1, q => by
    rw [bin1, show ((k + 1 : ℕ) : ℤ) + 2 * q + 2 + 1 = k + 2 * ((q + 1 : ℕ) : ℤ) + 2 by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) + 2 * q + 2 - 1 = k + 2 * (q : ℤ) + 2 by push_cast; ring, bin1_high k, bin1_high k,
      add_zero]

lemma bin1_choose : ∀ (k p : ℕ), bin1 k (k - 2 * p) = k.choose p
  | 0, p => by
    rcases p with _ | p
    · simp [bin1]
    · rw [bin1, if_neg (by omega), Nat.choose_zero_succ, Nat.cast_zero]
  | k + 1, p => by
    rw [bin1]
    rcases p with _ | p
    · rw [show ((k + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) + 1 = k + 2 * ((0 : ℕ) : ℤ) + 2 by push_cast; ring,
        show ((k + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ) - 1 = k - 2 * ((0 : ℕ) : ℤ) by push_cast; ring,
        bin1_high k, bin1_choose k]
      simp
    · rw [show ((k + 1 : ℕ) : ℤ) - 2 * ((p + 1 : ℕ) : ℤ) + 1 = k - 2 * (p : ℤ) by push_cast; ring,
        show ((k + 1 : ℕ) : ℤ) - 2 * ((p + 1 : ℕ) : ℤ) - 1 = k - 2 * ((p + 1 : ℕ) : ℤ) by push_cast; ring,
        bin1_choose k, bin1_choose k, Nat.choose_succ_succ', Nat.cast_add]

lemma bin1_odd : ∀ (k : ℕ) (j : ℤ), bin1 k (k - 2 * j - 1) = 0
  | 0, j => by
    rw [bin1, if_neg (by omega)]
  | k + 1, j => by
    rw [bin1, show ((k + 1 : ℕ) : ℤ) - 2 * j - 1 + 1 = k - 2 * (j - 1) - 1 by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) - 2 * j - 1 - 1 = k - 2 * j - 1 by push_cast; ring, bin1_odd k, bin1_odd k,
      add_zero]

/-- Free walks with the four steps ±x, ±y from (h, y) to the origin in k steps: in the coordinates
x + y and x - y they are two independent ±1 walks. -/
def P (k : ℕ) (h y : ℤ) : ℤ := bin1 k (h + y) * bin1 k (h - y)

lemma P_succ (k : ℕ) (h y : ℤ) :
    P (k + 1) h y = P k (h + 1) y + P k (h - 1) y + P k h (y + 1) + P k h (y - 1) := by
  simp only [P, bin1]
  rw [show h + 1 + y = h + y + 1 by ring, show h + 1 - y = h - y + 1 by ring,
    show h - 1 + y = h + y - 1 by ring, show h - 1 - y = h - y - 1 by ring,
    show h + (y + 1) = h + y + 1 by ring, show h - (y + 1) = h - y - 1 by ring,
    show h + (y - 1) = h + y - 1 by ring, show h - (y - 1) = h - y + 1 by ring]
  ring

/-- The walks from (h, y) that keep x ≥ 0, by reflection in x = -1. -/
def AB (k : ℕ) (h y : ℤ) : ℤ := P k h y - P k (h + 2) y

lemma AB_succ (k : ℕ) (h y : ℤ) :
    AB (k + 1) h y = AB k (h + 1) y + AB k (h - 1) y + AB k h (y + 1) + AB k h (y - 1) := by
  simp only [AB, P_succ]
  rw [show h + 2 + 1 = h + 1 + 2 by ring, show h + 2 - 1 = h + 1 by ring, show h - 1 + 2 = h + 1 by ring]
  ring

lemma AB_neg_one (k : ℕ) (y : ℤ) : AB k (-1) y = 0 := by
  simp only [AB, P]
  rw [show (-1 : ℤ) + y = -(1 - y) by ring, show (-1 : ℤ) - y = -(1 + y) by ring, bin1_neg, bin1_neg,
    show (-1 : ℤ) + 2 = 1 by norm_num]
  ring

/-! ### Back to the origin: only even lengths of the x, y part -/

/-- The 2D walks of type ab of length 2i: C(2i, i)^2 - C(2i, i+1)^2 = Cat(i) C(2i+1, i). -/
def w (i : ℕ) : ℤ := ((2 * i).choose i : ℤ) ^ 2 - ((2 * i).choose (i + 1) : ℤ) ^ 2

lemma sum_even (g : ℕ → ℤ) (hg : ∀ i, g (2 * i + 1) = 0) :
    ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), g k = ∑ i ∈ Finset.range N, g (2 * i)
  | 0 => by simp
  | N + 1 => by
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, sum_even g hg N,
      hg, add_zero, Finset.sum_range_succ]

/-! ### The quadrant: reflection in x = -1 and in y = -1 -/

lemma AB_neg (k : ℕ) (h y : ℤ) : AB k h (-y) = AB k h y := by
  simp only [AB, P]
  rw [show h + -y = h - y by ring, show h - -y = h + y by ring, show h + 2 + -y = h + 2 - y by ring,
    show h + 2 - -y = h + 2 + y by ring]
  ring

/-- The walks from (h, y) that keep x ≥ 0 and y ≥ 0: the half-plane count reflected in y = -1. -/
def QQ (k : ℕ) (h y : ℤ) : ℤ := AB k h y - AB k h (y + 2)

lemma QQ_succ (k : ℕ) (h y : ℤ) :
    QQ (k + 1) h y = QQ k (h + 1) y + QQ k (h - 1) y + QQ k h (y + 1) + QQ k h (y - 1) := by
  simp only [QQ, AB_succ]
  rw [show y + 2 + 1 = y + 1 + 2 by ring, show y + 2 - 1 = y + 1 by ring, show y - 1 + 2 = y + 1 by ring]
  ring

lemma QQ_neg_one_x (k : ℕ) (y : ℤ) : QQ k (-1) y = 0 := by
  simp [QQ, AB_neg_one]

lemma QQ_neg_one_y (k : ℕ) (h : ℤ) : QQ k h (-1) = 0 := by
  rw [QQ, show (-1 : ℤ) + 2 = 1 by norm_num, AB_neg k h 1, sub_self]

/-- The quadrant walks of type aa of length 2i: C(2i, i)^2 - 2 C(2i, i+1)^2 + C(2i, i) C(2i, i+2), which is
Cat(i) Cat(i+1). -/
def q (i : ℕ) : ℤ :=
  ((2 * i).choose i : ℤ) ^ 2 - 2 * ((2 * i).choose (i + 1) : ℤ) ^ 2 +
    ((2 * i).choose i : ℤ) * ((2 * i).choose (i + 2) : ℤ)

lemma QQ_even (i : ℕ) : QQ (2 * i) 0 0 = q i := by
  have h0 : bin1 (2 * i) 0 = (2 * i).choose i := by
    have := bin1_choose (2 * i) i
    rwa [show ((2 * i : ℕ) : ℤ) - 2 * (i : ℤ) = 0 by push_cast; ring] at this
  have hm2 : bin1 (2 * i) (-2) = (2 * i).choose (i + 1) := by
    have := bin1_choose (2 * i) (i + 1)
    rwa [show ((2 * i : ℕ) : ℤ) - 2 * ((i + 1 : ℕ) : ℤ) = -2 by push_cast; ring] at this
  have h2 : bin1 (2 * i) 2 = (2 * i).choose (i + 1) := by
    rw [← hm2, ← bin1_neg (2 * i) 2]
  have h4 : bin1 (2 * i) 4 = (2 * i).choose (i + 2) := by
    have := bin1_choose (2 * i) (i + 2)
    rwa [show ((2 * i : ℕ) : ℤ) - 2 * ((i + 2 : ℕ) : ℤ) = -4 by push_cast; ring, bin1_neg] at this
  have e : QQ (2 * i) 0 0 = bin1 (2 * i) 0 * bin1 (2 * i) 0 - bin1 (2 * i) 2 * bin1 (2 * i) 2 -
      (bin1 (2 * i) 2 * bin1 (2 * i) (-2) - bin1 (2 * i) 4 * bin1 (2 * i) 0) := by
    simp only [QQ, AB, P]
    norm_num
  rw [e, h0, h2, hm2, h4, q]
  ring

lemma QQ_odd (i : ℕ) : QQ (2 * i + 1) 0 0 = 0 := by
  have hz : ∀ j : ℤ, bin1 (2 * i + 1) (2 * (i - j)) = 0 := fun j => by
    have := bin1_odd (2 * i + 1) j
    rwa [show ((2 * i + 1 : ℕ) : ℤ) - 2 * j - 1 = 2 * (i - j) by push_cast; ring] at this
  have e : QQ (2 * i + 1) 0 0 = bin1 (2 * i + 1) 0 * bin1 (2 * i + 1) 0 -
      bin1 (2 * i + 1) 2 * bin1 (2 * i + 1) 2 -
      (bin1 (2 * i + 1) 2 * bin1 (2 * i + 1) (-2) - bin1 (2 * i + 1) 4 * bin1 (2 * i + 1) 0) := by
    simp only [QQ, AB, P]
    norm_num
  have h0 := hz i
  have h2 := hz (i - 1)
  rw [show 2 * ((i : ℤ) - i) = 0 by ring] at h0
  rw [show 2 * ((i : ℤ) - (i - 1)) = 2 by ring] at h2
  rw [e, h0, h2]
  ring

/-! ### Walks from any start: the first-step recursion -/

lemma pt_zero {n : ℕ} (w : Fin n → Fin 6) : pt w 0 = 0 := by
  simp [pt]

lemma pt_cons {n : ℕ} (c : Fin 6) (w : Fin n → Fin 6) (t : ℕ) :
    pt (Fin.cons c w : Fin (n + 1) → Fin 6) (t + 1) = step c + pt w t := by
  simp [pt, Fin.sum_univ_succ]

/-- The walks of N steps from the point (h, y, z) that keep x ≥ 0, y ≥ 0 and z ≥ 0 and end with x = 0 and
y = 0. -/
def cnt (N : ℕ) (h y z : ℤ) : ℕ :=
  (Finset.univ.filter (fun w : Fin N → Fin 6 =>
    (∀ t ≤ N, 0 ≤ h + (pt w t).1 ∧ 0 ≤ y + (pt w t).2.1 ∧ 0 ≤ z + (pt w t).2.2) ∧ h + (pt w N).1 = 0 ∧
      y + (pt w N).2.1 = 0)).card

lemma a_eq_cnt (n : ℕ) : a n = cnt n 0 0 0 := by
  simp only [a, cnt, zero_add]

lemma cnt_neg (N : ℕ) {h y z : ℤ} (hh : h < 0 ∨ y < 0 ∨ z < 0) : cnt N h y z = 0 := by
  rw [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hw
  have h0 := hw.1 0 (Nat.zero_le _)
  rw [pt_zero] at h0
  simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at h0
  omega

lemma cond_cons {N : ℕ} (c : Fin 6) (w : Fin N → Fin 6) (h y z : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ((∀ t ≤ N + 1, 0 ≤ h + (pt (Fin.cons c w : Fin (N + 1) → Fin 6) t).1 ∧
        0 ≤ y + (pt (Fin.cons c w : Fin (N + 1) → Fin 6) t).2.1 ∧
        0 ≤ z + (pt (Fin.cons c w : Fin (N + 1) → Fin 6) t).2.2) ∧
      h + (pt (Fin.cons c w : Fin (N + 1) → Fin 6) (N + 1)).1 = 0 ∧
      y + (pt (Fin.cons c w : Fin (N + 1) → Fin 6) (N + 1)).2.1 = 0) ↔
    ((∀ t ≤ N, 0 ≤ (h + (step c).1) + (pt w t).1 ∧ 0 ≤ (y + (step c).2.1) + (pt w t).2.1 ∧
        0 ≤ (z + (step c).2.2) + (pt w t).2.2) ∧
      (h + (step c).1) + (pt w N).1 = 0 ∧ (y + (step c).2.1) + (pt w N).2.1 = 0) := by
  rw [pt_cons]
  simp only [Prod.fst_add, Prod.snd_add, ← add_assoc]
  refine and_congr ⟨fun H t ht => ?_, fun H t ht => ?_⟩ Iff.rfl
  · have := H (t + 1) (by omega)
    simp only [pt_cons, Prod.fst_add, Prod.snd_add, ← add_assoc] at this
    exact this
  · rcases t with _ | t
    · simp only [pt_zero, Prod.fst_zero, Prod.snd_zero, add_zero]
      exact ⟨hh, hy, hz⟩
    · simp only [pt_cons, Prod.fst_add, Prod.snd_add, ← add_assoc]
      exact H t (by omega)

lemma cnt_succ_sum (N : ℕ) (h y z : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    cnt (N + 1) h y z = ∑ c : Fin 6, cnt N (h + (step c).1) (y + (step c).2.1) (z + (step c).2.2) := by
  rw [cnt, Finset.card_filter, ← (Fin.consEquiv (fun _ => Fin 6)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [cnt, Finset.card_filter]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  exact if_congr (cond_cons c w h y z hh hy hz) rfl rfl

lemma cnt_succ (N : ℕ) (h y z : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (cnt (N + 1) h y z : ℤ) = cnt N (h + 1) y z + cnt N (h - 1) y z + cnt N h (y + 1) z + cnt N h (y - 1) z +
      cnt N h y (z + 1) + cnt N h y (z - 1) := by
  rw [cnt_succ_sum N h y z hh hy hz, Fin.sum_univ_six]
  simp [step]
  ring_nf

/-! ### The z-steps: a ±1 walk that stays ≥ 0, by reflection and a cumulative count -/

/-- The ±1 walks of m steps whose sum is at least -t (by recursion on m). -/
def Cum1 : ℕ → ℤ → ℤ
  | 0, t => if 0 ≤ t then 1 else 0
  | m + 1, t => Cum1 m (t + 1) + Cum1 m (t - 1)

lemma Cum1_diff : ∀ (m : ℕ) (t : ℤ), Cum1 m t - Cum1 m (t - 1) = bin1 m t
  | 0, t => by
    simp only [Cum1, bin1]
    split_ifs <;> omega
  | m + 1, t => by
    have h1 := Cum1_diff m (t + 1)
    have h3 := Cum1_diff m (t - 1)
    rw [show t + 1 - 1 = t by ring] at h1
    rw [bin1]
    simp only [Cum1]
    rw [show t - 1 + 1 = t by ring]
    linear_combination h1 + h3

/-- The ±1 walks of m steps from z that stay ≥ 0, by reflection in -1. -/
def Mz (m : ℕ) (z : ℤ) : ℤ := Cum1 m z - Cum1 m (-2 - z)

lemma Mz_succ (m : ℕ) (z : ℤ) : Mz (m + 1) z = Mz m (z + 1) + Mz m (z - 1) := by
  simp only [Mz, Cum1]
  rw [show -2 - z + 1 = -1 - z by ring, show -2 - z - 1 = -3 - z by ring, show -2 - (z + 1) = -3 - z by ring,
    show -2 - (z - 1) = -1 - z by ring]
  ring

lemma Mz_neg_one (m : ℕ) : Mz m (-1) = 0 := by
  rw [Mz, show (-2 : ℤ) - -1 = -1 by norm_num, sub_self]

lemma Mz_zero (m : ℕ) : Mz m 0 = bin1 m 0 + bin1 m (-1) := by
  have h0 := Cum1_diff m 0
  have h1 := Cum1_diff m (-1)
  rw [show (0 : ℤ) - 1 = -1 by norm_num] at h0
  rw [show (-1 : ℤ) - 1 = -2 by norm_num] at h1
  rw [Mz, show (-2 : ℤ) - 0 = -2 by norm_num]
  linear_combination h0 + h1

/-! ### The (x, y)-steps and the z-steps interleaved -/

/-- Tz N f z = Sum_k C(N, k) f(k) Mz(N - k, z). -/
def Tz (N : ℕ) (f : ℕ → ℤ) (z : ℤ) : ℤ := ∑ k ∈ Finset.range (N + 1), (N.choose k : ℤ) * f k * Mz (N - k) z

lemma Tz_succ (N : ℕ) (f : ℕ → ℤ) (z : ℤ) :
    Tz (N + 1) f z = Tz N (fun k => f (k + 1)) z + Tz N f (z + 1) + Tz N f (z - 1) := by
  have h1 : Tz (N + 1) f z = ∑ k ∈ Finset.range (N + 1), (N.choose k : ℤ) * f (k + 1) * Mz (N - k) z +
      ∑ k ∈ Finset.range (N + 1), (N.choose (k + 1) : ℤ) * f (k + 1) * Mz (N - k) z + f 0 * Mz (N + 1) z := by
    rw [Tz, Finset.sum_range_succ', ← Finset.sum_add_distrib]
    simp only [Nat.choose_succ_succ', Nat.add_sub_add_right, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_add,
      Nat.cast_one, one_mul, add_mul]
  have h2 : Tz N f (z + 1) + Tz N f (z - 1) =
      ∑ k ∈ Finset.range N, (N.choose (k + 1) : ℤ) * f (k + 1) * Mz (N - k) z + f 0 * Mz (N + 1) z := by
    rw [Tz, Tz, ← Finset.sum_add_distrib]
    have e : ∀ k ∈ Finset.range (N + 1), (N.choose k : ℤ) * f k * Mz (N - k) (z + 1) +
        (N.choose k : ℤ) * f k * Mz (N - k) (z - 1) = (N.choose k : ℤ) * f k * Mz (N + 1 - k) z := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show N + 1 - k = N - k + 1 by omega, Mz_succ]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [show N + 1 - (k + 1) = N - k by omega]
  have h3 : ∑ k ∈ Finset.range (N + 1), (N.choose (k + 1) : ℤ) * f (k + 1) * Mz (N - k) z =
      ∑ k ∈ Finset.range N, (N.choose (k + 1) : ℤ) * f (k + 1) * Mz (N - k) z := by
    rw [Finset.sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
  have h4 : Tz N (fun k => f (k + 1)) z =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℤ) * f (k + 1) * Mz (N - k) z := rfl
  rw [h1, h3]
  linarith [h2, h4]

lemma P_zero_len (u v : ℤ) : P 0 u v = if u = 0 ∧ v = 0 then 1 else 0 := by
  simp only [P, bin1]
  split_ifs <;> omega

lemma QQ_zero_len (h y : ℤ) (hh : -1 ≤ h) (hy : -1 ≤ y) : QQ 0 h y = if h = 0 ∧ y = 0 then 1 else 0 := by
  rw [QQ, AB, AB, P_zero_len, P_zero_len, P_zero_len, P_zero_len,
    if_neg (show ¬(h + 2 = 0 ∧ y = 0) by omega), if_neg (show ¬(h = 0 ∧ y + 2 = 0) by omega),
    if_neg (show ¬(h + 2 = 0 ∧ y + 2 = 0) by omega)]
  ring

lemma Mz_zero_len (z : ℤ) (hz : -1 ≤ z) : Mz 0 z = if 0 ≤ z then 1 else 0 := by
  simp only [Mz, Cum1]
  split_ifs <;> omega

lemma cnt_zero (h y z : ℤ) (hh : -1 ≤ h) (hy : -1 ≤ y) (hz : -1 ≤ z) :
    (cnt 0 h y z : ℤ) = QQ 0 h y * Mz 0 z := by
  have hc : cnt 0 h y z = if h = 0 ∧ y = 0 ∧ 0 ≤ z then 1 else 0 := by
    rw [cnt, Finset.card_filter, Fintype.sum_unique]
    simp only [nonpos_iff_eq_zero, forall_eq, pt_zero, Prod.fst_zero, Prod.snd_zero, add_zero]
    by_cases h0 : h = 0 <;> by_cases y0 : y = 0 <;> by_cases z0 : 0 ≤ z <;> simp [h0, y0, z0]
  rw [hc, QQ_zero_len h y hh hy, Mz_zero_len z hz]
  push_cast
  split_ifs <;> omega

/-- The count from any start with x, y, z ≥ -1. -/
theorem cnt_eq (N : ℕ) :
    ∀ h y z : ℤ, -1 ≤ h → -1 ≤ y → -1 ≤ z → (cnt N h y z : ℤ) = Tz N (fun k => QQ k h y) z := by
  induction N with
  | zero =>
    intro h y z hh hy hz
    rw [cnt_zero h y z hh hy hz]
    simp [Tz]
  | succ N ih =>
    intro h y z hh hy hz
    rcases eq_or_lt_of_le hh with e | hh'
    · rw [← e, cnt_neg _ (Or.inl (by norm_num)), Nat.cast_zero]
      simp [Tz, QQ_neg_one_x]
    rcases eq_or_lt_of_le hy with e | hy'
    · rw [← e, cnt_neg _ (Or.inr (Or.inl (by norm_num))), Nat.cast_zero]
      simp [Tz, QQ_neg_one_y]
    rcases eq_or_lt_of_le hz with e | hz'
    · rw [← e, cnt_neg _ (Or.inr (Or.inr (by norm_num))), Nat.cast_zero]
      simp [Tz, Mz_neg_one]
    have h0 : 0 ≤ h := by omega
    have y0 : 0 ≤ y := by omega
    have z0 : 0 ≤ z := by omega
    have hs : Tz N (fun k => QQ (k + 1) h y) z = Tz N (fun k => QQ k (h + 1) y) z +
        Tz N (fun k => QQ k (h - 1) y) z + Tz N (fun k => QQ k h (y + 1)) z + Tz N (fun k => QQ k h (y - 1)) z := by
      simp only [Tz, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun k _ => by rw [QQ_succ]; ring)
    rw [cnt_succ N h y z h0 y0 z0, ih (h + 1) y z (by omega) hy hz, ih (h - 1) y z (by omega) hy hz,
      ih h (y + 1) z hh (by omega) hz, ih h (y - 1) z hh (by omega) hz, ih h y (z + 1) hh hy (by omega),
      ih h y (z - 1) hh hy (by omega), Tz_succ, hs]

/-! ### The sum -/

/-- The summand: 2k steps on the x and y axes (a quadrant walk of type aa back to the origin) and 2n - 2k
z-steps (a ±1 walk back to 0), interleaved. -/
def F (n k : ℕ) : ℤ := ((2 * n).choose (2 * k) : ℤ) * q k * ((2 * n - 2 * k).choose (n - k) : ℤ)

/-- The sum over k. -/
def S (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), F n k

/-! ### Shift relations -/

lemma q_mul (i : ℕ) : q i * (((i : ℤ) + 1) ^ 2 * ((i : ℤ) + 2)) = 2 * (2 * i + 1) * ((2 * i).choose i : ℤ) ^ 2 := by
  have h1 := Nat.choose_succ_right_eq (2 * i) i
  rw [show 2 * i - i = i by omega] at h1
  have hc1 : ((2 * i).choose (i + 1) : ℤ) * ((i : ℤ) + 1) = ((2 * i).choose i : ℤ) * i := by
    exact_mod_cast h1
  have hc2 : ((2 * i).choose (i + 2) : ℤ) * ((i : ℤ) + 2) = ((2 * i).choose (i + 1) : ℤ) * ((i : ℤ) - 1) := by
    rcases i with _ | i
    · simp
    · have h2 := Nat.choose_succ_right_eq (2 * (i + 1)) (i + 1 + 1)
      rw [show 2 * (i + 1) - (i + 1 + 1) = i by omega, show i + 1 + 1 + 1 = i + 1 + 2 by ring] at h2
      have e := congrArg (Nat.cast : ℕ → ℤ) h2
      push_cast at e ⊢
      linear_combination e
  simp only [q]
  linear_combination (-2 * ((i : ℤ) + 2) * (((2 * i).choose (i + 1) : ℤ) * ((i : ℤ) + 1) +
      ((2 * i).choose i : ℤ) * i) + ((2 * i).choose i : ℤ) * ((i : ℤ) - 1) * ((i : ℤ) + 1)) * hc1 +
    ((2 * i).choose i : ℤ) * ((i : ℤ) + 1) ^ 2 * hc2

lemma q_succ (i : ℕ) : q (i + 1) * (((i : ℤ) + 2) * ((i : ℤ) + 3)) = 4 * (2 * i + 1) * (2 * i + 3) * q i := by
  have h1 := q_mul (i + 1)
  have h0 := q_mul i
  have hb := Nat.succ_mul_centralBinom_succ i
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hb
  have hb' : ((i : ℤ) + 1) * ((2 * (i + 1)).choose (i + 1) : ℤ) = 2 * (2 * i + 1) * ((2 * i).choose i : ℤ) := by
    exact_mod_cast hb
  push_cast at h1
  have key : (q (i + 1) * (((i : ℤ) + 2) * ((i : ℤ) + 3)) - 4 * (2 * i + 1) * (2 * i + 3) * q i) *
      (((i : ℤ) + 1) ^ 2 * ((i : ℤ) + 2)) = 0 := by
    linear_combination ((i : ℤ) + 1) ^ 2 * h1 - 4 * (2 * (i : ℤ) + 1) * (2 * i + 3) * h0 +
      2 * (2 * (i : ℤ) + 3) * (((i : ℤ) + 1) * ((2 * (i + 1)).choose (i + 1) : ℤ) + 2 * (2 * i + 1) *
        ((2 * i).choose i : ℤ)) * hb'
  have hne : ((i : ℤ) + 1) ^ 2 * ((i : ℤ) + 2) ≠ 0 := by positivity
  linear_combination (mul_eq_zero.1 key).resolve_right hne

lemma cb_succ (m : ℕ) : ((2 * m + 2).choose (m + 1) : ℤ) * ((m : ℤ) + 1) = 2 * (2 * m + 1) * ((2 * m).choose m : ℤ) := by
  have hb := Nat.succ_mul_centralBinom_succ m
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
    show 2 * (m + 1) = 2 * m + 2 by ring] at hb
  have e : ((m : ℤ) + 1) * ((2 * m + 2).choose (m + 1) : ℤ) = 2 * (2 * m + 1) * ((2 * m).choose m : ℤ) := by
    exact_mod_cast hb
  linear_combination e

/-- One more step in n. -/
lemma Fn (n k : ℕ) : F (n + 1) k * ((n : ℤ) + 1 - k) ^ 2 = 2 * ((n : ℤ) + 1) * (2 * n + 1) * F n k := by
  rcases Nat.lt_or_ge n k with h | h
  · have h0 : F n k = 0 := by
      rw [F, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rcases Nat.eq_or_lt_of_le h with e | e
    · subst e
      rw [h0]
      push_cast
      ring
    · have h1 : F (n + 1) k = 0 := by
        rw [F, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      rw [h0, h1]
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    simp only [F]
    rw [show 2 * (k + m + 1) - 2 * k = 2 * m + 2 by omega, show k + m + 1 - k = m + 1 by omega,
      show 2 * (k + m) - 2 * k = 2 * m by omega, show k + m - k = m by omega]
    have hA1 := Nat.choose_mul_succ_eq (2 * (k + m)) (2 * k)
    have hA2 := Nat.choose_mul_succ_eq (2 * (k + m) + 1) (2 * k)
    rw [show 2 * (k + m) + 1 - 2 * k = 2 * m + 1 by omega] at hA1
    rw [show 2 * (k + m) + 1 + 1 - 2 * k = 2 * m + 2 by omega,
      show 2 * (k + m) + 1 + 1 = 2 * (k + m + 1) by ring] at hA2
    have eA1 : ((2 * (k + m)).choose (2 * k) : ℤ) * (2 * ((k : ℤ) + m) + 1) =
        ((2 * (k + m) + 1).choose (2 * k) : ℤ) * (2 * m + 1) := by
      exact_mod_cast hA1
    have eA2 : ((2 * (k + m) + 1).choose (2 * k) : ℤ) * (2 * ((k : ℤ) + m) + 2) =
        ((2 * (k + m + 1)).choose (2 * k) : ℤ) * (2 * m + 2) := by
      have e := congrArg (Nat.cast : ℕ → ℤ) hA2
      push_cast at e ⊢
      linear_combination e
    have eB := cb_succ m
    push_cast
    linear_combination (q k * ((m : ℤ) + 1) * ((2 * (k + m + 1)).choose (2 * k) : ℤ)) * eB -
      ((2 * (m : ℤ) + 1) * q k * ((2 * m).choose m : ℤ)) * eA2 -
      (2 * ((k : ℤ) + m + 1) * q k * ((2 * m).choose m : ℤ)) * eA1

/-- One more step in k. -/
lemma Fk (n k : ℕ) : F n (k + 1) * ((2 * (k : ℤ) + 2) * (((k : ℤ) + 2) * ((k : ℤ) + 3))) =
    4 * (2 * k + 3) * ((n : ℤ) - k) ^ 2 * F n k := by
  rcases Nat.lt_or_ge k n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - k - 1, by omega⟩
    simp only [F]
    rw [show 2 * (k + 1 + m) - 2 * (k + 1) = 2 * m by omega, show k + 1 + m - (k + 1) = m by omega,
      show 2 * (k + 1 + m) - 2 * k = 2 * m + 2 by omega, show k + 1 + m - k = m + 1 by omega]
    have hC1 := Nat.choose_succ_right_eq (2 * (k + 1 + m)) (2 * k)
    have hC2 := Nat.choose_succ_right_eq (2 * (k + 1 + m)) (2 * k + 1)
    rw [show 2 * (k + 1 + m) - 2 * k = 2 * m + 2 by omega] at hC1
    rw [show 2 * (k + 1 + m) - (2 * k + 1) = 2 * m + 1 by omega, show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at hC2
    have eC1 : ((2 * (k + 1 + m)).choose (2 * k + 1) : ℤ) * (2 * k + 1) =
        ((2 * (k + 1 + m)).choose (2 * k) : ℤ) * (2 * m + 2) := by
      exact_mod_cast hC1
    have eC2 : ((2 * (k + 1 + m)).choose (2 * (k + 1)) : ℤ) * (2 * k + 2) =
        ((2 * (k + 1 + m)).choose (2 * k + 1) : ℤ) * (2 * m + 1) := by
      have e := congrArg (Nat.cast : ℕ → ℤ) hC2
      push_cast at e ⊢
      linear_combination e
    have eq := q_succ k
    have eB := cb_succ m
    push_cast
    have key : (((2 * (k + 1 + m)).choose (2 * (k + 1)) : ℤ) * q (k + 1) * ((2 * m).choose m : ℤ) *
        ((2 * (k : ℤ) + 2) * (((k : ℤ) + 2) * ((k : ℤ) + 3))) - 4 * (2 * (k : ℤ) + 3) * ((k : ℤ) + 1 + m - k) ^ 2 *
        (((2 * (k + 1 + m)).choose (2 * k) : ℤ) * q k * ((2 * m + 2).choose (m + 1) : ℤ))) *
        (2 * (k : ℤ) + 1) = 0 := by
      linear_combination (q (k + 1) * ((2 * m).choose m : ℤ) * (((k : ℤ) + 2) * ((k : ℤ) + 3)) *
          (2 * (k : ℤ) + 1)) * eC2 +
        (((2 * m).choose m : ℤ) * (2 * (k : ℤ) + 1) * ((2 * (k + 1 + m)).choose (2 * k + 1) : ℤ) *
          (2 * (m : ℤ) + 1)) * eq -
        (2 * (2 * (k : ℤ) + 3) * (2 * (k : ℤ) + 1) ^ 2 * q k * ((2 * (k + 1 + m)).choose (2 * k + 1) : ℤ)) * eB +
        (2 * (2 * (k : ℤ) + 3) * ((m : ℤ) + 1) * (2 * (k : ℤ) + 1) * q k * ((2 * m + 2).choose (m + 1) : ℤ)) * eC1
    have hne : (2 * (k : ℤ) + 1) ≠ 0 := by positivity
    linear_combination (mul_eq_zero.1 key).resolve_right hne
  · rcases Nat.eq_or_lt_of_le h with e | e
    · subst e
      have h1 : F n (n + 1) = 0 := by
        rw [F, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      rw [h1]
      ring
    · have h0 : F n k = 0 := by
        rw [F, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      have h1 : F n (k + 1) = 0 := by
        rw [F, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      rw [h0, h1]
      ring

/-! ### The order-2 operator M, an order-3 telescoper, and its certificate -/

/-- The order-2 operator of the sum at n = m: M(m) = p0 S(m) + p1 S(m+1) + p2 S(m+2). -/
def p0 (m : ℕ) : ℤ := 36 * ((m : ℤ) + 1) * ((m : ℤ) + 4) * (2 * m + 1) * (2 * m + 3)
def p1 (m : ℕ) : ℤ := -4 * ((m : ℤ) + 3) * (2 * m + 3) * (5 * (m : ℤ) ^ 2 + 30 * m + 43)
def p2 (m : ℕ) : ℤ := ((m : ℤ) + 3) ^ 2 * ((m : ℤ) + 4) ^ 2

/-- The telescoper (m+3)^2 M(m+1) - 2(m+2)(2m+5) M(m). -/
def t0 (m : ℕ) : ℤ := -2 * ((m : ℤ) + 2) * (2 * m + 5) * p0 m
def t1 (m : ℕ) : ℤ := -2 * ((m : ℤ) + 2) * (2 * m + 5) * p1 m + ((m : ℤ) + 3) ^ 2 * p0 (m + 1)
def t2 (m : ℕ) : ℤ := -2 * ((m : ℤ) + 2) * (2 * m + 5) * p2 m + ((m : ℤ) + 3) ^ 2 * p1 (m + 1)
def t3 (m : ℕ) : ℤ := ((m : ℤ) + 3) ^ 2 * p2 (m + 1)

/-- The certificate: G(m, k) = cp(m, k) F(m + 3, k), cp a polynomial in k. -/
def cp (m k : ℕ) : ℚ :=
  (-2 * (8 * (m : ℚ) ^ 2 + 55 * m + 93) * ((m : ℚ) + 3) * (k : ℚ) -
      (40 * (m : ℚ) ^ 2 + 259 * m + 401) * ((m : ℚ) + 3) * (k : ℚ) ^ 2 -
      (32 * (m : ℚ) ^ 3 + 272 * m ^ 2 + 730 * m + 612) * (k : ℚ) ^ 3 -
      (8 * (m : ℚ) ^ 3 + 41 * m ^ 2 + 7 * m - 117) * (k : ℚ) ^ 4 +
      2 * (5 * (m : ℚ) + 9) * ((m : ℚ) + 4) * (k : ℚ) ^ 5 - 3 * ((m : ℚ) + 4) * (k : ℚ) ^ 6) /
    ((m : ℚ) + 3)

def G (m k : ℕ) : ℚ := cp m k * F (m + 3) k

/-- The certificate identity, term by term, for every k. -/
lemma cert (m k : ℕ) :
    (t0 m : ℚ) * F m k + t1 m * F (m + 1) k + t2 m * F (m + 2) k + t3 m * F (m + 3) k = G m (k + 1) - G m k := by
  have e2 := Fn (m + 2) k
  have e1 := Fn (m + 1) k
  have e0 := Fn m k
  have ey := Fk (m + 3) k
  rw [show m + 2 + 1 = m + 3 from rfl] at e2
  rw [show m + 1 + 1 = m + 2 from rfl] at e1
  push_cast at e2 e1 e0 ey
  have q2 : (F (m + 2) k : ℚ) = F (m + 3) k * ((m : ℚ) + 3 - k) ^ 2 / (2 * ((m : ℚ) + 3) * (2 * m + 5)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by linear_combination -e2 :
      F (m + 2) k * (2 * ((m : ℤ) + 3) * (2 * m + 5)) = F (m + 3) k * ((m : ℤ) + 3 - k) ^ 2)
  have q1 : (F (m + 1) k : ℚ) = F (m + 2) k * ((m : ℚ) + 2 - k) ^ 2 / (2 * ((m : ℚ) + 2) * (2 * m + 3)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by linear_combination -e1 :
      F (m + 1) k * (2 * ((m : ℤ) + 2) * (2 * m + 3)) = F (m + 2) k * ((m : ℤ) + 2 - k) ^ 2)
  have q0 : (F m k : ℚ) = F (m + 1) k * ((m : ℚ) + 1 - k) ^ 2 / (2 * ((m : ℚ) + 1) * (2 * m + 1)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by linear_combination -e0 :
      F m k * (2 * ((m : ℤ) + 1) * (2 * m + 1)) = F (m + 1) k * ((m : ℤ) + 1 - k) ^ 2)
  have qy : (F (m + 3) (k + 1) : ℚ) =
      4 * (2 * k + 3) * ((m : ℚ) + 3 - k) ^ 2 * F (m + 3) k / ((2 * (k : ℚ) + 2) * (((k : ℚ) + 2) * ((k : ℚ) + 3))) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by linear_combination ey :
      F (m + 3) (k + 1) * ((2 * (k : ℤ) + 2) * (((k : ℤ) + 2) * ((k : ℤ) + 3))) =
        4 * (2 * k + 3) * ((m : ℤ) + 3 - k) ^ 2 * F (m + 3) k)
  simp only [G, cp]
  rw [q0, q1, q2, qy]
  simp only [t0, t1, t2, t3, p0, p1, p2]
  push_cast
  field_simp
  ring

/-- The telescoper annihilates the sum. -/
theorem rec_T (m : ℕ) : t0 m * S m + t1 m * S (m + 1) + t2 m * S (m + 2) + t3 m * S (m + 3) = 0 := by
  have ext : ∀ n, n ≤ m + 3 → (S n : ℚ) = ∑ k ∈ Finset.range (m + 4), (F n k : ℚ) := by
    intro n hn
    rw [S, Int.cast_sum]
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) (fun k _ hk => ?_)
    rw [Finset.mem_range, not_lt] at hk
    rw [F, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have g0 : G m 0 = 0 := by simp [G, cp]
  have g1 : G m (m + 4) = 0 := by
    rw [G, F, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have hq : (t0 m : ℚ) * S m + t1 m * S (m + 1) + t2 m * S (m + 2) + t3 m * S (m + 3) = 0 := by
    rw [ext m (by omega), ext (m + 1) (by omega), ext (m + 2) (by omega), ext (m + 3) le_rfl,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun k _ => cert m k),
      Finset.sum_range_sub (G m), g0, g1, sub_zero]
  exact_mod_cast hq

/-! ### M annihilates the even terms -/

/-- M at m. -/
def e (m : ℕ) : ℤ := p0 m * S m + p1 m * S (m + 1) + p2 m * S (m + 2)

lemma e_succ (m : ℕ) : ((m : ℤ) + 3) ^ 2 * e (m + 1) = 2 * ((m : ℤ) + 2) * (2 * m + 5) * e m := by
  have h := rec_T m
  simp only [e, t0, t1, t2, t3] at h ⊢
  rw [show m + 1 + 1 = m + 2 from rfl, show m + 1 + 2 = m + 3 from rfl]
  linear_combination h

lemma e_zero : e 0 = 0 := by
  decide +kernel

lemma e_eq_zero : ∀ m, e m = 0
  | 0 => e_zero
  | m + 1 => by
    have h := e_succ m
    rw [e_eq_zero m, mul_zero] at h
    have hne : ((m : ℤ) + 3) ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.1 h).resolve_left hne

/-! ### The even and the odd terms -/

/-- The odd terms: 2t steps on the x and y axes (a quadrant walk of type aa back to the origin) and 2N + 1 - 2t
z-steps that stay ≥ 0 (C(2M+1, M+1) of them, M = N - t), interleaved. For the even terms the z-steps that stay
≥ 0 are as many as those that return to 0, C(2M, M), so the even terms are the sums S of the walks of type aab. -/
def FO (N t : ℕ) : ℤ := ((2 * N + 1).choose (2 * t) : ℤ) * q t * ((2 * (N - t) + 1).choose (N - t + 1) : ℤ)

/-- The sum over t. -/
def SO (N : ℕ) : ℤ := ∑ t ∈ Finset.range (N + 1), FO N t

lemma bin1_even_zero (M : ℕ) : bin1 (2 * M) 0 = ((2 * M).choose M : ℤ) := by
  have := bin1_choose (2 * M) M
  rwa [show ((2 * M : ℕ) : ℤ) - 2 * (M : ℤ) = 0 by push_cast; ring] at this

lemma bin1_even_neg_one (M : ℕ) : bin1 (2 * M) (-1) = 0 := by
  have := bin1_odd (2 * M) M
  rwa [show ((2 * M : ℕ) : ℤ) - 2 * (M : ℤ) - 1 = -1 by push_cast; ring] at this

lemma bin1_odd_zero (M : ℕ) : bin1 (2 * M + 1) 0 = 0 := by
  have := bin1_odd (2 * M + 1) M
  rwa [show ((2 * M + 1 : ℕ) : ℤ) - 2 * (M : ℤ) - 1 = 0 by push_cast; ring] at this

lemma bin1_odd_neg_one (M : ℕ) : bin1 (2 * M + 1) (-1) = ((2 * M + 1).choose (M + 1) : ℤ) := by
  have := bin1_choose (2 * M + 1) (M + 1)
  rwa [show ((2 * M + 1 : ℕ) : ℤ) - 2 * ((M + 1 : ℕ) : ℤ) = -1 by push_cast; ring] at this

/-- The even terms of the entry. -/
theorem a_even (N : ℕ) : (a (2 * N) : ℤ) = S N := by
  rw [a_eq_cnt, cnt_eq (2 * N) 0 0 0 (by norm_num) (by norm_num) (by norm_num), Tz]
  have hz : ∀ k ∈ Finset.range (2 * (N + 1)), k ∉ Finset.range (2 * N + 1) →
      ((2 * N).choose k : ℤ) * QQ k 0 0 * Mz (2 * N - k) 0 = 0 := by
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [Finset.sum_subset (Finset.range_subset_range.2 (by omega)) hz,
    sum_even (fun k => ((2 * N).choose k : ℤ) * QQ k 0 0 * Mz (2 * N - k) 0) (fun i => by simp [QQ_odd]) (N + 1)]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.mem_range] at ht
  rw [QQ_even, Mz_zero, F, show 2 * N - 2 * t = 2 * (N - t) by omega, bin1_even_zero, bin1_even_neg_one, add_zero]

/-- The odd terms of the entry. -/
theorem a_odd (N : ℕ) : (a (2 * N + 1) : ℤ) = SO N := by
  rw [a_eq_cnt, cnt_eq (2 * N + 1) 0 0 0 (by norm_num) (by norm_num) (by norm_num), Tz,
    show 2 * N + 1 + 1 = 2 * (N + 1) by ring,
    sum_even (fun k => ((2 * N + 1).choose k : ℤ) * QQ k 0 0 * Mz (2 * N + 1 - k) 0) (fun i => by simp [QQ_odd])
      (N + 1)]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [Finset.mem_range] at ht
  rw [QQ_even, Mz_zero, FO, show 2 * N + 1 - 2 * t = 2 * (N - t) + 1 by omega, bin1_odd_zero, bin1_odd_neg_one,
    zero_add]

/-! ### The cross relation between the odd and the even terms -/

/-- The odd summand against the even one. -/
lemma R1 (n k : ℕ) : FO n k * (2 * ((n : ℤ) + 1)) = F (n + 1) k * ((n : ℤ) + 1 - k) := by
  rcases Nat.lt_or_ge n k with h | h
  · have h0 : FO n k = 0 := by
      rw [FO, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [h0, zero_mul]
    rcases Nat.eq_or_lt_of_le h with e | e
    · subst e
      push_cast
      ring
    · rw [F, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  · obtain ⟨M, rfl⟩ : ∃ M, n = k + M := ⟨n - k, by omega⟩
    simp only [FO, F]
    rw [show k + M - k = M by omega, show 2 * (k + M + 1) - 2 * k = 2 * M + 2 by omega,
      show k + M + 1 - k = M + 1 by omega]
    have hA := Nat.choose_mul_succ_eq (2 * (k + M) + 1) (2 * k)
    rw [show 2 * (k + M) + 1 + 1 - 2 * k = 2 * M + 2 by omega,
      show 2 * (k + M) + 1 + 1 = 2 * (k + M + 1) by ring] at hA
    have eA : ((2 * (k + M) + 1).choose (2 * k) : ℤ) * (2 * ((k : ℤ) + M) + 2) =
        ((2 * (k + M + 1)).choose (2 * k) : ℤ) * (2 * M + 2) := by
      have e := congrArg (Nat.cast : ℕ → ℤ) hA
      push_cast at e ⊢
      linear_combination e
    have hG : (2 * M + 2).choose (M + 1) = 2 * (2 * M + 1).choose (M + 1) := by
      rw [show 2 * M + 2 = (2 * M + 1) + 1 by ring, Nat.choose_succ_succ', Nat.choose_symm_half]
      ring
    have eG : ((2 * M + 2).choose (M + 1) : ℤ) = 2 * ((2 * M + 1).choose (M + 1) : ℤ) := by
      exact_mod_cast hG
    push_cast
    linear_combination (q k * ((2 * M + 1).choose (M + 1) : ℤ)) * eA -
      (q k * ((M : ℤ) + 1) * ((2 * (k + M + 1)).choose (2 * k) : ℤ)) * eG

/-- The cross relation, to be shown zero. -/
def X (N : ℕ) : ℤ := ((N : ℤ) + 3) * SO N - 3 * (2 * (N : ℤ) + 1) * S N

/-- Its summand. -/
def xk (N k : ℕ) : ℚ := ((N : ℚ) + 3) * FO N k - 3 * (2 * (N : ℚ) + 1) * F N k

/-- The certificate of (N+2)(N+3) X(N+1) - 2(N+1)(2N+3) X(N): Gx(N, k) = cpx(N, k) F(N + 2, k). -/
def cpx (N k : ℕ) : ℚ :=
  (-2 * ((N : ℚ) + 2) * k - (3 * (N : ℚ) + 4) * (k : ℚ) ^ 2 - ((N : ℚ) - 1) * (k : ℚ) ^ 3 + (k : ℚ) ^ 4) /
    (2 * ((N : ℚ) + 2))

def Gx (N k : ℕ) : ℚ := cpx N k * F (N + 2) k

lemma certx (N k : ℕ) :
    ((N : ℚ) + 2) * ((N : ℚ) + 3) * xk (N + 1) k - 2 * ((N : ℚ) + 1) * (2 * (N : ℚ) + 3) * xk N k =
      Gx N (k + 1) - Gx N k := by
  simp only [xk]
  push_cast
  have r1 := R1 (N + 1) k
  have r0 := R1 N k
  have f1 := Fn (N + 1) k
  have f0 := Fn N k
  have fy := Fk (N + 2) k
  rw [show N + 1 + 1 = N + 2 from rfl] at r1 f1
  push_cast at r1 r0 f1 f0 fy
  have qO1 : (FO (N + 1) k : ℚ) = F (N + 2) k * ((N : ℚ) + 2 - k) / (2 * ((N : ℚ) + 2)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by linear_combination r1 :
      FO (N + 1) k * (2 * ((N : ℤ) + 2)) = F (N + 2) k * ((N : ℤ) + 2 - k))
  have qF1 : (F (N + 1) k : ℚ) = F (N + 2) k * ((N : ℚ) + 2 - k) ^ 2 / (2 * ((N : ℚ) + 2) * (2 * N + 3)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by linear_combination -f1 :
      F (N + 1) k * (2 * ((N : ℤ) + 2) * (2 * N + 3)) = F (N + 2) k * ((N : ℤ) + 2 - k) ^ 2)
  have qO0 : (FO N k : ℚ) = F (N + 1) k * ((N : ℚ) + 1 - k) / (2 * ((N : ℚ) + 1)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by linear_combination r0 :
      FO N k * (2 * ((N : ℤ) + 1)) = F (N + 1) k * ((N : ℤ) + 1 - k))
  have qF0 : (F N k : ℚ) = F (N + 1) k * ((N : ℚ) + 1 - k) ^ 2 / (2 * ((N : ℚ) + 1) * (2 * N + 1)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by linear_combination -f0 :
      F N k * (2 * ((N : ℤ) + 1) * (2 * N + 1)) = F (N + 1) k * ((N : ℤ) + 1 - k) ^ 2)
  have qy : (F (N + 2) (k + 1) : ℚ) =
      4 * (2 * k + 3) * ((N : ℚ) + 2 - k) ^ 2 * F (N + 2) k / ((2 * (k : ℚ) + 2) * (((k : ℚ) + 2) * ((k : ℚ) + 3))) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by linear_combination fy :
      F (N + 2) (k + 1) * ((2 * (k : ℤ) + 2) * (((k : ℤ) + 2) * ((k : ℤ) + 3))) =
        4 * (2 * k + 3) * ((N : ℤ) + 2 - k) ^ 2 * F (N + 2) k)
  simp only [Gx, cpx]
  rw [qO0, qF0, qF1, qO1, qy]
  push_cast
  field_simp
  ring

lemma S_ext (n L : ℕ) (hL : n + 1 ≤ L) : (S n : ℚ) = ∑ k ∈ Finset.range L, (F n k : ℚ) := by
  rw [S, Int.cast_sum]
  refine Finset.sum_subset (Finset.range_subset_range.2 hL) (fun k _ hk => ?_)
  rw [Finset.mem_range, not_lt] at hk
  rw [F, Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma SO_ext (n L : ℕ) (hL : n + 1 ≤ L) : (SO n : ℚ) = ∑ k ∈ Finset.range L, (FO n k : ℚ) := by
  rw [SO, Int.cast_sum]
  refine Finset.sum_subset (Finset.range_subset_range.2 hL) (fun k _ hk => ?_)
  rw [Finset.mem_range, not_lt] at hk
  rw [FO, Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma X_eq_sum (N L : ℕ) (hL : N + 1 ≤ L) : (X N : ℚ) = ∑ k ∈ Finset.range L, xk N k := by
  rw [X]
  push_cast
  rw [SO_ext N L hL, S_ext N L hL, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rfl

theorem rec_X (N : ℕ) : ((N : ℤ) + 2) * ((N : ℤ) + 3) * X (N + 1) - 2 * ((N : ℤ) + 1) * (2 * N + 3) * X N = 0 := by
  have g0 : Gx N 0 = 0 := by simp [Gx, cpx]
  have g1 : Gx N (N + 3) = 0 := by
    rw [Gx, F, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have hq : ((N : ℚ) + 2) * ((N : ℚ) + 3) * X (N + 1) - 2 * ((N : ℚ) + 1) * (2 * N + 3) * X N = 0 := by
    rw [X_eq_sum (N + 1) (N + 3) (by omega), X_eq_sum N (N + 3) (by omega), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun k _ => certx N k), Finset.sum_range_sub (Gx N), g0, g1,
      sub_zero]
  exact_mod_cast hq

lemma X_zero : X 0 = 0 := by
  decide +kernel

lemma X_eq_zero : ∀ N, X N = 0
  | 0 => X_zero
  | N + 1 => by
    have h := rec_X N
    rw [X_eq_zero N, mul_zero, sub_zero] at h
    have hne : ((N : ℤ) + 2) * ((N : ℤ) + 3) ≠ 0 := by positivity
    exact (mul_eq_zero.1 h).resolve_left hne

/-! ### The recurrence -/

/-- Mathar's expression at n = 2N + 7, from the cross relations and the order-2 recurrence of the even terms. -/
lemma mathar_odd (N : ℕ) :
    114 * ((2 * (N : ℤ) + 7) + 5) * ((2 * (N : ℤ) + 7) + 4) * ((2 * (N : ℤ) + 7) + 2) * SO (N + 3) +
      (-1669 * (2 * (N : ℤ) + 7) ^ 3 - 12592 * (2 * (N : ℤ) + 7) ^ 2 - 26619 * (2 * (N : ℤ) + 7) - 13644) * S (N + 3) +
      6 * (19 * (2 * (N : ℤ) + 7) ^ 3 + 2125 * (2 * (N : ℤ) + 7) ^ 2 + 4411 * (2 * (N : ℤ) + 7) - 1131) * SO (N + 2) +
      8 * (7895 * (2 * (N : ℤ) + 7) ^ 3 - 9549 * (2 * (N : ℤ) + 7) ^ 2 - 22925 * (2 * (N : ℤ) + 7) + 14082) * S (N + 2) +
      48 * (-3553 * (2 * (N : ℤ) + 7) ^ 3 + 14958 * (2 * (N : ℤ) + 7) ^ 2 - 6986 * (2 * (N : ℤ) + 7) - 16383) * SO (N + 1) +
      (-432) * ((2 * (N : ℤ) + 7) - 4) * (223 * (2 * (N : ℤ) + 7) ^ 2 - 1110 * (2 * (N : ℤ) + 7) + 1898) * S (N + 1) +
      864 * ((2 * (N : ℤ) + 7) - 5) * (779 * (2 * (N : ℤ) + 7) - 1962) * ((2 * (N : ℤ) + 7) - 4) * SO N +
      (-518400) * ((2 * (N : ℤ) + 7) - 5) * ((2 * (N : ℤ) + 7) - 6) * ((2 * (N : ℤ) + 7) - 4) * S N = 0 := by
  have hX0 := X_eq_zero N
  have hX1 := X_eq_zero (N + 1)
  have hX2 := X_eq_zero (N + 2)
  have hX3 := X_eq_zero (N + 3)
  have he0 := e_eq_zero N
  have he1 := e_eq_zero (N + 1)
  simp only [X, e, p0, p1, p2, Nat.add_assoc, Nat.reduceAdd] at hX0 hX1 hX2 hX3 he0 he1
  push_cast at hX0 hX1 hX2 hX3 he0 he1
  have hD : (((N : ℤ) + 3) * ((N : ℤ) + 4) * ((N : ℤ) + 5) * ((N : ℤ) + 6) : ℤ) ≠ 0 := by positivity
  refine (mul_eq_zero.1 ?_).resolve_left hD
  linear_combination (2171681280 + 5927872896 * (N : ℤ) + 6164261568 * (N : ℤ) ^ 2 + 3126739968 * (N : ℤ) ^ 3
    + 819578304 * (N : ℤ) ^ 4 + 106292736 * (N : ℤ) ^ 5 + 5384448 * (N : ℤ) ^ 6) * hX0 + (-2380415040
    - 4429924128 * (N : ℤ) - 3335668704 * (N : ℤ) ^ 2 - 1300726176 * (N : ℤ) ^ 3 - 277013856 * (N : ℤ) ^ 4
    - 30554688 * (N : ℤ) ^ 5 - 1364352 * (N : ℤ) ^ 6) * hX1 + (60647616 + 77413968 * (N : ℤ)
    + 39257928 * (N : ℤ) ^ 2 + 9943920 * (N : ℤ) ^ 3 + 1280184 * (N : ℤ) ^ 4 + 72432 * (N : ℤ) ^ 5
    + 912 * (N : ℤ) ^ 6) * hX2 + (8125920 + 11002824 * (N : ℤ) + 6133428 * (N : ℤ) ^ 2 + 1803480 * (N : ℤ) ^ 3
    + 295260 * (N : ℤ) ^ 4 + 25536 * (N : ℤ) ^ 5 + 912 * (N : ℤ) ^ 6) * hX3 + (12489120 + 10445904 * (N : ℤ)
    + 2567376 * (N : ℤ) ^ 2 + 195552 * (N : ℤ) ^ 3) * he0 + (-823896 - 553788 * (N : ℤ) - 116692 * (N : ℤ) ^ 2
    - 7880 * (N : ℤ) ^ 3) * he1

/-- Mathar's expression at n = 2N + 8, from the cross relations and the order-2 recurrence of the even terms. -/
lemma mathar_even (N : ℕ) :
    114 * ((2 * (N : ℤ) + 8) + 5) * ((2 * (N : ℤ) + 8) + 4) * ((2 * (N : ℤ) + 8) + 2) * S (N + 4) +
      (-1669 * (2 * (N : ℤ) + 8) ^ 3 - 12592 * (2 * (N : ℤ) + 8) ^ 2 - 26619 * (2 * (N : ℤ) + 8) - 13644) * SO (N + 3) +
      6 * (19 * (2 * (N : ℤ) + 8) ^ 3 + 2125 * (2 * (N : ℤ) + 8) ^ 2 + 4411 * (2 * (N : ℤ) + 8) - 1131) * S (N + 3) +
      8 * (7895 * (2 * (N : ℤ) + 8) ^ 3 - 9549 * (2 * (N : ℤ) + 8) ^ 2 - 22925 * (2 * (N : ℤ) + 8) + 14082) * SO (N + 2) +
      48 * (-3553 * (2 * (N : ℤ) + 8) ^ 3 + 14958 * (2 * (N : ℤ) + 8) ^ 2 - 6986 * (2 * (N : ℤ) + 8) - 16383) * S (N + 2) +
      (-432) * ((2 * (N : ℤ) + 8) - 4) * (223 * (2 * (N : ℤ) + 8) ^ 2 - 1110 * (2 * (N : ℤ) + 8) + 1898) * SO (N + 1) +
      864 * ((2 * (N : ℤ) + 8) - 5) * (779 * (2 * (N : ℤ) + 8) - 1962) * ((2 * (N : ℤ) + 8) - 4) * S (N + 1) +
      (-518400) * ((2 * (N : ℤ) + 8) - 5) * ((2 * (N : ℤ) + 8) - 6) * ((2 * (N : ℤ) + 8) - 4) * SO N = 0 := by
  have hX0 := X_eq_zero N
  have hX1 := X_eq_zero (N + 1)
  have hX2 := X_eq_zero (N + 2)
  have hX3 := X_eq_zero (N + 3)
  have he0 := e_eq_zero N
  have he1 := e_eq_zero (N + 1)
  have he2 := e_eq_zero (N + 2)
  simp only [X, e, p0, p1, p2, Nat.add_assoc, Nat.reduceAdd] at hX0 hX1 hX2 hX3 he0 he1 he2
  push_cast at hX0 hX1 hX2 hX3 he0 he1 he2
  have hD : (((N : ℤ) + 3) * ((N : ℤ) + 4) * ((N : ℤ) + 5) * ((N : ℤ) + 6) : ℤ) ≠ 0 := by positivity
  refine (mul_eq_zero.1 ?_).resolve_left hD
  linear_combination (-1492992000 - 4155494400 * (N : ℤ) - 4420915200 * (N : ℤ) ^ 2 - 2295475200 * (N : ℤ) ^ 3
    - 613785600 * (N : ℤ) ^ 4 - 80870400 * (N : ℤ) ^ 5 - 4147200 * (N : ℤ) ^ 6) * hX0 + (-1133740800
    - 2125025280 * (N : ℤ) - 1629336384 * (N : ℤ) ^ 2 - 653761152 * (N : ℤ) ^ 3 - 144389952 * (N : ℤ) ^ 4
    - 16578432 * (N : ℤ) ^ 5 - 770688 * (N : ℤ) ^ 6) * hX1 + (1878788736 + 2952922464 * (N : ℤ)
    + 1911659952 * (N : ℤ) ^ 2 + 652142464 * (N : ℤ) ^ 3 + 123578512 * (N : ℤ) ^ 4 + 12326432 * (N : ℤ) ^ 5
    + 505280 * (N : ℤ) ^ 6) * hX2 + (-113220720 - 154514244 * (N : ℤ) - 86842330 * (N : ℤ) ^ 2
    - 25750892 * (N : ℤ) ^ 3 - 4251726 * (N : ℤ) ^ 4 - 370816 * (N : ℤ) ^ 5 - 13352 * (N : ℤ) ^ 6) * hX3 +
    (-10368000 - 8985600 * (N : ℤ) - 2246400 * (N : ℤ) ^ 2 - 172800 * (N : ℤ) ^ 3) * he0 + (-1910304
    - 1724112 * (N : ℤ) - 490608 * (N : ℤ) ^ 2 - 42720 * (N : ℤ) ^ 3) * he1 + (71136 + 52440 * (N : ℤ)
    + 12312 * (N : ℤ) ^ 2 + 912 * (N : ℤ) ^ 3) * he2

/-- Mathar's recurrence, for every n ≥ 7. -/
theorem conjecture :
    ∀ n : ℕ, 7 ≤ n →
    114 * ((n : ℤ) + 5) * ((n : ℤ) + 4) * ((n : ℤ) + 2) * (a n : ℤ) +
      (-1669 * (n : ℤ) ^ 3 - 12592 * (n : ℤ) ^ 2 - 26619 * (n : ℤ) - 13644) * (a (n - 1) : ℤ) +
      6 * (19 * (n : ℤ) ^ 3 + 2125 * (n : ℤ) ^ 2 + 4411 * (n : ℤ) - 1131) * (a (n - 2) : ℤ) +
      8 * (7895 * (n : ℤ) ^ 3 - 9549 * (n : ℤ) ^ 2 - 22925 * (n : ℤ) + 14082) * (a (n - 3) : ℤ) +
      48 * (-3553 * (n : ℤ) ^ 3 + 14958 * (n : ℤ) ^ 2 - 6986 * (n : ℤ) - 16383) * (a (n - 4) : ℤ) -
      432 * ((n : ℤ) - 4) * (223 * (n : ℤ) ^ 2 - 1110 * (n : ℤ) + 1898) * (a (n - 5) : ℤ) +
      864 * ((n : ℤ) - 5) * (779 * (n : ℤ) - 1962) * ((n : ℤ) - 4) * (a (n - 6) : ℤ) -
      518400 * ((n : ℤ) - 5) * ((n : ℤ) - 6) * ((n : ℤ) - 4) * (a (n - 7) : ℤ) = 0 := by
  intro n hn
  obtain ⟨N, rfl | rfl⟩ : ∃ N, n = 2 * N + 7 ∨ n = 2 * N + 8 := ⟨(n - 7) / 2, by omega⟩
  · rw [show 2 * N + 7 - 1 = 2 * (N + 3) by omega, show 2 * N + 7 - 2 = 2 * (N + 2) + 1 by omega,
      show 2 * N + 7 - 3 = 2 * (N + 2) by omega, show 2 * N + 7 - 4 = 2 * (N + 1) + 1 by omega,
      show 2 * N + 7 - 5 = 2 * (N + 1) by omega, show 2 * N + 7 - 6 = 2 * N + 1 by omega,
      show 2 * N + 7 - 7 = 2 * N by omega, show 2 * N + 7 = 2 * (N + 3) + 1 by ring,
      a_even, a_even, a_even, a_even, a_odd, a_odd, a_odd, a_odd]
    push_cast
    linear_combination mathar_odd N
  · rw [show 2 * N + 8 - 1 = 2 * (N + 3) + 1 by omega, show 2 * N + 8 - 2 = 2 * (N + 3) by omega,
      show 2 * N + 8 - 3 = 2 * (N + 2) + 1 by omega, show 2 * N + 8 - 4 = 2 * (N + 2) by omega,
      show 2 * N + 8 - 5 = 2 * (N + 1) + 1 by omega, show 2 * N + 8 - 6 = 2 * (N + 1) by omega,
      show 2 * N + 8 - 7 = 2 * N + 1 by omega, show 2 * N + 8 = 2 * (N + 4) by ring,
      a_even, a_even, a_even, a_even, a_odd, a_odd, a_odd, a_odd]
    push_cast
    linear_combination mathar_even N

end OMA.S_oeis_a302179

theorem OMA.solution : type_of% @OMA.S_oeis_a302179.main :=
  OMA.S_oeis_a302179.conjecture
