import OMAStatements.S_oeis_a174510

namespace OMA.S_oeis_a174510

/-- `t = (sqrt 3 - 1) / 2 = (1 + sqrt 3)⁻¹`. -/
noncomputable def t : ℝ := (Real.sqrt 3 - 1) / 2

/-- `s = 2 - sqrt 3 = 2 * t^2`. -/
noncomputable def s : ℝ := 2 - Real.sqrt 3

/-- `R = -s`. -/
noncomputable def R : ℝ := -s

lemma lt_sqrt3 : (17 : ℝ) / 10 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sqrt3_lt : Real.sqrt 3 < 7 / 4 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma t_gt : (7 : ℝ) / 20 < t := by unfold t; linarith [lt_sqrt3]
lemma t_pos : 0 < t := by linarith [t_gt]
lemma t_lt : t < 3 / 8 := by unfold t; linarith [sqrt3_lt]

lemma s_gt : (1 : ℝ) / 4 < s := by unfold s; linarith [sqrt3_lt]
lemma s_pos : 0 < s := by linarith [s_gt]
lemma s_lt : s < 3 / 10 := by unfold s; linarith [lt_sqrt3]

lemma s_eq : s = 2 * t ^ 2 := by
  unfold s t; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma t_sq : 2 * t ^ 2 = 1 - 2 * t := by
  unfold t; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

lemma tpow_pos (k : ℕ) : 0 < t ^ k := pow_pos t_pos k
lemma tpow_nonneg (k : ℕ) : 0 ≤ t ^ k := (tpow_pos k).le
lemma spow_pos (k : ℕ) : 0 < s ^ k := pow_pos s_pos k
lemma spow_nonneg (k : ℕ) : 0 ≤ s ^ k := (spow_pos k).le

lemma tpow_lt_one (k : ℕ) (hk : k ≠ 0) : t ^ k < 1 :=
  pow_lt_one₀ t_pos.le (by linarith [t_lt]) hk

lemma spow_lt_one (k : ℕ) (hk : k ≠ 0) : s ^ k < 1 :=
  pow_lt_one₀ s_pos.le (by linarith [s_lt]) hk

lemma abs_R : |R| = s := by
  unfold R; rw [abs_neg, abs_of_pos s_pos]

lemma abs_R_ge : (1 : ℝ) / 4 ≤ |R| := by rw [abs_R]; linarith [s_gt]
lemma abs_R_le : |R| ≤ 3 / 10 := by rw [abs_R]; linarith [s_lt]
lemma abs_R_lt_one : |R| < 1 := by linarith [abs_R_le]

lemma one_sub_R_ge : (5 : ℝ) / 4 ≤ |1 - R| := by
  unfold R; rw [sub_neg_eq_add, abs_of_pos (by linarith [s_pos])]; linarith [s_gt]

lemma one_sub_R_pow_ge (k : ℕ) (hk : 2 ≤ k) : (91 : ℝ) / 100 ≤ |1 - R ^ k| := by
  have h1 : |R ^ k| ≤ 9 / 100 := by
    rw [abs_pow]
    calc |R| ^ k ≤ |R| ^ 2 := pow_le_pow_of_le_one (abs_nonneg R) abs_R_lt_one.le hk
      _ ≤ (3 / 10) ^ 2 := pow_le_pow_left₀ (abs_nonneg R) abs_R_le 2
      _ = 9 / 100 := by norm_num
  have h2 := abs_sub_abs_le_abs_sub (1 : ℝ) (R ^ k)
  rw [abs_one] at h2
  linarith

lemma den_ne_zero (j : ℕ) : 1 - R ^ (j + 1) ≠ 0 := by
  cases j with
  | zero =>
    have := one_sub_R_ge
    intro h; rw [pow_one] at h; rw [h, abs_zero] at this; linarith
  | succ j =>
    have := one_sub_R_pow_ge (j + 2) (by omega)
    intro h; rw [h, abs_zero] at this; linarith

lemma A_formula (n : ℕ) : (A080040 n : ℝ) = (-2 * t) ^ n + (t ^ n)⁻¹ := by
  have ht := t_pos
  set p := t⁻¹ with hp
  have htp : t * p = 1 := mul_inv_cancel₀ ht.ne'
  have hp2 : p ^ 2 = 2 * p + 2 := by
    linear_combination (-p ^ 2) * t_sq + (2 * t * p + 2 * p + 2) * htp
  have hnt2 : (-2 * t) ^ 2 = 2 * (-2 * t) + 2 := by
    linear_combination 2 * t_sq
  have key : ∀ n, (A080040 n : ℝ) = (-2 * t) ^ n + p ^ n ∧
      (A080040 (n + 1) : ℝ) = (-2 * t) ^ (n + 1) + p ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [A080040]; norm_num, ?_⟩
      simp only [A080040, zero_add, pow_one]
      push_cast
      linear_combination p * t_sq - (2 * t + 2) * htp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show k + 1 + 1 = k + 2 from rfl, A080040]
      push_cast
      rw [ih.1, ih.2]
      linear_combination (-(-2 * t) ^ k) * hnt2 + (-p ^ k) * hp2
  rw [(key n).1, hp, inv_pow]

/-- Exact divisibility by powers of 2 so `A080040(2k+1)/2^k` and `A080040(2k)/2^k` are integers. -/
lemma A_dvd : ∀ k : ℕ, (2 : ℤ) ^ k ∣ A080040 (2 * k) ∧ (2 : ℤ) ^ k ∣ A080040 (2 * k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
    have h1 : A080040 (2 * (k + 1)) = (2 : ℤ) ^ (k + 1) * (b + a) := by
      rw [show 2 * (k + 1) = (2 * k) + 2 by ring, A080040, ha, hb, pow_succ]; ring
    have h2 : A080040 (2 * (k + 1) + 1) = (2 : ℤ) ^ (k + 1) * (2 * (b + a) + b) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, A080040,
        show 2 * k + 1 + 1 = 2 * (k + 1) by ring, h1, hb, pow_succ]; ring
    exact ⟨⟨b + a, h1⟩, ⟨2 * (b + a) + b, h2⟩⟩

lemma A_odd_int (k : ℕ) :
    ((A080040 (2 * k + 1) / (2 : ℤ) ^ k : ℤ) : ℝ) = (A080040 (2 * k + 1) : ℝ) / (2 : ℝ) ^ k := by
  obtain ⟨m, hm⟩ := (A_dvd k).2
  have h2 : ((2 : ℤ) ^ k) ≠ 0 := by positivity
  rw [hm, Int.mul_ediv_cancel_left _ h2]
  push_cast
  have h2r : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

lemma A_even_int (k : ℕ) :
    ((A080040 (2 * k) / (2 : ℤ) ^ k : ℤ) : ℝ) = (A080040 (2 * k) : ℝ) / (2 : ℝ) ^ k := by
  obtain ⟨m, hm⟩ := (A_dvd k).1
  have h2 : ((2 : ℤ) ^ k) ≠ 0 := by positivity
  rw [hm, Int.mul_ediv_cancel_left _ h2]
  push_cast
  have h2r : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

/-- Coefficients of the auxiliary q-series with base `R = -s`. -/
noncomputable def c (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => c a j * R ^ j * (1 - a * R ^ j) / (1 - R ^ (j + 1))

noncomputable def H (a z : ℝ) : ℝ := ∑' j : ℕ, c a j * z ^ j

/-- Uniform bound `|c a j| ≤ (16/5) * (1/2)^j` for `|a| ≤ 1`. -/
lemma abs_c_le {a : ℝ} (ha : |a| ≤ 1) (j : ℕ) : |c a j| ≤ (16 / 5) * (1 / 2) ^ j := by
  have step : ∀ j : ℕ, |c a (j + 1)| ≤ (8 / 5) * (1 / 2) ^ j := by
    intro j
    induction j with
    | zero =>
      simp only [c, pow_zero, mul_one, zero_add, pow_one, one_mul]
      rw [abs_div]
      have hden := one_sub_R_ge
      have hnum : |1 - a| ≤ 2 := by
        calc |1 - a| ≤ |1| + |a| := abs_sub 1 a
          _ ≤ 1 + 1 := by rw [abs_one]; linarith
          _ = 2 := by norm_num
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    | succ j ih =>
      rw [show c a (j + 1 + 1) = c a (j + 1) * R ^ (j + 1) * (1 - a * R ^ (j + 1)) /
        (1 - R ^ (j + 1 + 1)) from rfl]
      rw [abs_div, abs_mul, abs_mul]
      have hden := one_sub_R_pow_ge (j + 1 + 1) (by omega)
      rw [div_le_iff₀ (by linarith)]
      have hR : |R ^ (j + 1)| ≤ 3 / 10 := by
        rw [abs_pow]
        calc |R| ^ (j + 1) ≤ |R| ^ 1 := pow_le_pow_of_le_one (abs_nonneg R) abs_R_lt_one.le (by omega)
          _ = |R| := pow_one _
          _ ≤ 3 / 10 := abs_R_le
      have h1a : |1 - a * R ^ (j + 1)| ≤ 13 / 10 := by
        calc |1 - a * R ^ (j + 1)| ≤ |1| + |a * R ^ (j + 1)| := abs_sub _ _
          _ = 1 + |a| * |R ^ (j + 1)| := by rw [abs_one, abs_mul]
          _ ≤ 1 + 1 * (3 / 10) := by nlinarith [abs_nonneg a, abs_nonneg (R ^ (j + 1))]
          _ = 13 / 10 := by norm_num
      have hpow : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
      have hmul : |c a (j + 1)| * |R ^ (j + 1)| * |1 - a * R ^ (j + 1)| ≤
          ((8 / 5) * (1 / 2) ^ j) * (3 / 10) * (13 / 10) := by
        apply mul_le_mul (mul_le_mul ih hR (abs_nonneg _) (by positivity)) h1a
          (abs_nonneg _) (by positivity)
      rw [pow_succ ((1 : ℝ) / 2) j]
      nlinarith
  cases j with
  | zero => simp [c]; norm_num
  | succ j => have := step j; rw [pow_succ]; linarith

lemma summable_bound : Summable (fun j : ℕ => ((16 : ℝ) / 5) * (1 / 2) ^ j) :=
  (summable_geometric_two).mul_left _

lemma summable_term {a z : ℝ} (ha : |a| ≤ 1) (hz : |z| ≤ 1) :
    Summable (fun j => c a j * z ^ j) := by
  refine Summable.of_norm_bounded summable_bound (fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |c a j| * |z| ^ j ≤ (16 / 5) * (1 / 2) ^ j * 1 :=
        mul_le_mul (abs_c_le ha j) (pow_le_one₀ (abs_nonneg z) hz) (by positivity) (by positivity)
    _ = _ := by ring

lemma abs_H_sub_one_le {a z r : ℝ} (ha : |a| ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 3 / 10)
    (hz : |z| ≤ r) : |H a z - 1| ≤ (16 / 5) * (1 / 2 * r) / (1 - 1 / 2 * r) := by
  have hz1 : |z| ≤ 1 := by linarith
  have S := summable_term ha hz1
  have hsplit : H a z - 1 = ∑' j : ℕ, c a (j + 1) * z ^ (j + 1) := by
    unfold H
    rw [S.tsum_eq_zero_add]
    simp [c]
  rw [hsplit]
  have S' : Summable (fun j : ℕ => c a (j + 1) * z ^ (j + 1)) := (summable_nat_add_iff 1).mpr S
  have hq0 : 0 ≤ (1 : ℝ) / 2 * r := by positivity
  have hq1 : (1 : ℝ) / 2 * r < 1 := by linarith
  have Sb : Summable (fun j : ℕ => (16 / 5) * (1 / 2 * r) * (1 / 2 * r) ^ j) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hbound : ∀ j : ℕ, ‖c a (j + 1) * z ^ (j + 1)‖ ≤ (16 / 5) * (1 / 2 * r) * (1 / 2 * r) ^ j := by
    intro j
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hc := abs_c_le ha (j + 1)
    have hzp : |z| ^ (j + 1) ≤ r ^ (j + 1) := pow_le_pow_left₀ (abs_nonneg z) hz (j + 1)
    calc |c a (j + 1)| * |z| ^ (j + 1) ≤ ((16 / 5) * (1 / 2) ^ (j + 1)) * r ^ (j + 1) :=
          mul_le_mul hc hzp (by positivity) (by positivity)
      _ = (16 / 5) * (1 / 2 * r) * (1 / 2 * r) ^ j := by rw [pow_succ, pow_succ, mul_pow]; ring
  calc |∑' j : ℕ, c a (j + 1) * z ^ (j + 1)|
      = ‖∑' j : ℕ, c a (j + 1) * z ^ (j + 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : ℕ, ‖c a (j + 1) * z ^ (j + 1)‖ := norm_tsum_le_tsum_norm S'.norm
    _ ≤ ∑' j : ℕ, (16 / 5) * (1 / 2 * r) * (1 / 2 * r) ^ j := S'.norm.tsum_le_tsum hbound Sb
    _ = (16 / 5) * (1 / 2 * r) * (1 - 1 / 2 * r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    _ = (16 / 5) * (1 / 2 * r) / (1 - 1 / 2 * r) := by ring

lemma H_pos {a z : ℝ} (ha : |a| ≤ 1) (hz : |z| ≤ 3 / 10) : 0 < H a z := by
  have h := abs_H_sub_one_le ha (by norm_num) le_rfl hz
  norm_num at h
  linarith [(abs_le.mp h).1]

lemma H_bounds_small {a z : ℝ} (ha : |a| ≤ 1) (hz : |z| ≤ 9 / 100) :
    4 / 5 ≤ H a z ∧ H a z ≤ 6 / 5 := by
  have h := abs_H_sub_one_le ha (by norm_num) (by norm_num) hz
  norm_num at h
  have ⟨h1, h2⟩ := abs_le.mp h
  constructor <;> linarith

lemma cX (a : ℝ) (j : ℕ) : c a j * (1 - a * R ^ j) = (1 - a) * c (a * R) j := by
  induction j with
  | zero => simp [c]
  | succ j ih =>
    simp only [c]
    have hd := den_ne_zero j
    rw [show c a j * R ^ j * (1 - a * R ^ j) = (c a j * (1 - a * R ^ j)) * R ^ j by ring, ih]
    field_simp
    ring

lemma cR1 (a : ℝ) (j : ℕ) :
    c a (j + 1) = c (a * R) (j + 1) - a * R ^ j * c (a * R) j := by
  have h := cX a j
  have hd := den_ne_zero j
  simp only [c]
  rw [mul_assoc (c a j), mul_comm (R ^ j), ← mul_assoc, h]
  field_simp
  ring

lemma abs_mul_R_le {a : ℝ} (ha : |a| ≤ 1) : |a * R| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |R| ≤ 1 * 1 := mul_le_mul ha abs_R_lt_one.le (abs_nonneg R) zero_le_one
    _ = 1 := one_mul 1

/-- `H a z = H (a R) z - a z H (a R) (z R)`. -/
lemma HR1 {a z : ℝ} (ha : |a| ≤ 1) (hz : |z| ≤ 1) :
    H a z = H (a * R) z - a * z * H (a * R) (z * R) := by
  have hb := abs_mul_R_le ha
  have hw := abs_mul_R_le hz
  have S1 := summable_term ha hz
  have S2 := summable_term hb hz
  have S3 := summable_term hb hw
  unfold H
  rw [S1.tsum_eq_zero_add, S2.tsum_eq_zero_add]
  have S2' := (summable_nat_add_iff 1).mpr S2
  have e : ∀ j : ℕ, c a (j + 1) * z ^ (j + 1) =
      c (a * R) (j + 1) * z ^ (j + 1) - a * z * (c (a * R) j * (z * R) ^ j) := by
    intro j; rw [cR1, mul_pow]; ring
  simp_rw [e]
  rw [S2'.tsum_sub (S3.mul_left _), tsum_mul_left]
  simp [c]; ring

/-- `H a z - a H a (z R) = (1 - a) H (a R) z`. -/
lemma HR2 {a z : ℝ} (ha : |a| ≤ 1) (hz : |z| ≤ 1) :
    H a z - a * H a (z * R) = (1 - a) * H (a * R) z := by
  have hb := abs_mul_R_le ha
  have hw := abs_mul_R_le hz
  have S1 := summable_term ha hz
  have S3 := summable_term ha hw
  unfold H
  rw [← tsum_mul_left, ← tsum_mul_left, ← S1.tsum_sub (S3.mul_left _)]
  congr 1; ext j
  rw [show (1 - a) * (c (a * R) j * z ^ j) = ((1 - a) * c (a * R) j) * z ^ j by ring,
    ← cX, mul_pow]; ring

lemma abs_t_le : |t| ≤ 1 := by rw [abs_of_pos t_pos]; linarith [t_lt]

/-- The `a = t` three-term relation `H t z = (1 + z) H t (z R) - t z H t (z R^2)`. -/
lemma HR3 {z : ℝ} (hz : |z| ≤ 1) :
    H t z = (1 + z) * H t (z * R) - t * z * H t (z * R * R) := by
  have hw := abs_mul_R_le hz
  have h1 := HR1 abs_t_le hz
  have h2 := HR2 abs_t_le hz
  have h3 := HR2 abs_t_le hw
  have ht := t_pos
  have : t * (H t z - ((1 + z) * H t (z * R) - t * z * H t (z * R * R))) = 0 := by
    linear_combination (-(1 - t)) * h1 + h2 - t * z * h3
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h ht.ne'
  · linarith

lemma K_step {a : ℝ} (ha : |a| ≤ 1) :
    H a R = (1 - a * R) * H (a * R ^ 2) R := by
  have hb := abs_mul_R_le ha
  rw [HR1 ha abs_R_lt_one.le]
  have := HR2 hb abs_R_lt_one.le
  rw [show a * R * R = a * R ^ 2 by ring] at this
  linear_combination this

lemma M_step {a : ℝ} (ha : |a| ≤ 1) :
    H a R - a * H a (R ^ 2) =
      (1 - a) * (H (a * R ^ 2) R - (a * R ^ 2) * H (a * R ^ 2) (R ^ 2)) := by
  have hb := abs_mul_R_le ha
  have h2 := HR2 ha abs_R_lt_one.le
  rw [show R * R = R ^ 2 by ring] at h2
  rw [h2, HR1 hb abs_R_lt_one.le]
  rw [show a * R * R = a * R ^ 2 by ring, show R * R = R ^ 2 by ring]

open Filter Topology Finset

lemma ts_abs_le (N : ℕ) : |t * s ^ (2 * N)| ≤ 1 := by
  rw [abs_mul, abs_of_pos t_pos, abs_of_nonneg (spow_nonneg _)]
  calc t * s ^ (2 * N) ≤ 1 * 1 :=
        mul_le_mul (by linarith [t_lt]) (pow_le_one₀ s_pos.le (by linarith [s_lt])) (spow_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma K_prod (N : ℕ) :
    H t R = (∏ m ∈ range N, (1 + t * s ^ (2 * m + 1))) * H (t * s ^ (2 * N)) R := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, K_step (ts_abs_le N), prod_range_succ]
    have e1 : 1 - t * s ^ (2 * N) * R = 1 + t * s ^ (2 * N + 1) := by
      unfold R; ring
    have e2 : t * s ^ (2 * N) * R ^ 2 = t * s ^ (2 * (N + 1)) := by
      unfold R; ring
    rw [e1, e2]; ring

/-- `M a = H a R - a * H a (R^2)`. -/
noncomputable def M (a : ℝ) : ℝ := H a R - a * H a (R ^ 2)

lemma M_prod (N : ℕ) :
    M t = (∏ m ∈ range N, (1 - t * s ^ (2 * m))) * M (t * s ^ (2 * N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih]; unfold M
    rw [M_step (ts_abs_le N), prod_range_succ]
    have e2 : t * s ^ (2 * N) * R ^ 2 = t * s ^ (2 * (N + 1)) := by
      unfold R; ring
    rw [e2]; ring

lemma M_pos {a : ℝ} (ha : |a| ≤ 1) (ha_lt : a < 1) : 0 < M a := by
  have hb := abs_mul_R_le ha
  have h := HR2 ha abs_R_lt_one.le
  rw [show R * R = R ^ 2 by ring] at h
  unfold M; rw [h]
  have hH := H_pos hb abs_R_le
  nlinarith

lemma continuous_c (j : ℕ) : Continuous (fun a => c a j) := by
  induction j with
  | zero => simp only [c]; exact continuous_const
  | succ j ih =>
    show Continuous (fun a => c a j * R ^ j * (1 - a * R ^ j) / (1 - R ^ (j + 1)))
    exact ((ih.mul continuous_const).mul (continuous_const.sub (continuous_id.mul continuous_const))).div_const _

lemma tendsto_ts2 : Tendsto (fun N : ℕ => t * s ^ (2 * N)) atTop (𝓝 0) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (spow_nonneg 2) (spow_lt_one 2 (by norm_num))
  have h2 : Tendsto (fun N : ℕ => t * (s ^ 2) ^ N) atTop (𝓝 (t * 0)) := h1.const_mul t
  simpa [pow_mul] using h2

lemma H_tendsto {z : ℝ} (hz : |z| ≤ 1) :
    Tendsto (fun N : ℕ => H (t * s ^ (2 * N)) z) atTop (𝓝 (H 0 z)) := by
  unfold H
  apply tendsto_tsum_of_dominated_convergence summable_bound
  · intro j
    have h1 := ((continuous_c j).tendsto 0).comp tendsto_ts2
    exact h1.mul_const _
  · refine Eventually.of_forall (fun N j => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |c (t * s ^ (2 * N)) j| * |z| ^ j ≤ (16 / 5) * (1 / 2) ^ j * 1 :=
          mul_le_mul (abs_c_le (ts_abs_le N) j) (pow_le_one₀ (abs_nonneg z) hz) (by positivity) (by positivity)
      _ = _ := by ring

lemma partial_prod_tendsto :
    Tendsto (fun N : ℕ => (∏ m ∈ range N, (1 + t * s ^ (2 * m + 1))) /
      (∏ m ∈ range N, (1 - t * s ^ (2 * m)))) atTop (𝓝 (H t R / M t)) := by
  have hK : Tendsto (fun N : ℕ => H (t * s ^ (2 * N)) R) atTop (𝓝 (H 0 R)) :=
    H_tendsto abs_R_lt_one.le
  have hR2 : |R ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg R) abs_R_lt_one.le
  have hM : Tendsto (fun N : ℕ => M (t * s ^ (2 * N))) atTop (𝓝 (H 0 R)) := by
    have := hK.sub (tendsto_ts2.mul (H_tendsto hR2))
    simpa [M] using this
  have h0 : H 0 R ≠ 0 := (H_pos (by simp) abs_R_le).ne'
  have hlim : Tendsto (fun N : ℕ => H t R / M t * (M (t * s ^ (2 * N)) / H (t * s ^ (2 * N)) R))
      atTop (𝓝 (H t R / M t * (H 0 R / H 0 R))) :=
    (hM.div hK h0).const_mul _
  rw [div_self h0, mul_one] at hlim
  refine hlim.congr (fun N => ?_)
  have hlt : t * s ^ (2 * N) < 1 := by
    have h1 : s ^ (2 * N) ≤ 1 := pow_le_one₀ s_pos.le (by linarith [s_lt])
    nlinarith [t_pos, t_lt]
  have hKN := (H_pos (ts_abs_le N) abs_R_le).ne'
  have hMN := (M_pos (ts_abs_le N) hlt).ne'
  have hM1 := (M_pos abs_t_le (by linarith [t_lt])).ne'
  rw [K_prod N, M_prod N]
  have hp : (∏ m ∈ range N, (1 - t * s ^ (2 * m))) ≠ 0 := by
    rw [prod_ne_zero_iff]; intro m _
    have h1 : s ^ (2 * m) ≤ 1 := pow_le_one₀ s_pos.le (by linarith [s_lt])
    nlinarith [t_pos, t_lt]
  field_simp

/-- The double series. -/
noncomputable def F (p : ℕ × ℕ) : ℝ :=
  (-1) ^ p.2 * (((-1) ^ p.2 * (t * s ^ p.2)) ^ (p.1 + 1) / ((p.1 : ℝ) + 1))

lemma summable_F : Summable F := by
  have hg1 : Summable (fun n : ℕ => t ^ n) :=
    summable_geometric_of_lt_one t_pos.le (by linarith [t_lt])
  have hg2 : Summable (fun k : ℕ => s ^ k) :=
    summable_geometric_of_lt_one s_pos.le (by linarith [s_lt])
  have hprod := hg1.mul_of_nonneg hg2 (fun n => tpow_nonneg n) (fun k => spow_nonneg k)
  refine Summable.of_norm_bounded hprod (fun p => ?_)
  obtain ⟨n, k⟩ := p
  rw [Real.norm_eq_abs, F, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
    abs_pow, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (mul_nonneg t_pos.le (spow_nonneg _)),
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h1 : (t * s ^ k) ^ (n + 1) ≤ t ^ n * s ^ k := by
    rw [mul_pow, ← pow_mul]
    have ht1 : t ^ (n + 1) ≤ t ^ n := pow_le_pow_of_le_one t_pos.le (by linarith [t_lt]) (by omega)
    have hs1 : s ^ (k * (n + 1)) ≤ s ^ k := pow_le_pow_of_le_one s_pos.le (by linarith [s_lt]) (by nlinarith)
    exact mul_le_mul ht1 hs1 (spow_nonneg _) (tpow_nonneg _)
  have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc (t * s ^ k) ^ (n + 1) / ((n : ℝ) + 1) ≤ (t * s ^ k) ^ (n + 1) :=
        div_le_self (pow_nonneg (mul_nonneg t_pos.le (spow_nonneg _)) _) h2
    _ ≤ _ := h1

lemma fiber_n (n : ℕ) :
    HasSum (fun k => F (n, k)) (1 / (((n : ℝ) + 1) * (A080040 (n + 1) : ℝ))) := by
  have hr1 : |(-1 : ℝ) ^ n * s ^ (n + 1)| < 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (spow_nonneg _)]
    exact spow_lt_one _ (by omega)
  have h := (hasSum_geometric_of_abs_lt_one hr1).mul_left (t ^ (n + 1) / ((n : ℝ) + 1))
  have e : ∀ k : ℕ, F (n, k) = t ^ (n + 1) / ((n : ℝ) + 1) * ((-1 : ℝ) ^ n * s ^ (n + 1)) ^ k := by
    intro k
    unfold F
    dsimp only
    rw [mul_pow ((-1 : ℝ) ^ k), mul_pow t, mul_pow ((-1 : ℝ) ^ n), ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have hs : (-1 : ℝ) ^ k * (-1) ^ (k * (n + 1)) = (-1) ^ (n * k) := by
      rw [← pow_add, show k + k * (n + 1) = n * k + 2 * k by ring, pow_add, pow_mul]
      norm_num
    rw [show k * (n + 1) = (n + 1) * k by ring]
    linear_combination (t ^ (n + 1) * s ^ ((n + 1) * k) / ((n : ℝ) + 1)) * hs
  have hv : 1 / (((n : ℝ) + 1) * (A080040 (n + 1) : ℝ)) =
      t ^ (n + 1) / ((n : ℝ) + 1) * (1 - (-1 : ℝ) ^ n * s ^ (n + 1))⁻¹ := by
    rw [A_formula]
    have ht1 : 0 < t ^ (n + 1) := tpow_pos _
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hs2 : s ^ (n + 1) = (2 : ℝ) ^ (n + 1) * (t ^ (n + 1)) ^ 2 := by
      rw [s_eq, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (n + 1)]
    have hneg : (-2 * t) ^ (n + 1) = -((-1 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) * t ^ (n + 1)) := by
      rw [show (-2 : ℝ) * t = (-1) * (2 * t) by ring, mul_pow, mul_pow, pow_succ]; ring
    have hd : 1 - (-1 : ℝ) ^ n * s ^ (n + 1) ≠ 0 := by
      intro h0
      have := hr1
      have h1 : (-1 : ℝ) ^ n * s ^ (n + 1) = 1 := by linarith
      rw [h1, abs_one] at this; linarith
    rw [hneg, eq_mul_inv_iff_mul_eq₀ hd, hs2]
    have hsum : -((-1 : ℝ) ^ n * (2 : ℝ) ^ (n + 1) * t ^ (n + 1)) + (t ^ (n + 1))⁻¹ =
        (1 - (-1 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) * (t ^ (n + 1)) ^ 2)) / t ^ (n + 1) := by
      field_simp; ring
    have hd2 : 1 - (-1 : ℝ) ^ n * ((2 : ℝ) ^ (n + 1) * (t ^ (n + 1)) ^ 2) ≠ 0 := by
      rwa [← hs2]
    rw [hsum]
    field_simp
    exact div_self (by rw [mul_assoc]; exact hd2)
  rw [show (fun k => F (n, k)) = fun k => t ^ (n + 1) / ((n : ℝ) + 1) * ((-1 : ℝ) ^ n * s ^ (n + 1)) ^ k
    from funext e, hv]
  exact h

/-- `g k = (-1)^k * (-log (1 - (-1)^k * t * s^k))`. -/
noncomputable def g (k : ℕ) : ℝ := (-1) ^ k * (-Real.log (1 - (-1) ^ k * (t * s ^ k)))

lemma fiber_k (k : ℕ) : HasSum (fun n => F (n, k)) (g k) := by
  have h1 : |(-1 : ℝ) ^ k * (t * s ^ k)| < 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (mul_nonneg t_pos.le (spow_nonneg _))]
    have hs1 : s ^ k ≤ 1 := pow_le_one₀ s_pos.le (by linarith [s_lt])
    nlinarith [t_pos, t_lt]
  exact (Real.hasSum_pow_div_log_of_abs_lt_one h1).mul_left _

/-- The exponent `L` of the OEIS constant. -/
noncomputable def L : ℝ := ∑' n : ℕ, 1 / (((n : ℝ) + 1) * (A080040 (n + 1) : ℝ))

lemma hasSum_g : HasSum g L := by
  have hF := summable_F.hasSum
  have hn := hF.prod_fiberwise fiber_n
  have hk := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF).prod_fiberwise (fun k => fiber_k k)
  unfold L
  rw [hn.tsum_eq]
  exact hk

lemma exp_partial (N : ℕ) :
    Real.exp (∑ k ∈ range (2 * N), g k) =
      (∏ m ∈ range N, (1 + t * s ^ (2 * m + 1))) / (∏ m ∈ range N, (1 - t * s ^ (2 * m))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      Real.exp_add, Real.exp_add, ih, prod_range_succ, prod_range_succ]
    have h1 : 0 < 1 - t * s ^ (2 * N) := by
      have : s ^ (2 * N) ≤ 1 := pow_le_one₀ s_pos.le (by linarith [s_lt])
      nlinarith [t_pos, t_lt]
    have h3 : 0 < 1 + t * s ^ (2 * N + 1) := by linarith [mul_pos t_pos (spow_pos (2 * N + 1))]
    have e1 : g (2 * N) = -Real.log (1 - t * s ^ (2 * N)) := by
      simp only [g]; rw [pow_mul]; norm_num
    have e2 : g (2 * N + 1) = Real.log (1 + t * s ^ (2 * N + 1)) := by
      simp only [g]; rw [pow_succ, pow_mul]; norm_num
    rw [e1, e2, Real.exp_neg, Real.exp_log h1, Real.exp_log h3]
    have hp : (∏ m ∈ range N, (1 - t * s ^ (2 * m))) ≠ 0 := by
      rw [prod_ne_zero_iff]; intro m _
      have : s ^ (2 * m) ≤ 1 := pow_le_one₀ s_pos.le (by linarith [s_lt])
      nlinarith [t_pos, t_lt]
    field_simp

lemma x_eq : x = H t R / M t := by
  have h1 : Tendsto (fun N : ℕ => ∑ k ∈ range (2 * N), g k) atTop (𝓝 L) :=
    hasSum_g.tendsto_sum_nat.comp (tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id)
  have h2 := (Real.continuous_exp.tendsto L).comp h1
  have h3 : Tendsto (fun N : ℕ => (∏ m ∈ range N, (1 + t * s ^ (2 * m + 1))) /
      (∏ m ∈ range N, (1 - t * s ^ (2 * m)))) atTop (𝓝 (Real.exp L)) := by
    refine h2.congr (fun N => ?_)
    simp only [Function.comp, exp_partial]
  exact tendsto_nhds_unique h3 partial_prod_tendsto

lemma cf_step {v w : ℝ} {b : ℤ} (hw : 1 < w) (hv : v = b + 1 / w) :
    (GenContFract.of v).h = b ∧
    (GenContFract.of v).partDens.get? 0 = some (GenContFract.of w).h ∧
    ∀ n, (GenContFract.of v).partDens.get? (n + 1) = (GenContFract.of w).partDens.get? n := by
  have hw0 : 0 < w := by linarith
  have h1 : 0 < 1 / w := by positivity
  have h2 : 1 / w < 1 := by rw [div_lt_one hw0]; exact hw
  have hfl : ⌊v⌋ = b := by
    rw [Int.floor_eq_iff, hv]; constructor <;> linarith
  have hfr : Int.fract v = 1 / w := by
    rw [Int.fract, hfl, hv]; ring
  refine ⟨by rw [GenContFract.of_h_eq_floor, hfl], ?_, ?_⟩
  · have hs := GenContFract.of_s_head (v := v) (by rw [hfr]; exact h1.ne')
    unfold GenContFract.partDens
    rw [Stream'.Seq.map_get?]
    change (GenContFract.of v).s.get? 0 = _ at hs
    rw [hs, hfr, one_div, inv_inv, GenContFract.of_h_eq_floor]
    rfl
  · intro n
    unfold GenContFract.partDens
    rw [Stream'.Seq.map_get?, Stream'.Seq.map_get?, GenContFract.of_s_succ, hfr, one_div, inv_inv]

/-- Scaling factors `sc n = 2^((n+1)/2) * t^(n+1)` satisfying `sc n * sc (n+1) = t * s^(n+1)`. -/
noncomputable def sc (n : ℕ) : ℝ := (2 : ℝ) ^ ((n + 1) / 2) * t ^ (n + 1)

lemma sc_pos (n : ℕ) : 0 < sc n := by unfold sc; exact mul_pos (by positivity) (tpow_pos _)

lemma sc_mul_succ (n : ℕ) : sc n * sc (n + 1) = t * s ^ (n + 1) := by
  unfold sc
  have hdiv : (n + 1) / 2 + (n + 1 + 1) / 2 = n + 1 := by omega
  rw [s_eq, mul_pow, ← pow_mul]
  calc (2 : ℝ) ^ ((n + 1) / 2) * t ^ (n + 1) * ((2 : ℝ) ^ ((n + 1 + 1) / 2) * t ^ (n + 1 + 1))
      = (2 : ℝ) ^ ((n + 1) / 2 + (n + 1 + 1) / 2) * t ^ (1 + 2 * (n + 1)) := by
          rw [pow_add, pow_add]; ring
    _ = (2 : ℝ) ^ (n + 1) * (t * t ^ (2 * (n + 1))) := by rw [hdiv, pow_add t 1, pow_one]
    _ = t * ((2 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1))) := by ring

lemma sc_succ_le (n : ℕ) : sc (n + 1) ≤ 3 / 10 := by
  unfold sc
  have h1 : sc (n + 1) ≤ s := by
    unfold sc
    rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk1 : 1 ≤ k := by omega
      rw [show n + 1 + 1 = 2 * k + 1 by omega, show (2 * k + 1) / 2 = k by omega]
      rw [show (2 : ℝ) ^ k * t ^ (2 * k + 1) = s ^ k * t by
        rw [s_eq, mul_pow, ← pow_mul]; ring]
      have hs1 : s ^ k ≤ s := by
        calc s ^ k ≤ s ^ 1 := pow_le_pow_of_le_one s_pos.le (by linarith [s_lt]) hk1
          _ = s := pow_one s
      calc s ^ k * t ≤ s * 1 := mul_le_mul hs1 (by linarith [t_lt]) t_pos.le s_pos.le
        _ = s := mul_one s
    · rw [show n + 1 + 1 = 2 * (k + 1) by omega, show 2 * (k + 1) / 2 = k + 1 by omega]
      rw [show (2 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) = s ^ (k + 1) by
        rw [s_eq, mul_pow, ← pow_mul]]
      calc s ^ (k + 1) ≤ s ^ 1 := pow_le_pow_of_le_one s_pos.le (by linarith [s_lt]) (by omega)
        _ = s := pow_one s
  unfold sc at h1
  linarith [s_lt]

/-- Tails of the alternating continued fraction. -/
noncomputable def u (n : ℕ) : ℝ := H t (R ^ (n + 1)) / (sc n * H t (R ^ (n + 2)))

lemma abs_R_pow_le (k : ℕ) (hk : 1 ≤ k) : |R ^ k| ≤ 3 / 10 := by
  rw [abs_pow]
  calc |R| ^ k ≤ |R| ^ 1 := pow_le_pow_of_le_one (abs_nonneg R) abs_R_lt_one.le hk
    _ = |R| := pow_one _
    _ ≤ 3 / 10 := abs_R_le

lemma abs_R_pow_le2 (k : ℕ) (hk : 2 ≤ k) : |R ^ k| ≤ 9 / 100 := by
  rw [abs_pow]
  calc |R| ^ k ≤ |R| ^ 2 := pow_le_pow_of_le_one (abs_nonneg R) abs_R_lt_one.le hk
    _ ≤ (3 / 10) ^ 2 := pow_le_pow_left₀ (abs_nonneg R) abs_R_le 2
    _ = 9 / 100 := by norm_num

lemma u_gt_succ (n : ℕ) : 2 < u (n + 1) := by
  have h1 := H_bounds_small abs_t_le (abs_R_pow_le2 (n + 2) (by omega))
  have h2 := H_bounds_small abs_t_le (abs_R_pow_le2 (n + 3) (by omega))
  have hsc := sc_succ_le n
  have hsp := sc_pos (n + 1)
  unfold u
  rw [lt_div_iff₀ (mul_pos hsp (by linarith [h2.1]))]
  nlinarith

lemma u_rec (n : ℕ) :
    u n = (A080040 (n + 1) : ℝ) / (2 : ℝ) ^ ((n + 1) / 2) + (-1 : ℝ) ^ n / u (n + 1) := by
  have h := HR3 (le_trans (abs_R_pow_le (n + 1) (by omega)) (by norm_num))
  have e1 : R ^ (n + 1) * R = R ^ (n + 2) := by ring
  have e2 : R ^ (n + 2) * R = R ^ (n + 3) := by ring
  rw [e1, e2] at h
  have hH2 := (H_pos abs_t_le (abs_R_pow_le (n + 2) (by omega))).ne'
  have hH3 := (H_pos abs_t_le (abs_R_pow_le (n + 3) (by omega))).ne'
  have hsc1 := (sc_pos n).ne'
  have hsc2 := (sc_pos (n + 1)).ne'
  have ht := (tpow_pos (n + 1)).ne'
  have h2 := (show (0 : ℝ) < (2 : ℝ) ^ ((n + 1) / 2) by positivity).ne'
  have hprod := sc_mul_succ n
  have hterm1 : (1 + R ^ (n + 1)) / sc n = (A080040 (n + 1) : ℝ) / (2 : ℝ) ^ ((n + 1) / 2) := by
    rw [A_formula]
    unfold sc R
    rw [s_eq, show -(2 * t ^ 2) = (-2 * t) * t by ring, mul_pow]
    field_simp
    ring
  have hterm2 : -(t * R ^ (n + 1)) / (sc n * sc (n + 1)) = (-1 : ℝ) ^ n := by
    rw [hprod]
    unfold R
    rw [neg_eq_neg_one_mul s, mul_pow]
    have hs : -((-1 : ℝ) ^ (n + 1)) = (-1 : ℝ) ^ n := by rw [pow_succ]; ring
    have hts : t * s ^ (n + 1) ≠ 0 := (mul_pos t_pos (spow_pos _)).ne'
    rw [div_eq_iff hts]
    linear_combination (t * s ^ (n + 1)) * hs
  unfold u
  rw [h]
  have hsplit : ((1 + R ^ (n + 1)) * H t (R ^ (n + 2)) - t * R ^ (n + 1) * H t (R ^ (n + 3))) /
      (sc n * H t (R ^ (n + 2))) =
      (1 + R ^ (n + 1)) / sc n +
      (-(t * R ^ (n + 1)) / (sc n * sc (n + 1))) *
        (sc (n + 1) * H t (R ^ (n + 3)) / H t (R ^ (n + 2))) := by
    field_simp; ring
  rw [hsplit, hterm1, hterm2]
  field_simp

lemma u_gt (n : ℕ) : 2 < u n := by
  cases n with
  | zero =>
    rw [u_rec 0]
    have h1 := u_gt_succ 0
    norm_num [A080040]
    have : 0 < (u 1)⁻¹ := by positivity
    linarith
  | succ n => exact u_gt_succ n

lemma tail_dec1 (k : ℕ) :
    u (2 * k) - 1 =
      (((A080040 (2 * k + 1) / (2 : ℤ) ^ k - 1 : ℤ)) : ℝ) + 1 / u (2 * k + 1) := by
  have h := u_rec (2 * k)
  rw [show (2 * k + 1) / 2 = k by omega, pow_mul] at h
  norm_num at h
  rw [h]; push_cast; rw [A_odd_int]; ring

lemma tail_dec2 (k : ℕ) :
    u (2 * k + 1) =
      (((A080040 (2 * k + 2) / (2 : ℤ) ^ (k + 1) - 1 : ℤ)) : ℝ) +
        1 / (u (2 * k + 2) / (u (2 * k + 2) - 1)) := by
  have := u_gt (2 * k + 2)
  have hne : u (2 * k + 2) ≠ 0 := by linarith
  have h := u_rec (2 * k + 1)
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by ring,
    pow_succ (-1 : ℝ), pow_mul] at h
  norm_num at h
  rw [h]; push_cast
  have hA : ((A080040 (2 * k + 2) / (2 : ℤ) ^ (k + 1) : ℤ) : ℝ) =
      (A080040 (2 * k + 2) : ℝ) / (2 : ℝ) ^ (k + 1) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact A_even_int (k + 1)
  rw [hA]
  field_simp; ring

lemma tail_dec3 (k : ℕ) :
    u (2 * k + 2) / (u (2 * k + 2) - 1) = ((1 : ℤ) : ℝ) + 1 / (u (2 * (k + 1)) - 1) := by
  have := u_gt (2 * k + 2)
  have hne : u (2 * k + 2) - 1 ≠ 0 := by linarith
  rw [show 2 * (k + 1) = 2 * k + 2 by ring]
  push_cast
  field_simp; ring

lemma z_gt (k : ℕ) : 1 < u (2 * k + 2) / (u (2 * k + 2) - 1) := by
  have := u_gt (2 * k + 2)
  rw [one_lt_div (by linarith)]; linarith

lemma tail_h (k : ℕ) :
    (GenContFract.of (u (2 * k) - 1)).h =
      ((A080040 (2 * k + 1) / (2 : ℤ) ^ k - 1 : ℤ) : ℝ) :=
  (cf_step (by linarith [u_gt (2 * k + 1)]) (tail_dec1 k)).1

lemma tail_cf (k : ℕ) : ∀ n : ℕ,
    (GenContFract.of (u (2 * n) - 1)).partDens.get? (3 * k) =
      some ((A080040 (2 * (n + k + 1)) : ℝ) / (2 : ℝ) ^ (n + k + 1) - 1) ∧
    (GenContFract.of (u (2 * n) - 1)).partDens.get? (3 * k + 1) = some 1 ∧
    (GenContFract.of (u (2 * n) - 1)).partDens.get? (3 * k + 2) =
      some ((A080040 (2 * (n + k + 1) + 1) : ℝ) / (2 : ℝ) ^ (n + k + 1) - 1) := by
  have key : ∀ n m, (GenContFract.of (u (2 * n) - 1)).partDens.get? (m + 3) =
      (GenContFract.of (u (2 * (n + 1)) - 1)).partDens.get? m := by
    intro n m
    have s1 := cf_step (by linarith [u_gt (2 * n + 1)]) (tail_dec1 n)
    have s2 := cf_step (z_gt n) (tail_dec2 n)
    have s3 := cf_step (show 1 < u (2 * (n + 1)) - 1 by linarith [u_gt (2 * (n + 1))]) (tail_dec3 n)
    rw [s1.2.2 (m + 2), s2.2.2 (m + 1), s3.2.2 m]
  induction k with
  | zero =>
    intro n
    have s1 := cf_step (by linarith [u_gt (2 * n + 1)]) (tail_dec1 n)
    have s2 := cf_step (z_gt n) (tail_dec2 n)
    have s3 := cf_step (show 1 < u (2 * (n + 1)) - 1 by linarith [u_gt (2 * (n + 1))]) (tail_dec3 n)
    refine ⟨?_, ?_, ?_⟩
    · rw [show 3 * 0 = 0 by omega, s1.2.1, s2.1]
      push_cast
      rw [show 2 * n + 2 = 2 * (n + 1) by ring, A_even_int]
    · rw [show 3 * 0 + 1 = 1 by omega, s1.2.2 0, s2.2.1, s3.1]; simp
    · rw [show 3 * 0 + 2 = 2 by omega, s1.2.2 1, s2.2.2 0, s3.2.1, tail_h (n + 1)]
      push_cast; rw [A_odd_int]
  | succ k ih =>
    intro n
    obtain ⟨i1, i2, i3⟩ := ih (n + 1)
    refine ⟨?_, ?_, ?_⟩
    · rw [show 3 * (k + 1) = 3 * k + 3 by ring, key, i1]
      rw [show n + 1 + k + 1 = n + (k + 1) + 1 by ring]
    · rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by ring, key, i2]
    · rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring, key, i3]
      rw [show n + 1 + k + 1 = n + (k + 1) + 1 by ring]

lemma x_dec : x = ((1 : ℤ) : ℝ) + 1 / (u 0 - 1) := by
  have hu := u_gt 0
  have hM := M_pos abs_t_le (by linarith [t_lt])
  have hH2 := H_pos abs_t_le (abs_R_pow_le 2 (by omega))
  have ht := t_pos
  rw [x_eq]
  unfold u sc M at *
  norm_num at *
  have hne : H t R / (t * H t (R ^ 2)) - 1 ≠ 0 := by linarith
  have hM' : H t R - t * H t (R ^ 2) ≠ 0 := by linarith
  field_simp
  ring

lemma main_proved : ∀ n : ℕ, 1 ≤ n →
    oeisTerm x (3 * n - 3) = some 1 ∧
    oeisTerm x (3 * n - 2) = some ((A080040 (2 * n - 1) : ℝ) / (2 : ℝ) ^ (n - 1) - 1) ∧
    oeisTerm x (3 * n - 1) = some ((A080040 (2 * n) : ℝ) / (2 : ℝ) ^ n - 1) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have s0 := cf_step (show 1 < u 0 - 1 by linarith [u_gt 0]) x_dec
  refine ⟨?_, ?_, ?_⟩
  · rcases m with _ | m
    · simp only [show 3 * (0 + 1) - 3 = 0 by omega, oeisTerm, s0.1]; norm_num
    · rw [show 3 * (m + 1 + 1) - 3 = (3 * m + 1 + 1) + 1 by omega]
      simp only [oeisTerm]
      rw [s0.2.2 (3 * m + 1)]
      exact (tail_cf m 0).2.1
  · rcases m with _ | m
    · rw [show 3 * (0 + 1) - 2 = 0 + 1 by omega]
      simp only [oeisTerm, s0.2.1, tail_h 0]
      push_cast; norm_num
    · rw [show 3 * (m + 1 + 1) - 2 = (3 * m + 2 + 1) + 1 by omega]
      simp only [oeisTerm]
      rw [s0.2.2 (3 * m + 2), (tail_cf m 0).2.2]
      rw [show 2 * (0 + m + 1) + 1 = 2 * (m + 1 + 1) - 1 by omega,
        show 0 + m + 1 = m + 1 + 1 - 1 by omega]
  · rcases m with _ | m
    · rw [show 3 * (0 + 1) - 1 = (0 + 1) + 1 by omega]
      simp only [oeisTerm]
      rw [s0.2.2 0]
      simpa using (tail_cf 0 0).1
    · rw [show 3 * (m + 1 + 1) - 1 = (3 * (m + 1) + 1) + 1 by omega]
      simp only [oeisTerm]
      rw [s0.2.2 (3 * (m + 1)), (tail_cf (m + 1) 0).1]
      rw [show 2 * (0 + (m + 1) + 1) = 2 * (m + 1 + 1) by omega,
        show 0 + (m + 1) + 1 = m + 1 + 1 by omega]

-- Control checks against listed OEIS A174510 terms: 1, 1, 3, 1, 9, 13, 1, 37, 51
lemma control_terms :
    oeisTerm x 0 = some 1 ∧
    oeisTerm x 1 = some 1 ∧
    oeisTerm x 2 = some 3 ∧
    oeisTerm x 3 = some 1 ∧
    oeisTerm x 4 = some 9 ∧
    oeisTerm x 5 = some 13 ∧
    oeisTerm x 6 = some 1 ∧
    oeisTerm x 7 = some 37 ∧
    oeisTerm x 8 = some 51 := by
  have h1 := main_proved 1 (by omega)
  have h2 := main_proved 2 (by omega)
  have h3 := main_proved 3 (by omega)
  norm_num [A080040] at h1 h2 h3
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2⟩

end OMA.S_oeis_a174510

open OMA.S_oeis_a174510

theorem OMA.solution : type_of% @OMA.S_oeis_a174510.main := main_proved
