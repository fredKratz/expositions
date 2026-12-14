import OMAStatements.S_mo_417600
import Mathlib
-- Credit: @pankajarm

namespace OMA.P417600
open OMA.S_mo_417600

lemma kc_id (a b : Pose) :
    (a.u * b.v - a.v * b.u) ^ 2 + (a.u * b.u + a.v * b.v) ^ 2 = 1 := by
  linear_combination (b.u ^ 2 + b.v ^ 2) * a.unit + b.unit

lemma bb (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a b : Pose) (X Y : ℝ)
    (ha : a.ax X Y + t / 4 = 0) (hb : b.ax X Y + t / 4 = 0)
    (hta : |a.tr X Y| < 8) (htb : |b.tr X Y| < 8)
    (hc : -1 < a.u * b.u + a.v * b.v) :
    ∃ X' Y', covers (pent t) a X' Y' ∧ covers (pent t) b X' Y' := by
  set m := max |a.tr X Y| |b.tr X Y| with hm_def
  have hm : m < 8 := max_lt hta htb
  have hma : |a.tr X Y| ≤ m := le_max_left _ _
  have hmb : |b.tr X Y| ≤ m := le_max_right _ _
  set δ := t * (8 - m) / 16 with hδ_def
  have hδ : 0 < δ := by
    have : 0 < 8 - m := by linarith
    positivity
  have hid := kc_id a b
  set c := a.u * b.u + a.v * b.v with hc_def
  set k := a.u * b.v - a.v * b.u with hk_def
  have hk1 : |k| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hc1 : c ≤ 1 := by nlinarith
  refine ⟨X + δ * (a.u + b.u), Y + δ * (a.v + b.v), ?_, ?_⟩
  · have e1 : a.ax (X + δ * (a.u + b.u)) (Y + δ * (a.v + b.v)) = a.ax X Y + δ * (1 + c) := by
      simp only [Pose.ax, hc_def]; linear_combination δ * a.unit
    have e2 : a.tr (X + δ * (a.u + b.u)) (Y + δ * (a.v + b.v)) = a.tr X Y + δ * k := by
      simp only [Pose.tr, hk_def]; ring
    have e3 : |a.tr X Y + δ * k| ≤ m + δ := by
      calc |a.tr X Y + δ * k| ≤ |a.tr X Y| + |δ * k| := abs_add_le _ _
        _ ≤ m + δ := by
          rw [abs_mul, abs_of_pos hδ]; nlinarith
    show pent t _ _
    rw [e1, e2]
    refine ⟨by nlinarith, Or.inl ?_⟩
    have h1 : t * |a.tr X Y + δ * k| ≤ t * (m + δ) := by nlinarith
    have h2 : (8 - t) * (δ * (1 + c)) ≤ (8 - t) * (2 * δ) := by
      have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 8 - t) hδ.le) (by linarith : (0:ℝ) ≤ 1 - c)
      nlinarith
    have h3 : 0 < t * δ := by positivity
    have h4 : a.ax X Y + δ * (1 + c) + t / 4 = δ * (1 + c) := by linarith
    rw [h4]
    have h5 : 16 * δ = 8 * t - t * m := by rw [hδ_def]; ring
    linarith
  · have e1 : b.ax (X + δ * (a.u + b.u)) (Y + δ * (a.v + b.v)) = b.ax X Y + δ * (1 + c) := by
      simp only [Pose.ax, hc_def]; linear_combination δ * b.unit
    have e2 : b.tr (X + δ * (a.u + b.u)) (Y + δ * (a.v + b.v)) = b.tr X Y - δ * k := by
      simp only [Pose.tr, hk_def]; ring
    have e3 : |b.tr X Y - δ * k| ≤ m + δ := by
      calc |b.tr X Y - δ * k| ≤ |b.tr X Y| + |δ * k| := abs_sub _ _
        _ ≤ m + δ := by
          rw [abs_mul, abs_of_pos hδ]; nlinarith
    show pent t _ _
    rw [e1, e2]
    refine ⟨by nlinarith, Or.inl ?_⟩
    have h1 : t * |b.tr X Y - δ * k| ≤ t * (m + δ) := by nlinarith
    have h2 : (8 - t) * (δ * (1 + c)) ≤ (8 - t) * (2 * δ) := by
      have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 8 - t) hδ.le) (by linarith : (0:ℝ) ≤ 1 - c)
      nlinarith
    have h3 : 0 < t * δ := by positivity
    have h4 : b.ax X Y + δ * (1 + c) + t / 4 = δ * (1 + c) := by linarith
    rw [h4]
    have h5 : 16 * δ = 8 * t - t * m := by rw [hδ_def]; ring
    linarith

lemma sb (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a b : Pose) (X Y : ℝ)
    (ha : a.ax X Y + t / 4 = 0) (hta : |a.tr X Y| < 8)
    (hb0 : b.tr X Y = 0) (hb1 : 0 < b.ax X Y + t / 4) (hb2 : b.ax X Y + t / 4 < 8)
    (hc : 0 < a.u * b.u + a.v * b.v) :
    ∃ X' Y', covers (pent t) a X' Y' ∧ covers (pent t) b X' Y' := by
  set δ := min (t * (8 - |a.tr X Y|) / 16) ((8 - (b.ax X Y + t / 4)) / 2) with hδ_def
  have hδ : 0 < δ := by
    have : 0 < 8 - |a.tr X Y| := by linarith
    apply lt_min
    · positivity
    · linarith
  have hδ1 : δ ≤ t * (8 - |a.tr X Y|) / 16 := min_le_left _ _
  have hδ2 : δ ≤ (8 - (b.ax X Y + t / 4)) / 2 := min_le_right _ _
  have hid := kc_id a b
  set c := a.u * b.u + a.v * b.v with hc_def
  set k := a.u * b.v - a.v * b.u with hk_def
  have hk1 : |k| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hc1 : c ≤ 1 := by nlinarith
  refine ⟨X + δ * b.u, Y + δ * b.v, ?_, ?_⟩
  · have e1 : a.ax (X + δ * b.u) (Y + δ * b.v) = a.ax X Y + δ * c := by
      simp only [Pose.ax, hc_def]; ring
    have e2 : a.tr (X + δ * b.u) (Y + δ * b.v) = a.tr X Y + δ * k := by
      simp only [Pose.tr, hk_def]; ring
    have e3 : |a.tr X Y + δ * k| ≤ |a.tr X Y| + δ := by
      calc |a.tr X Y + δ * k| ≤ |a.tr X Y| + |δ * k| := abs_add_le _ _
        _ ≤ |a.tr X Y| + δ := by
          rw [abs_mul, abs_of_pos hδ]; nlinarith
    show pent t _ _
    rw [e1, e2]
    refine ⟨by nlinarith, Or.inl ?_⟩
    have h1 : t * |a.tr X Y + δ * k| ≤ t * (|a.tr X Y| + δ) := by nlinarith
    have h2 : (8 - t) * (δ * c) ≤ (8 - t) * δ := by
      have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 8 - t) hδ.le) (by linarith : (0:ℝ) ≤ 1 - c)
      nlinarith
    nlinarith
  · have e1 : b.ax (X + δ * b.u) (Y + δ * b.v) = b.ax X Y + δ := by
      simp only [Pose.ax]; linear_combination δ * b.unit
    have e2 : b.tr (X + δ * b.u) (Y + δ * b.v) = 0 := by
      rw [← hb0]; simp only [Pose.tr]; ring
    show pent t _ _
    rw [e1, e2]
    refine ⟨by linarith, Or.inr ?_⟩
    simp only [abs_zero, mul_zero, zero_add]
    nlinarith

lemma bb_at (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a b : Pose) (Dx Dy l : ℝ)
    (hDx : Dx = (b.x - t / 4 * b.u) - (a.x - t / 4 * a.u))
    (hDy : Dy = (b.y - t / 4 * b.v) - (a.y - t / 4 * a.v))
    (hl : l * (a.u * b.v - a.v * b.u) = b.u * Dx + b.v * Dy)
    (hl2 : l ^ 2 < 64)
    (hw : (-(-b.v * Dx + b.u * Dy) + l * (a.u * b.u + a.v * b.v)) ^ 2 < 64)
    (hc : -1 < a.u * b.u + a.v * b.v) :
    ∃ X' Y', covers (pent t) a X' Y' ∧ covers (pent t) b X' Y' := by
  apply bb t ht0 ht1 a b (a.x - t / 4 * a.u - l * a.v) (a.y - t / 4 * a.v + l * a.u) _ _ _ _ hc
  · simp only [Pose.ax]; linear_combination (-t / 4) * a.unit
  · simp only [Pose.ax]; subst hDx hDy; linear_combination hl - (t / 4) * b.unit
  · have : a.tr (a.x - t / 4 * a.u - l * a.v) (a.y - t / 4 * a.v + l * a.u) = l := by
      simp only [Pose.tr]; linear_combination l * a.unit
    rw [this]; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  · have : b.tr (a.x - t / 4 * a.u - l * a.v) (a.y - t / 4 * a.v + l * a.u) =
        -(-b.v * Dx + b.u * Dy) + l * (a.u * b.u + a.v * b.v) := by
      simp only [Pose.tr]; subst hDx hDy; ring
    rw [this]; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

lemma sb_at (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a b : Pose) (Dx Dy nu : ℝ)
    (hDx : Dx = (b.x - t / 4 * b.u) - (a.x - t / 4 * a.u))
    (hDy : Dy = (b.y - t / 4 * b.v) - (a.y - t / 4 * a.v))
    (hn : nu * (a.u * b.u + a.v * b.v) = -(a.u * Dx + a.v * Dy))
    (hn0 : 0 < nu) (hn2 : nu ^ 2 < 64)
    (hw : (-a.v * Dx + a.u * Dy + nu * (a.u * b.v - a.v * b.u)) ^ 2 < 64)
    (hc : 0 < a.u * b.u + a.v * b.v) :
    ∃ X' Y', covers (pent t) a X' Y' ∧ covers (pent t) b X' Y' := by
  apply sb t ht0 ht1 a b (b.x - t / 4 * b.u + nu * b.u) (b.y - t / 4 * b.v + nu * b.v) _ _ _ _ _ hc
  · simp only [Pose.ax]; subst hDx hDy; linear_combination hn - (t / 4) * a.unit
  · have : a.tr (b.x - t / 4 * b.u + nu * b.u) (b.y - t / 4 * b.v + nu * b.v) =
        -a.v * Dx + a.u * Dy + nu * (a.u * b.v - a.v * b.u) := by
      simp only [Pose.tr]; subst hDx hDy; ring
    rw [this]; exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  · simp only [Pose.tr]; ring
  · have : b.ax (b.x - t / 4 * b.u + nu * b.u) (b.y - t / 4 * b.v + nu * b.v) + t / 4 = nu := by
      simp only [Pose.ax]; linear_combination (nu - t / 4) * b.unit
    rw [this]; exact hn0
  · have : b.ax (b.x - t / 4 * b.u + nu * b.u) (b.y - t / 4 * b.v + nu * b.v) + t / 4 = nu := by
      simp only [Pose.ax]; linear_combination (nu - t / 4) * b.unit
    rw [this]; nlinarith

lemma dbound (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a b : Pose)
    (hx : |a.x - b.x| < 1) (hy : |a.y - b.y| < 1) :
    ((b.x - t / 4 * b.u) - (a.x - t / 4 * a.u)) ^ 2 +
      ((b.y - t / 4 * b.v) - (a.y - t / 4 * a.v)) ^ 2 < 9 / 2 := by
  have ha := a.unit
  have hb := b.unit
  have h1 : a.u ≤ 1 := by nlinarith
  have h2 : -1 ≤ a.u := by nlinarith
  have h3 : b.u ≤ 1 := by nlinarith
  have h4 : -1 ≤ b.u := by nlinarith
  have h5 : a.v ≤ 1 := by nlinarith
  have h6 : -1 ≤ a.v := by nlinarith
  have h7 : b.v ≤ 1 := by nlinarith
  have h8 : -1 ≤ b.v := by nlinarith
  rw [abs_lt] at hx hy
  have p1 := mul_nonneg ht0.le (by linarith : (0:ℝ) ≤ 1 - a.u)
  have p2 := mul_nonneg ht0.le (by linarith : (0:ℝ) ≤ 1 + a.u)
  have p3 := mul_nonneg ht0.le (by linarith : (0:ℝ) ≤ 1 - b.u)
  have p4 := mul_nonneg ht0.le (by linarith : (0:ℝ) ≤ 1 + b.u)
  have p5 := mul_nonneg ht0.le (by linarith : (0:ℝ) ≤ 1 - a.v)
  have p6 := mul_nonneg ht0.le (by linarith : (0:ℝ) ≤ 1 + a.v)
  have p7 := mul_nonneg ht0.le (by linarith : (0:ℝ) ≤ 1 - b.v)
  have p8 := mul_nonneg ht0.le (by linarith : (0:ℝ) ≤ 1 + b.v)
  have q1 : |(b.x - t / 4 * b.u) - (a.x - t / 4 * a.u)| < 3 / 2 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have q2 : |(b.y - t / 4 * b.v) - (a.y - t / 4 * a.v)| < 3 / 2 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have r1 := sq_lt_sq' (abs_lt.mp q1).1 (abs_lt.mp q1).2
  have r2 := sq_lt_sq' (abs_lt.mp q2).1 (abs_lt.mp q2).2
  linarith

lemma sb_case (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a b : Pose)
    (hx : |a.x - b.x| < 1) (hy : |a.y - b.y| < 1)
    (hc : 0 < a.u * b.u + a.v * b.v) (hk : 4 * (a.u * b.v - a.v * b.u) ^ 2 < 1)
    (hal : a.u * ((b.x - t / 4 * b.u) - (a.x - t / 4 * a.u)) +
      a.v * ((b.y - t / 4 * b.v) - (a.y - t / 4 * a.v)) < 0) :
    ∃ X' Y', covers (pent t) a X' Y' ∧ covers (pent t) b X' Y' := by
  have hD := dbound t ht0 ht1 a b hx hy
  obtain ⟨Dx, hDx⟩ : ∃ Dx, Dx = (b.x - t / 4 * b.u) - (a.x - t / 4 * a.u) := ⟨_, rfl⟩
  obtain ⟨Dy, hDy⟩ : ∃ Dy, Dy = (b.y - t / 4 * b.v) - (a.y - t / 4 * a.v) := ⟨_, rfl⟩
  rw [← hDx, ← hDy] at hD hal
  have hid := kc_id a b
  obtain ⟨c, hc_def⟩ : ∃ c, c = a.u * b.u + a.v * b.v := ⟨_, rfl⟩
  obtain ⟨k, hk_def⟩ : ∃ k, k = a.u * b.v - a.v * b.u := ⟨_, rfl⟩
  rw [← hc_def] at hc; rw [← hk_def] at hk; rw [← hc_def, ← hk_def] at hid
  have hab : (a.u * Dx + a.v * Dy) ^ 2 + (-a.v * Dx + a.u * Dy) ^ 2 = Dx ^ 2 + Dy ^ 2 := by
    linear_combination (Dx ^ 2 + Dy ^ 2) * a.unit
  obtain ⟨al, hal_def⟩ : ∃ al, al = a.u * Dx + a.v * Dy := ⟨_, rfl⟩
  obtain ⟨be, hbe_def⟩ : ∃ be, be = -a.v * Dx + a.u * Dy := ⟨_, rfl⟩
  rw [← hal_def, ← hbe_def] at hab
  rw [← hal_def] at hal
  have hc2 : 3 / 4 < c ^ 2 := by nlinarith
  obtain ⟨nu, hnu⟩ : ∃ nu, nu = -al / c := ⟨_, rfl⟩
  have hn : nu * c = -al := by rw [hnu]; field_simp
  have hn0 : 0 < nu := by rw [hnu]; apply div_pos <;> linarith
  have hnc : nu ^ 2 * c ^ 2 = al ^ 2 := by rw [← mul_pow, hn]; ring
  have hn2 : nu ^ 2 < 6 := by
    have := mul_le_mul_of_nonneg_left hc2.le (sq_nonneg nu)
    nlinarith [sq_nonneg be]
  refine sb_at t ht0 ht1 a b Dx Dy nu hDx hDy ?_ hn0 (by linarith) ?_ (by rw [← hc_def]; exact hc)
  · rw [← hc_def, ← hal_def]; exact hn
  · rw [← hk_def, ← hbe_def]
    have h1 : (be + nu * k) ^ 2 ≤ 2 * be ^ 2 + 2 * (nu ^ 2 * k ^ 2) := by
      nlinarith [sq_nonneg (be - nu * k)]
    have h2 : nu ^ 2 * k ^ 2 ≤ nu ^ 2 * (1 / 4) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg nu); linarith
    nlinarith [sq_nonneg al]

set_option maxHeartbeats 1000000 in
lemma pair_overlap (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a b : Pose)
    (hx : |a.x - b.x| < 1) (hy : |a.y - b.y| < 1)
    (h : 0 < a.u * b.u + a.v * b.v ∨ 1 ≤ 4 * (a.u * b.v - a.v * b.u) ^ 2) :
    ∃ X' Y', covers (pent t) a X' Y' ∧ covers (pent t) b X' Y' := by
  have hD := dbound t ht0 ht1 a b hx hy
  obtain ⟨Dx, hDx⟩ : ∃ Dx, Dx = (b.x - t / 4 * b.u) - (a.x - t / 4 * a.u) := ⟨_, rfl⟩
  obtain ⟨Dy, hDy⟩ : ∃ Dy, Dy = (b.y - t / 4 * b.v) - (a.y - t / 4 * a.v) := ⟨_, rfl⟩
  rw [← hDx, ← hDy] at hD
  have hid := kc_id a b
  have hsw : (b.u * Dx + b.v * Dy) ^ 2 + (-b.v * Dx + b.u * Dy) ^ 2 = Dx ^ 2 + Dy ^ 2 := by
    linear_combination (Dx ^ 2 + Dy ^ 2) * b.unit
  have hab : (a.u * Dx + a.v * Dy) ^ 2 + (-a.v * Dx + a.u * Dy) ^ 2 = Dx ^ 2 + Dy ^ 2 := by
    linear_combination (Dx ^ 2 + Dy ^ 2) * a.unit
  obtain ⟨c, hc_def⟩ : ∃ c, c = a.u * b.u + a.v * b.v := ⟨_, rfl⟩
  obtain ⟨k, hk_def⟩ : ∃ k, k = a.u * b.v - a.v * b.u := ⟨_, rfl⟩
  obtain ⟨sg, hsg⟩ : ∃ sg, sg = b.u * Dx + b.v * Dy := ⟨_, rfl⟩
  obtain ⟨om, hom⟩ : ∃ om, om = -b.v * Dx + b.u * Dy := ⟨_, rfl⟩
  rw [← hc_def, ← hk_def] at hid
  rw [← hc_def, ← hk_def] at h
  rw [← hsg, ← hom] at hsw
  have hc1 : c ^ 2 ≤ 1 := by nlinarith
  rcases le_or_gt 1 (4 * k ^ 2) with hk | hk
  · -- bars cross
    have hk0 : k ≠ 0 := by rintro rfl; norm_num at hk
    obtain ⟨l, hl⟩ : ∃ l, l = sg / k := ⟨_, rfl⟩
    have hlk : l * k = sg := by rw [hl]; field_simp
    have hl2 : l ^ 2 * k ^ 2 = sg ^ 2 := by rw [← mul_pow, hlk]
    have hl3 : l ^ 2 ≤ 4 * sg ^ 2 := by
      have := mul_le_mul_of_nonneg_left hk (sq_nonneg l)
      linarith
    have hl4 : l ^ 2 * c ^ 2 ≤ l ^ 2 := by
      have := mul_le_mul_of_nonneg_left hc1 (sq_nonneg l)
      linarith
    have hc5 : c ^ 2 ≤ 3 / 4 := by linarith
    have hsg2 : sg ^ 2 < 9 / 2 := by nlinarith [sq_nonneg om]
    have hom2 : om ^ 2 < 9 / 2 := by nlinarith [sq_nonneg sg]
    refine bb_at t ht0 ht1 a b Dx Dy l hDx hDy ?_ ?_ ?_ ?_
    · rw [← hk_def, ← hsg]; exact hlk
    · linarith
    · rw [← hc_def, ← hom]
      have h1 : (-om + l * c) ^ 2 ≤ 2 * om ^ 2 + 2 * (l ^ 2 * c ^ 2) := by
        nlinarith [sq_nonneg (om + l * c)]
      linarith
    · rw [← hc_def]
      have : c ^ 2 < 1 := by linarith
      nlinarith only [this, sq_nonneg (c + 1)]
  · rcases h with hc | hk'
    swap
    · linarith
    have hc2 : 3 / 4 < c ^ 2 := by nlinarith
    rcases lt_or_ge (a.u * Dx + a.v * Dy) 0 with hal | hal
    · apply sb_case t ht0 ht1 a b hx hy (by rw [← hc_def]; exact hc)
        (by rw [← hk_def]; exact hk)
      rw [← hDx, ← hDy]; exact hal
    rcases lt_or_ge 0 sg with hsg0 | hsg0
    · obtain ⟨X', Y', h1, h2⟩ := sb_case t ht0 ht1 b a
        (by rw [abs_sub_comm]; exact hx) (by rw [abs_sub_comm]; exact hy)
        (by rw [show b.u * a.u + b.v * a.v = c by rw [hc_def]; ring]; exact hc)
        (by rw [show b.u * a.v - b.v * a.u = -k by rw [hk_def]; ring]; nlinarith)
        (by
          have : b.u * ((a.x - t / 4 * a.u) - (b.x - t / 4 * b.u)) +
              b.v * ((a.y - t / 4 * a.v) - (b.y - t / 4 * b.v)) = -sg := by
            rw [hsg, hDx, hDy]; ring
          rw [this]; linarith)
      exact ⟨X', Y', h2, h1⟩
    -- both bases on the far side: the base lines cross near the middle
    have hT : sg ^ 2 ≤ (2 - 2 * c) * (Dx ^ 2 + Dy ^ 2) := by
      have e1 : (a.u - b.u) ^ 2 + (a.v - b.v) ^ 2 = 2 - 2 * c := by
        rw [hc_def]; linear_combination a.unit + b.unit
      have e2 : ((a.u - b.u) * Dx + (a.v - b.v) * Dy) ^ 2 ≤
          ((a.u - b.u) ^ 2 + (a.v - b.v) ^ 2) * (Dx ^ 2 + Dy ^ 2) := by
        nlinarith [sq_nonneg ((a.u - b.u) * Dy - (a.v - b.v) * Dx)]
      have e3 : (a.u - b.u) * Dx + (a.v - b.v) * Dy = (a.u * Dx + a.v * Dy) - sg := by
        rw [hsg]; ring
      rw [e1, e3] at e2
      nlinarith
    by_cases hk0 : k = 0
    · have hc3 : c = 1 := by
        rw [hk0] at hid
        nlinarith
      have hs0 : sg = 0 := by
        rw [hc3] at hT
        nlinarith [sq_nonneg sg]
      refine bb_at t ht0 ht1 a b Dx Dy 0 hDx hDy ?_ (by norm_num) ?_ ?_
      · rw [← hsg, hs0]; ring
      · rw [← hom]; nlinarith
      · rw [← hc_def]; linarith
    · obtain ⟨l, hl⟩ : ∃ l, l = sg / k := ⟨_, rfl⟩
      have hlk : l * k = sg := by rw [hl]; field_simp
      have hl2 : l ^ 2 * k ^ 2 = sg ^ 2 := by rw [← mul_pow, hlk]
      have hkc : k ^ 2 = (1 - c) * (1 + c) := by linear_combination hid
      have hc4 : c < 1 := by
        have : 0 < k ^ 2 := by positivity
        nlinarith
      have hl3 : l ^ 2 * (1 + c) ≤ 2 * (Dx ^ 2 + Dy ^ 2) := by
        have : (1 - c) * (l ^ 2 * (1 + c)) ≤ (1 - c) * (2 * (Dx ^ 2 + Dy ^ 2)) := by
          nlinarith
        exact le_of_mul_le_mul_left this (by linarith)
      have hl4 : l ^ 2 ≤ l ^ 2 * (1 + c) := by nlinarith [sq_nonneg l]
      have hl5 : l ^ 2 * c ^ 2 ≤ l ^ 2 := by nlinarith [sq_nonneg l]
      refine bb_at t ht0 ht1 a b Dx Dy l hDx hDy ?_ ?_ ?_ ?_
      · rw [← hk_def, ← hsg]; exact hlk
      · nlinarith
      · rw [← hc_def, ← hom]
        nlinarith [sq_nonneg (om + l * c)]
      · rw [← hc_def]; linarith

lemma three_reals (C1 C2 K1 K2 : ℝ) (h1 : C1 ≤ 0) (h2 : C2 ≤ 0)
    (k1 : 4 * K1 ^ 2 < 1) (k2 : 4 * K2 ^ 2 < 1)
    (i1 : K1 ^ 2 + C1 ^ 2 = 1) (i2 : K2 ^ 2 + C2 ^ 2 = 1) :
    0 < C1 * C2 + K1 * K2 := by
  have hp : 0 ≤ C1 * C2 := mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hq : 9 / 16 < (C1 * C2) ^ 2 := by
    rw [mul_pow]
    have a1 : 3 / 4 < C1 ^ 2 := by linarith
    have a2 : 3 / 4 < C2 ^ 2 := by linarith
    nlinarith
  have hr : (K1 * K2) ^ 2 < 1 / 16 := by
    rw [mul_pow]
    have a1 : K1 ^ 2 < 1 / 4 := by linarith
    have a2 : K2 ^ 2 < 1 / 4 := by linarith
    nlinarith [sq_nonneg K1, sq_nonneg K2]
  have hs : 3 / 4 < C1 * C2 := by nlinarith
  have hu : -(1 / 4) < K1 * K2 := by nlinarith
  linarith

lemma no_three (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (p q r : Pose)
    (hpq : |p.x - q.x| < 1 ∧ |p.y - q.y| < 1) (hpr : |p.x - r.x| < 1 ∧ |p.y - r.y| < 1)
    (hqr : |q.x - r.x| < 1 ∧ |q.y - r.y| < 1)
    (dpq : ¬ ∃ X Y, covers (pent t) p X Y ∧ covers (pent t) q X Y)
    (dpr : ¬ ∃ X Y, covers (pent t) p X Y ∧ covers (pent t) r X Y)
    (dqr : ¬ ∃ X Y, covers (pent t) q X Y ∧ covers (pent t) r X Y) : False := by
  have g1 : _ ∧ _ := ⟨not_lt.mp (fun h => dpq (pair_overlap t ht0 ht1 p q hpq.1 hpq.2 (Or.inl h))),
    not_le.mp (fun h => dpq (pair_overlap t ht0 ht1 p q hpq.1 hpq.2 (Or.inr h)))⟩
  have g2 : _ ∧ _ := ⟨not_lt.mp (fun h => dpr (pair_overlap t ht0 ht1 p r hpr.1 hpr.2 (Or.inl h))),
    not_le.mp (fun h => dpr (pair_overlap t ht0 ht1 p r hpr.1 hpr.2 (Or.inr h)))⟩
  have g3 : _ ∧ _ := ⟨not_lt.mp (fun h => dqr (pair_overlap t ht0 ht1 q r hqr.1 hqr.2 (Or.inl h))),
    not_le.mp (fun h => dqr (pair_overlap t ht0 ht1 q r hqr.1 hqr.2 (Or.inr h)))⟩
  have e : q.u * r.u + q.v * r.v = (p.u * q.u + p.v * q.v) * (p.u * r.u + p.v * r.v) +
      (p.u * q.v - p.v * q.u) * (p.u * r.v - p.v * r.u) := by
    linear_combination (-(q.u * r.u + q.v * r.v)) * p.unit
  have := three_reals _ _ _ _ g1.1 g2.1 g1.2 g2.2 (kc_id p q) (kc_id p r)
  linarith [g3.1]

lemma marked (t : ℝ) (ht0 : 0 < t) (a : Pose) : covers (pent t) a a.x a.y := by
  show pent t _ _
  have e1 : a.tr a.x a.y = 0 := by simp [Pose.tr]
  have e2 : a.ax a.x a.y = 0 := by simp [Pose.ax]
  rw [e1, e2]
  refine ⟨by linarith, Or.inl ?_⟩
  rw [abs_zero, mul_zero, add_zero, zero_add]
  nlinarith

lemma floor_close (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ⌊x⌋₊ = ⌊y⌋₊) : |x - y| < 1 := by
  have a1 := Nat.floor_le hx
  have a2 := Nat.lt_floor_add_one x
  have b1 := Nat.floor_le hy
  have b2 := Nat.lt_floor_add_one y
  rw [h] at a1 a2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem part_a (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (I : Type) [Fintype I] (f : I → Pose)
    (n : ℕ) (hf : fits (pent t) n f) : Fintype.card I ≤ 2 * n ^ 2 := by
  have hmk : ∀ i, 0 ≤ (f i).x ∧ (f i).x < n ∧ 0 ≤ (f i).y ∧ (f i).y < n :=
    fun i => hf.1 i _ _ (marked t ht0 (f i))
  have hg : ∀ i ∈ (Finset.univ : Finset I),
      (fun i => (⌊(f i).x⌋₊, ⌊(f i).y⌋₊)) i ∈ Finset.range n ×ˢ Finset.range n := by
    intro i _
    obtain ⟨h1, h2, h3, h4⟩ := hmk i
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨(Nat.floor_lt h1).mpr h2, (Nat.floor_lt h3).mpr h4⟩
  have key := Finset.card_le_mul_card_image_of_maps_to hg 2 ?_
  · rw [Finset.card_univ, Finset.card_product, Finset.card_range] at key
    rw [sq]; exact key
  intro b _
  by_contra hlt
  push Not at hlt
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
  have close : ∀ a c : I, (⌊(f a).x⌋₊, ⌊(f a).y⌋₊) = b → (⌊(f c).x⌋₊, ⌊(f c).y⌋₊) = b →
      |(f a).x - (f c).x| < 1 ∧ |(f a).y - (f c).y| < 1 := by
    intro a c ha hc
    rw [← hc] at ha
    simp only [Prod.mk.injEq] at ha
    exact ⟨floor_close _ _ (hmk a).1 (hmk c).1 ha.1,
      floor_close _ _ (hmk a).2.2.1 (hmk c).2.2.1 ha.2⟩
  have disj : ∀ a c : I, a ≠ c → ¬ ∃ X Y, covers (pent t) (f a) X Y ∧ covers (pent t) (f c) X Y := by
    rintro a c hac ⟨X, Y, h1, h2⟩
    exact hf.2 a c hac X Y h1 h2
  exact no_three t ht0 ht1 (f i) (f j) (f k) (close i j hi hj) (close i k hi hk) (close j k hj hk)
    (disj i j hij) (disj i k hik) (disj j k hjk)

def gridPose (B i j : ℕ) : Pose where
  x := (B : ℝ) + (2 * B + 1 : ℝ) * i
  y := (B : ℝ) + (2 * B + 1 : ℝ) * j
  u := 1
  v := 0
  unit := by norm_num

lemma nat_eq_of_close (s B : ℝ) (hs : 0 < s) (hB : 2 * B < s) (i j : ℕ) (X : ℝ)
    (h1 : |X - (B + s * i)| < B) (h2 : |X - (B + s * j)| < B) : i = j := by
  rw [abs_lt] at h1 h2
  rcases lt_trichotomy i j with h | h | h
  · exfalso
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    nlinarith
  · exact h
  · exfalso
    have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    nlinarith

lemma grid_rate (P : ℝ → ℝ → Prop) (area : ℝ) (B : ℕ)
    (hB : ∀ x y, P x y → |x| < B ∧ |y| < B) :
    rate P area (area / (2 * B + 1 : ℝ) ^ 2) := by
  intro M
  have hs : (0 : ℝ) < 2 * B + 1 := by positivity
  have cover : ∀ i j : ℕ, ∀ X Y, covers P (gridPose B i j) X Y →
      |X - (B + (2 * B + 1 : ℝ) * i)| < B ∧ |Y - (B + (2 * B + 1 : ℝ) * j)| < B := by
    intro i j X Y h
    have h' := hB _ _ h
    simp only [gridPose, Pose.tr, Pose.ax, one_mul, zero_mul, sub_zero, add_zero] at h'
    exact ⟨h'.2, h'.1⟩
  refine ⟨(2 * B + 1) * (M + 1), by nlinarith, Fin (M + 1) × Fin (M + 1), inferInstance,
    fun p => gridPose B p.1 p.2, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, j⟩ X Y h
    obtain ⟨h1, h2⟩ := cover i j X Y h
    rw [abs_lt] at h1 h2
    have hi : ((i : ℕ) : ℝ) + 1 ≤ M + 1 := by exact_mod_cast i.isLt
    have hj : ((j : ℕ) : ℝ) + 1 ≤ M + 1 := by exact_mod_cast j.isLt
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    push_cast
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne X Y h h'
    obtain ⟨h1, h2⟩ := cover i j X Y h
    obtain ⟨h3, h4⟩ := cover i' j' X Y h'
    apply hne
    have e1 := nat_eq_of_close _ _ hs (by linarith) _ _ X h1 h3
    have e2 := nat_eq_of_close _ _ hs (by linarith) _ _ Y h2 h4
    rw [Prod.mk.injEq]
    exact ⟨Fin.ext e1, Fin.ext e2⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    ring_nf
    exact le_refl _

lemma rate_mono (P : ℝ → ℝ → Prop) (area d d' : ℝ) (h : rate P area d) (hd : d' ≤ d) :
    rate P area d' := by
  intro M
  obtain ⟨n, hn, I, hI, f, hf, hc⟩ := h M
  exact ⟨n, hn, I, hI, f, hf, le_trans (mul_le_mul_of_nonneg_right hd (by positivity)) hc⟩

lemma pent_bdd (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ x y, pent t x y → |x| < ((8 : ℕ) : ℝ) ∧ |y| < ((8 : ℕ) : ℝ) := by
  rintro x y ⟨h0, h | h⟩
  · have hx := abs_nonneg x
    have p1 : 0 < (8 - t) * (y + t / 4) := mul_pos (by linarith) h0
    have p2 : (8 - t) * (y + t / 4) < (8 - t) * 8 := by nlinarith
    have p3 : y + t / 4 < 8 := lt_of_mul_lt_mul_left p2 (by linarith)
    have p4 : t * |x| < t * 8 := by nlinarith
    have p5 : |x| < 8 := lt_of_mul_lt_mul_left p4 ht0.le
    push_cast
    exact ⟨p5, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · have hx := abs_nonneg x
    have p1 : 0 < t * (y + t / 4) := mul_pos ht0 h0
    have p2 : (8 - t) * |x| < (8 - t) * 8 := by nlinarith
    have p5 : |x| < 8 := lt_of_mul_lt_mul_left p2 (by linarith)
    have p4 : t * (y + t / 4) < t * 8 := by nlinarith
    have p3 : y + t / 4 < 8 := lt_of_mul_lt_mul_left p4 ht0.le
    push_cast
    exact ⟨p5, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

lemma rate_le (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (d : ℝ) (h : rate (pent t) (16 * t) d) :
    d ≤ 32 * t := by
  obtain ⟨n, hn, I, hI, f, hf, hc⟩ := h 0
  have h1 := @part_a t ht0 ht1 I hI f n hf
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : (Fintype.card I : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by exact_mod_cast h1
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ 16 * t)
  have h4 : 0 < (n : ℝ) ^ 2 := by positivity
  nlinarith

end OMA.P417600

open OMA.S_mo_417600 in
theorem OMA.solution : type_of% @OMA.S_mo_417600.main := by
  refine ⟨fun t ht0 ht1 => ⟨fun I _ f n hf => OMA.P417600.part_a t ht0 ht1 I f n hf, ?_,
    fun d hd => OMA.P417600.rate_le t ht0 ht1 d hd⟩, ?_, ?_⟩
  · apply OMA.P417600.rate_mono _ _ _ _
      (OMA.P417600.grid_rate (pent t) (16 * t) 8 (OMA.P417600.pent_bdd t ht0 ht1))
    have : (2 * ((8 : ℕ) : ℝ) + 1) ^ 2 = 289 := by norm_num
    rw [this]
    linarith
  · intro ε hε
    refine ⟨min (1 / 2) (ε / 64), lt_min (by norm_num) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun d hd => ?_⟩
    have hm0 : 0 < min (1 / 2 : ℝ) (ε / 64) := lt_min (by norm_num) (by positivity)
    have h1 := OMA.P417600.rate_le _ hm0 (lt_of_le_of_lt (min_le_left _ _) (by norm_num)) d hd
    have h2 : min (1 / 2 : ℝ) (ε / 64) ≤ ε / 64 := min_le_right _ _
    linarith
  · rintro P area harea ⟨B, hB⟩
    exact ⟨area / (2 * B + 1 : ℝ) ^ 2, by positivity, OMA.P417600.grid_rate P area B hB⟩
