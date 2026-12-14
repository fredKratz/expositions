import OMAStatements.S_arxiv_2207_06246

namespace OMAProof_arxiv_2207_06246

open MeasureTheory Set Filter Topology
open OMA.S_arxiv_2207_06246

/-! ### Section 1: Basic definitions, integrability, continuity, and risk derivative -/

noncomputable def risk (a b : ℝ) (f : ℝ → ℝ) (θ : Fin 4 → ℝ) : ℝ :=
  ∫ s in a..b, (realization θ s - f s) ^ 2

def R2 (θ : Fin 4 → ℝ) : ℝ :=
  (θ 0) ^ 2 + (θ 1) ^ 2

noncomputable def activeLen (a b : ℝ) (θ : Fin 4 → ℝ) : ℝ :=
  if 0 < θ 0 then b - max a (min b (-(θ 1) / θ 0))
  else if θ 0 < 0 then max a (min b (-(θ 1) / θ 0)) - a
  else if 0 < θ 1 then b - a else 0

lemma realization_continuous (θ : Fin 4 → ℝ) : Continuous (realization θ) := by
  unfold realization
  fun_prop

lemma intervalIntegrable_mul_ind {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) (w b_ : ℝ) :
    IntervalIntegrable (fun s => g s * (if 0 < w * s + b_ then (1 : ℝ) else 0)) volume a b := by
  have hmeas : MeasurableSet {s : ℝ | 0 < w * s + b_} :=
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have heq : (fun s => g s * (if 0 < w * s + b_ then (1 : ℝ) else 0)) =
      Set.indicator {s : ℝ | 0 < w * s + b_} g := by
    ext s
    by_cases h : 0 < w * s + b_ <;> simp [Set.indicator, h]
  rw [heq]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
  exact hg.indicator hmeas

lemma integral_mul_ind_pos_w {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) {w b_ : ℝ} (hw : 0 < w) :
    ∫ s in a..b, g s * (if 0 < w * s + b_ then (1 : ℝ) else 0) =
      ∫ s in (max a (min b (-b_ / w)))..b, g s := by
  set q := max a (min b (-b_ / w))
  have haq : a ≤ q := le_max_left _ _
  have hqb : q ≤ b := max_le hab (min_le_left _ _)
  have hqmem : q ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨haq, hqb⟩
  have hint := intervalIntegrable_mul_ind hab hg w b_
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left hqmem))
    (hint.mono_set (uIcc_subset_uIcc_right hqmem))
  rw [← hsplit]
  have h1 : ∫ s in a..q, g s * (if 0 < w * s + b_ then (1 : ℝ) else 0) = ∫ _ in a..q, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ s : ℝ, s ≠ q := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with s hsq hs
    rw [uIoc_of_le haq] at hs
    have hlt : s < q := lt_of_le_of_ne hs.2 hsq
    have hlt' : s < -b_ / w := by
      have hqm : q = min b (-b_ / w) := max_eq_right (by
        by_contra h
        push Not at h
        have : q = a := max_eq_left h.le
        linarith [hs.1, hs.2])
      rw [hqm] at hlt
      exact lt_of_lt_of_le hlt (min_le_right _ _)
    have hneg : ¬ (0 < w * s + b_) := by
      have : w * s < -b_ := (lt_div_iff₀' hw).mp hlt'
      linarith
    simp [hneg]
  have h2 : ∫ s in q..b, g s * (if 0 < w * s + b_ then (1 : ℝ) else 0) = ∫ s in q..b, g s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    rw [uIoc_of_le hqb] at hs
    have hgt : -b_ / w < s := by
      have hqb_lt : q < b := lt_of_lt_of_le hs.1 hs.2
      have hmin : min b (-b_ / w) ≤ q := le_max_right _ _
      have : -b_ / w ≤ q := by
        rcases min_cases b (-b_ / w) with ⟨heq, _⟩ | ⟨heq, _⟩
        · linarith
        · linarith
      linarith [hs.1]
    have hpos : 0 < w * s + b_ := by
      have : -b_ < w * s := (div_lt_iff₀' hw).mp hgt
      linarith
    simp [hpos]
  rw [h1, h2]
  simp

lemma integral_mul_ind_neg_w {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b) {w b_ : ℝ} (hw : w < 0) :
    ∫ s in a..b, g s * (if 0 < w * s + b_ then (1 : ℝ) else 0) =
      ∫ s in a..(max a (min b (-b_ / w))), g s := by
  set q := max a (min b (-b_ / w))
  have haq : a ≤ q := le_max_left _ _
  have hqb : q ≤ b := max_le hab (min_le_left _ _)
  have hqmem : q ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨haq, hqb⟩
  have hint := intervalIntegrable_mul_ind hab hg w b_
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left hqmem))
    (hint.mono_set (uIcc_subset_uIcc_right hqmem))
  rw [← hsplit]
  have h1 : ∫ s in a..q, g s * (if 0 < w * s + b_ then (1 : ℝ) else 0) = ∫ s in a..q, g s := by
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ s : ℝ, s ≠ q := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with s hsq hs
    rw [uIoc_of_le haq] at hs
    have hlt : s < q := lt_of_le_of_ne hs.2 hsq
    have hlt' : s < -b_ / w := by
      have hqm : q = min b (-b_ / w) := max_eq_right (by
        by_contra h
        push Not at h
        have : q = a := max_eq_left h.le
        linarith [hs.1, hs.2])
      rw [hqm] at hlt
      exact lt_of_lt_of_le hlt (min_le_right _ _)
    have hpos : 0 < w * s + b_ := by
      have hnw : 0 < -w := by linarith
      have : s < b_ / (-w) := by convert hlt' using 1; ring
      have : (-w) * s < b_ := (lt_div_iff₀' hnw).mp this
      linarith
    simp [hpos]
  have h2 : ∫ s in q..b, g s * (if 0 < w * s + b_ then (1 : ℝ) else 0) = ∫ _ in q..b, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    rw [uIoc_of_le hqb] at hs
    have hgt : -b_ / w < s := by
      have hqb_lt : q < b := lt_of_lt_of_le hs.1 hs.2
      have hmin : min b (-b_ / w) ≤ q := le_max_right _ _
      have : -b_ / w ≤ q := by
        rcases min_cases b (-b_ / w) with ⟨heq, _⟩ | ⟨heq, _⟩
        · linarith
        · linarith
      linarith [hs.1]
    have hneg : ¬ (0 < w * s + b_) := by
      have hnw : 0 < -w := by linarith
      have : b_ / (-w) < s := by convert hgt using 1; ring
      have : b_ < (-w) * s := (div_lt_iff₀' hnw).mp this
      linarith
    simp [hneg]
  rw [h1, h2]
  simp

lemma grad_balanced (a b : ℝ) (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (θ : Fin 4 → ℝ) :
    θ 0 * grad a b f θ 0 + θ 1 * grad a b f θ 1 - θ 2 * grad a b f θ 2 = 0 := by
  have hint_res : IntervalIntegrable (fun s => realization θ s - f s) volume a b :=
    ((realization_continuous θ).continuousOn.sub hfc).intervalIntegrable_of_Icc hab
  have hint_s : IntervalIntegrable (fun s => (realization θ s - f s) * s) volume a b :=
    (((realization_continuous θ).continuousOn.sub hfc).mul continuousOn_id).intervalIntegrable_of_Icc hab
  have h1 := intervalIntegrable_mul_ind hab hint_s (θ 0) (θ 1)
  have h2 := intervalIntegrable_mul_ind hab hint_res (θ 0) (θ 1)
  simp only [grad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hcomb :
      θ 0 * (2 * θ 2 * ∫ s in a..b, (realization θ s - f s) * s *
        (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0)) +
      θ 1 * (2 * θ 2 * ∫ s in a..b, (realization θ s - f s) *
        (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0)) =
      2 * θ 2 * ∫ s in a..b, (realization θ s - f s) * max (θ 0 * s + θ 1) 0 := by
    have hrw1 : θ 0 * (2 * θ 2 * ∫ s in a..b, (realization θ s - f s) * s *
        (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0)) =
        2 * θ 2 * ∫ s in a..b, θ 0 * ((realization θ s - f s) * s *
          (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0)) := by
      rw [intervalIntegral.integral_const_mul]; ring
    have hrw2 : θ 1 * (2 * θ 2 * ∫ s in a..b, (realization θ s - f s) *
        (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0)) =
        2 * θ 2 * ∫ s in a..b, θ 1 * ((realization θ s - f s) *
          (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0)) := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [hrw1, hrw2, ← mul_add, ← intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _)]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    by_cases hs : 0 < θ 0 * s + θ 1
    · rw [if_pos hs, max_eq_left hs.le]; ring
    · rw [if_neg hs, max_eq_right (not_lt.mp hs)]; ring
  linarith

lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy,
        abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx,
        abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_left hy]

lemma relu_linear_error (x h : ℝ) :
    |max (x + h) 0 - max x 0 - (if 0 < x then h else 0)| ≤
      |h| * (if |x| ≤ |h| then (1 : ℝ) else 0) := by
  by_cases hx : 0 < x
  · by_cases hxh : 0 ≤ x + h
    · rw [if_pos hx, max_eq_left hxh, max_eq_left hx.le]
      have : x + h - x - h = 0 := by ring
      rw [this, abs_zero]
      positivity
    · push Not at hxh
      rw [if_pos hx, max_eq_right hxh.le, max_eq_left hx.le]
      have hle : |x| ≤ |h| := by
        rw [abs_of_pos hx, abs_of_nonpos (by linarith)]
        linarith
      rw [if_pos hle, mul_one]
      have : 0 - x - h = -(x + h) := by ring
      rw [this, abs_neg, abs_of_nonpos hxh.le, abs_of_nonpos (by linarith)]
      linarith
  · push Not at hx
    by_cases hxh : 0 < x + h
    · rw [if_neg (not_lt.mpr hx), max_eq_left hxh.le, max_eq_right hx]
      have hle : |x| ≤ |h| := by
        rw [abs_of_nonpos hx, abs_of_nonneg (by linarith)]
        linarith
      rw [if_pos hle, mul_one]
      have : x + h - 0 - 0 = x + h := by ring
      rw [this, abs_of_pos hxh, abs_of_nonneg (by linarith)]
      linarith
    · push Not at hxh
      rw [if_neg (not_lt.mpr hx), max_eq_right hxh, max_eq_right hx]
      simp only [sub_zero, abs_zero]
      positivity

lemma abs_coord_le_norm (θ : Fin 4 → ℝ) (i : Fin 4) : |θ i| ≤ ‖θ‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm θ i

lemma abs_realization_sub_le {a b M : ℝ} (hM : 0 ≤ M) {θ θ' : Fin 4 → ℝ}
    (hθ : ‖θ‖ ≤ M) (hθ' : ‖θ'‖ ≤ M) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    |realization θ' s - realization θ s| ≤
      (M * (max |a| |b| + 1) + (M * max |a| |b| + M) + 1) * ‖θ' - θ‖ := by
  have hsB : |s| ≤ max |a| |b| := by
    rw [abs_le]
    have ha : -max |a| |b| ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ max |a| |b| := le_trans (le_abs_self b) (le_max_right |a| |b|)
    exact ⟨le_trans ha hs.1, le_trans hs.2 hb⟩
  have h0 : |θ' 0 - θ 0| ≤ ‖θ' - θ‖ := abs_coord_le_norm (θ' - θ) 0
  have h1 : |θ' 1 - θ 1| ≤ ‖θ' - θ‖ := abs_coord_le_norm (θ' - θ) 1
  have h2 : |θ' 2 - θ 2| ≤ ‖θ' - θ‖ := abs_coord_le_norm (θ' - θ) 2
  have h3 : |θ' 3 - θ 3| ≤ ‖θ' - θ‖ := abs_coord_le_norm (θ' - θ) 3
  have hv' : |θ' 2| ≤ M := le_trans (abs_coord_le_norm θ' 2) hθ'
  have hw : |θ 0| ≤ M := le_trans (abs_coord_le_norm θ 0) hθ
  have hb_ : |θ 1| ≤ M := le_trans (abs_coord_le_norm θ 1) hθ
  have hmax_le : |max (θ 0 * s + θ 1) 0| ≤ M * max |a| |b| + M := by
    rw [abs_of_nonneg (le_max_right _ _)]
    apply max_le _ (by positivity)
    calc θ 0 * s + θ 1 ≤ |θ 0 * s + θ 1| := le_abs_self _
      _ ≤ |θ 0 * s| + |θ 1| := abs_add_le _ _
      _ = |θ 0| * |s| + |θ 1| := by rw [abs_mul]
      _ ≤ M * max |a| |b| + M := by gcongr
  have hdiff_max : |max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0| ≤
      (max |a| |b| + 1) * ‖θ' - θ‖ := by
    calc |max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0|
        ≤ |(θ' 0 * s + θ' 1) - (θ 0 * s + θ 1)| := abs_max_zero_sub_le _ _
      _ = |(θ' 0 - θ 0) * s + (θ' 1 - θ 1)| := by ring_nf
      _ ≤ |(θ' 0 - θ 0) * s| + |θ' 1 - θ 1| := abs_add_le _ _
      _ = |θ' 0 - θ 0| * |s| + |θ' 1 - θ 1| := by rw [abs_mul]
      _ ≤ ‖θ' - θ‖ * max |a| |b| + ‖θ' - θ‖ := by gcongr
      _ = (max |a| |b| + 1) * ‖θ' - θ‖ := by ring
  unfold realization
  have hsplit : θ' 2 * max (θ' 0 * s + θ' 1) 0 + θ' 3 - (θ 2 * max (θ 0 * s + θ 1) 0 + θ 3) =
      θ' 2 * (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0) +
      (θ' 2 - θ 2) * max (θ 0 * s + θ 1) 0 + (θ' 3 - θ 3) := by ring
  rw [hsplit]
  calc |θ' 2 * (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0) +
          (θ' 2 - θ 2) * max (θ 0 * s + θ 1) 0 + (θ' 3 - θ 3)|
      ≤ |θ' 2 * (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0) +
          (θ' 2 - θ 2) * max (θ 0 * s + θ 1) 0| + |θ' 3 - θ 3| := abs_add_le _ _
    _ ≤ |θ' 2 * (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0)| +
          |(θ' 2 - θ 2) * max (θ 0 * s + θ 1) 0| + |θ' 3 - θ 3| := by
        linarith [abs_add_le (θ' 2 * (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0))
          ((θ' 2 - θ 2) * max (θ 0 * s + θ 1) 0)]
    _ = |θ' 2| * |max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0| +
          |θ' 2 - θ 2| * |max (θ 0 * s + θ 1) 0| + |θ' 3 - θ 3| := by simp only [abs_mul]
    _ ≤ M * ((max |a| |b| + 1) * ‖θ' - θ‖) +
          ‖θ' - θ‖ * (M * max |a| |b| + M) + ‖θ' - θ‖ := by gcongr
    _ = (M * (max |a| |b| + 1) + (M * max |a| |b| + M) + 1) * ‖θ' - θ‖ := by ring

lemma continuousOn_activeLen {a b : ℝ} (hab : a ≤ b) :
    ContinuousOn (activeLen a b) {θ : Fin 4 → ℝ | 0 < R2 θ} := by
  intro θ hθ
  have hR2 : 0 < θ 0 ^ 2 + θ 1 ^ 2 := hθ
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hw : 0 < θ 0
  · have hopen : IsOpen {x : Fin 4 → ℝ | 0 < x 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    have heq : activeLen a b =ᶠ[𝓝 θ] fun x => b - max a (min b (-(x 1) / x 0)) := by
      filter_upwards [hopen.mem_nhds hw] with x hx
      simp [activeLen, hx]
    rw [continuousAt_congr heq]
    have hne : θ 0 ≠ 0 := ne_of_gt hw
    fun_prop (disch := assumption)
  · by_cases hwn : θ 0 < 0
    · have hopen : IsOpen {x : Fin 4 → ℝ | x 0 < 0} :=
        isOpen_lt (continuous_apply 0) continuous_const
      have heq : activeLen a b =ᶠ[𝓝 θ] fun x => max a (min b (-(x 1) / x 0)) - a := by
        filter_upwards [hopen.mem_nhds hwn] with x hx
        simp [activeLen, not_lt.mpr hx.le, hx]
      rw [continuousAt_congr heq]
      have hne : θ 0 ≠ 0 := ne_of_lt hwn
      fun_prop (disch := assumption)
    · have hw0 : θ 0 = 0 := le_antisymm (not_lt.mp hw) (not_lt.mp hwn)
      have hbne : θ 1 ≠ 0 := by
        intro h1; rw [hw0, h1] at hR2; norm_num at hR2
      set S := max |a| |b| + 1
      rcases lt_or_gt_of_ne hbne with hbn | hbp
      · have hopen : IsOpen {x : Fin 4 → ℝ | x 1 < -|x 0| * S} :=
          isOpen_lt (continuous_apply 1) (by fun_prop)
        have hmem : θ ∈ {x : Fin 4 → ℝ | x 1 < -|x 0| * S} := by
          simp [hw0, hbn]
        have heq : activeLen a b =ᶠ[𝓝 θ] fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hmem] with x hx
          have hxb : x 1 < -|x 0| * S := hx
          unfold activeLen
          split_ifs with h1 h2 h3
          · have hmin : b ≤ -x 1 / x 0 := by
              rw [le_div_iff₀ h1]
              have : b ≤ S := by linarith [le_abs_self b, le_max_right |a| |b|]
              rw [abs_of_pos h1] at hxb
              nlinarith
            rw [min_eq_left hmin, max_eq_right hab, sub_self]
          · have hmax : -x 1 / x 0 ≤ a := by
              have hnx : 0 < -x 0 := by linarith
              have : -x 1 / x 0 = x 1 / (-x 0) := by ring
              rw [this, div_le_iff₀ hnx]
              have : -S ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
              rw [abs_of_neg h2] at hxb
              nlinarith
            rw [min_eq_right (le_trans hmax hab), max_eq_left hmax, sub_self]
          · exfalso
            have hx0 : x 0 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
            rw [hx0, abs_zero] at hxb; linarith
          · rfl
        rw [continuousAt_congr heq]
        exact continuousAt_const
      · have hopen : IsOpen {x : Fin 4 → ℝ | |x 0| * S < x 1} :=
          isOpen_lt (by fun_prop) (continuous_apply 1)
        have hmem : θ ∈ {x : Fin 4 → ℝ | |x 0| * S < x 1} := by
          simp [hw0, hbp]
        have heq : activeLen a b =ᶠ[𝓝 θ] fun _ => b - a := by
          filter_upwards [hopen.mem_nhds hmem] with x hx
          have hxb : |x 0| * S < x 1 := hx
          unfold activeLen
          split_ifs with h1 h2 h3
          · have hmin : -x 1 / x 0 ≤ a := by
              rw [div_le_iff₀ h1]
              have : -S ≤ a := by linarith [neg_abs_le a, le_max_left |a| |b|]
              rw [abs_of_pos h1] at hxb
              nlinarith
            rw [min_eq_right (le_trans hmin hab), max_eq_left hmin]
          · have hmax : b ≤ -x 1 / x 0 := by
              have hnx : 0 < -x 0 := by linarith
              have : -x 1 / x 0 = x 1 / (-x 0) := by ring
              rw [this, le_div_iff₀ hnx]
              have : b ≤ S := by linarith [le_abs_self b, le_max_right |a| |b|]
              rw [abs_of_neg h2] at hxb
              nlinarith
            rw [min_eq_left hmax, max_eq_right hab]
          · rfl
          · exfalso
            have hx0 : x 0 = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
            rw [hx0, abs_zero] at hxb; linarith
        rw [continuousAt_congr heq]
        exact continuousAt_const

lemma risk_lipschitz_ball {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ' θ : Fin 4 → ℝ, ‖θ'‖ ≤ M → ‖θ‖ ≤ M →
      |risk a b f θ' - risk a b f θ| ≤ K * ‖θ' - θ‖ := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  set Mf' := max Mf 0
  set S := max |a| |b| + 1
  set K_real := M * S + (M * max |a| |b| + M) + 1
  set M_r := M * (M * max |a| |b| + M) + M + Mf'
  set C := (b - a) * (2 * M_r * K_real)
  have hC_nn : 0 ≤ C := by
    have : 0 ≤ b - a := by linarith
    positivity
  refine ⟨C, hC_nn, fun θ' θ hθ' hθ => ?_⟩
  have hr_bd : ∀ (x : Fin 4 → ℝ), ‖x‖ ≤ M → ∀ s ∈ Set.Icc a b, |realization x s - f s| ≤ M_r := by
    intro x hx s hs
    have hsB : |s| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) hs.1,
             le_trans hs.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
    have h0 := le_trans (abs_coord_le_norm x 0) hx
    have h1 := le_trans (abs_coord_le_norm x 1) hx
    have h2 := le_trans (abs_coord_le_norm x 2) hx
    have h3 := le_trans (abs_coord_le_norm x 3) hx
    have hfs : |f s| ≤ Mf' := le_trans (by simpa [Real.norm_eq_abs] using hMf s hs) (le_max_left _ _)
    have hmax : |max (x 0 * s + x 1) 0| ≤ M * max |a| |b| + M := by
      rw [abs_of_nonneg (le_max_right _ _)]
      apply max_le _ (by positivity)
      calc x 0 * s + x 1 ≤ |x 0 * s + x 1| := le_abs_self _
        _ ≤ |x 0| * |s| + |x 1| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ M * max |a| |b| + M := by gcongr
    unfold realization
    calc |x 2 * max (x 0 * s + x 1) 0 + x 3 - f s|
        ≤ |x 2 * max (x 0 * s + x 1) 0 + x 3| + |f s| := abs_sub _ _
      _ ≤ |x 2| * |max (x 0 * s + x 1) 0| + |x 3| + |f s| := by
          rw [← abs_mul]; linarith [abs_add_le (x 2 * max (x 0 * s + x 1) 0) (x 3)]
      _ ≤ M * (M * max |a| |b| + M) + M + Mf' := by gcongr
  have hint1 : IntervalIntegrable (fun s => (realization θ' s - f s) ^ 2) volume a b :=
    (((realization_continuous θ').continuousOn.sub hfc).pow 2).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun s => (realization θ s - f s) ^ 2) volume a b :=
    (((realization_continuous θ).continuousOn.sub hfc).pow 2).intervalIntegrable_of_Icc hab
  unfold risk
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hbound : ∀ s ∈ Set.uIoc a b,
      ‖(realization θ' s - f s) ^ 2 - (realization θ s - f s) ^ 2‖ ≤
        2 * M_r * K_real * ‖θ' - θ‖ := by
    intro s hs
    rw [uIoc_of_le hab] at hs
    have hsIcc : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs]
    have hfac : (realization θ' s - f s) ^ 2 - (realization θ s - f s) ^ 2 =
        ((realization θ' s - f s) + (realization θ s - f s)) *
        (realization θ' s - realization θ s) := by ring
    rw [hfac, abs_mul]
    have hsum : |(realization θ' s - f s) + (realization θ s - f s)| ≤ 2 * M_r := by
      calc |(realization θ' s - f s) + (realization θ s - f s)|
          ≤ |realization θ' s - f s| + |realization θ s - f s| := abs_add_le _ _
        _ ≤ M_r + M_r := add_le_add (hr_bd θ' hθ' s hsIcc) (hr_bd θ hθ s hsIcc)
        _ = 2 * M_r := by ring
    have hsub := abs_realization_sub_le hM hθ hθ' hsIcc
    calc |(realization θ' s - f s) + (realization θ s - f s)| * |realization θ' s - realization θ s|
        ≤ (2 * M_r) * (K_real * ‖θ' - θ‖) := mul_le_mul hsum hsub (abs_nonneg _) (by positivity)
      _ = 2 * M_r * K_real * ‖θ' - θ‖ := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
  calc |∫ s in a..b, ((realization θ' s - f s) ^ 2 - (realization θ s - f s) ^ 2)|
      ≤ 2 * M_r * K_real * ‖θ' - θ‖ * (b - a) := this
    _ = C * ‖θ' - θ‖ := by ring

lemma continuousAt_integral_param {a b : ℝ} (hab : a ≤ b)
    (g : (Fin 4 → ℝ) → ℝ → ℝ) (p q : (Fin 4 → ℝ) → ℝ) (θ : Fin 4 → ℝ)
    (hp : ContinuousAt p θ) (hq : ContinuousAt q θ)
    (hpq : ∀ x, p x ∈ Set.Icc a b ∧ q x ∈ Set.Icc a b)
    (hg : ∀ x, ContinuousOn (g x) (Set.Icc a b))
    (hgunif : ∀ ε > 0, ∃ δ > 0, ∀ x, ‖x - θ‖ < δ → ∀ s ∈ Set.Icc a b, |g x s - g θ s| ≤ ε) :
    ContinuousAt (fun x => ∫ s in p x..q x, g x s) θ := by
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg θ)
  set Mg' := max Mg 1
  have hMg_pos : 0 < Mg' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlen : 0 < b - a + 1 := by linarith
  obtain ⟨δ1, hδ1, h1⟩ := hgunif (ε / (3 * (b - a + 1))) (by positivity)
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp hp (ε / (3 * Mg')) (by positivity)
  obtain ⟨δ3, hδ3, h3⟩ := Metric.continuousAt_iff.mp hq (ε / (3 * Mg')) (by positivity)
  refine ⟨min δ1 (min δ2 δ3), lt_min hδ1 (lt_min hδ2 hδ3), fun x hx => ?_⟩
  rw [dist_eq_norm] at hx
  have hx1 : ‖x - θ‖ < δ1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : dist (p x) (p θ) < ε / (3 * Mg') :=
    h2 (by rw [dist_eq_norm]; exact lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hx3 : dist (q x) (q θ) < ε / (3 * Mg') :=
    h3 (by rw [dist_eq_norm]; exact lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hpx := (hpq x).1; have hqx := (hpq x).2
  have hpθ := (hpq θ).1; have hqθ := (hpq θ).2
  have hi_gx : IntervalIntegrable (g x) volume (p x) (q x) :=
    ((hg x).mono (uIcc_subset_Icc hpx hqx)).intervalIntegrable
  have hi_gθ_x : IntervalIntegrable (g θ) volume (p x) (q x) :=
    ((hg θ).mono (uIcc_subset_Icc hpx hqx)).intervalIntegrable
  have hi_gθ_ab : IntervalIntegrable (g θ) volume a b :=
    (hg θ).intervalIntegrable_of_Icc hab
  have hmem_u : ∀ r ∈ Set.Icc a b, r ∈ uIcc a b := fun r hr => by rw [uIcc_of_le hab]; exact hr
  have hsub_eq : (∫ s in p x..q x, g x s) - (∫ s in p θ..q θ, g θ s) =
      (∫ s in p x..q x, (g x s - g θ s)) +
      (∫ s in p x..p θ, g θ s) + (∫ s in q θ..q x, g θ s) := by
    rw [intervalIntegral.integral_sub hi_gx hi_gθ_x]
    have h_adj1 := intervalIntegral.integral_add_adjacent_intervals
      (hi_gθ_ab.mono_set (uIcc_subset_uIcc (hmem_u _ hpx) (hmem_u _ hpθ)))
      (hi_gθ_ab.mono_set (uIcc_subset_uIcc (hmem_u _ hpθ) (hmem_u _ hqθ)))
    have h_adj2 := intervalIntegral.integral_add_adjacent_intervals
      (hi_gθ_ab.mono_set (uIcc_subset_uIcc (hmem_u _ hpx) (hmem_u _ hqθ)))
      (hi_gθ_ab.mono_set (uIcc_subset_uIcc (hmem_u _ hqθ) (hmem_u _ hqx)))
    linarith
  rw [Real.dist_eq, hsub_eq]
  have ht1 : |∫ s in p x..q x, (g x s - g θ s)| ≤ ε / 3 := by
    have hb1 : ∀ s ∈ uIoc (p x) (q x), ‖g x s - g θ s‖ ≤ ε / (3 * (b - a + 1)) := by
      intro s hs
      rw [Real.norm_eq_abs]
      exact h1 x hx1 s (uIcc_subset_Icc hpx hqx (uIoc_subset_uIcc hs))
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb1
    rw [Real.norm_eq_abs] at this
    have hlen_pq : |q x - p x| ≤ b - a + 1 := by
      rw [abs_le]; constructor <;> linarith [hpx.1, hpx.2, hqx.1, hqx.2]
    calc |∫ s in p x..q x, (g x s - g θ s)|
        ≤ ε / (3 * (b - a + 1)) * |q x - p x| := this
      _ ≤ ε / (3 * (b - a + 1)) * (b - a + 1) := by gcongr
      _ = ε / 3 := by field_simp
  have ht2 : |∫ s in p x..p θ, g θ s| < ε / 3 := by
    have hb2 : ∀ s ∈ uIoc (p x) (p θ), ‖g θ s‖ ≤ Mg' := fun s hs =>
      le_trans (hMg s (uIcc_subset_Icc hpx hpθ (uIoc_subset_uIcc hs))) (le_max_left _ _)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb2
    rw [Real.norm_eq_abs] at this
    rw [Real.dist_eq, abs_sub_comm] at hx2
    calc |∫ s in p x..p θ, g θ s| ≤ Mg' * |p θ - p x| := this
      _ < Mg' * (ε / (3 * Mg')) := by gcongr
      _ = ε / 3 := by field_simp
  have ht3 : |∫ s in q θ..q x, g θ s| < ε / 3 := by
    have hb3 : ∀ s ∈ uIoc (q θ) (q x), ‖g θ s‖ ≤ Mg' := fun s hs =>
      le_trans (hMg s (uIcc_subset_Icc hqθ hqx (uIoc_subset_uIcc hs))) (le_max_left _ _)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb3
    rw [Real.norm_eq_abs] at this
    rw [Real.dist_eq] at hx3
    calc |∫ s in q θ..q x, g θ s| ≤ Mg' * |q x - q θ| := this
      _ < Mg' * (ε / (3 * Mg')) := by gcongr
      _ = ε / 3 := by field_simp
  calc |(∫ s in p x..q x, (g x s - g θ s)) + (∫ s in p x..p θ, g θ s) + (∫ s in q θ..q x, g θ s)|
      ≤ |(∫ s in p x..q x, (g x s - g θ s)) + (∫ s in p x..p θ, g θ s)| +
          |∫ s in q θ..q x, g θ s| := abs_add_le _ _
    _ ≤ |∫ s in p x..q x, (g x s - g θ s)| + |∫ s in p x..p θ, g θ s| +
          |∫ s in q θ..q x, g θ s| := by
        linarith [abs_add_le (∫ s in p x..q x, (g x s - g θ s)) (∫ s in p x..p θ, g θ s)]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

lemma continuousAt_integral_ind {a b : ℝ} (hab : a ≤ b)
    (g : (Fin 4 → ℝ) → ℝ → ℝ) (θ : Fin 4 → ℝ) (hR2 : 0 < R2 θ)
    (hg : ∀ x, ContinuousOn (g x) (Set.Icc a b))
    (hgunif : ∀ ε > 0, ∃ δ > 0, ∀ x, ‖x - θ‖ < δ → ∀ s ∈ Set.Icc a b, |g x s - g θ s| ≤ ε) :
    ContinuousAt (fun x => ∫ s in a..b, g x s * (if 0 < x 0 * s + x 1 then (1 : ℝ) else 0)) θ := by
  have hS : ∀ s ∈ Set.Icc a b, |s| ≤ max |a| |b| := fun s hs => by
    rw [abs_le]
    exact ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) hs.1,
           le_trans hs.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
  by_cases hw : 0 < θ 0
  · have hopen : IsOpen {x : Fin 4 → ℝ | 0 < x 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    have heq : (fun x => ∫ s in a..b, g x s * (if 0 < x 0 * s + x 1 then (1 : ℝ) else 0)) =ᶠ[𝓝 θ]
        (fun x => ∫ s in (max a (min b (-x 1 / x 0)))..b, g x s) := by
      filter_upwards [hopen.mem_nhds hw] with x hx
      exact integral_mul_ind_pos_w hab ((hg x).intervalIntegrable_of_Icc hab) hx
    rw [continuousAt_congr heq]
    have hne : θ 0 ≠ 0 := ne_of_gt hw
    exact continuousAt_integral_param hab g (fun x => max a (min b (-x 1 / x 0))) (fun _ => b) θ
      (by fun_prop (disch := assumption)) continuousAt_const
      (fun x => ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, ⟨hab, le_rfl⟩⟩) hg hgunif
  · by_cases hwn : θ 0 < 0
    · have hopen : IsOpen {x : Fin 4 → ℝ | x 0 < 0} :=
        isOpen_lt (continuous_apply 0) continuous_const
      have heq : (fun x => ∫ s in a..b, g x s * (if 0 < x 0 * s + x 1 then (1 : ℝ) else 0)) =ᶠ[𝓝 θ]
          (fun x => ∫ s in a..(max a (min b (-x 1 / x 0))), g x s) := by
        filter_upwards [hopen.mem_nhds hwn] with x hx
        exact integral_mul_ind_neg_w hab ((hg x).intervalIntegrable_of_Icc hab) hx
      rw [continuousAt_congr heq]
      have hne : θ 0 ≠ 0 := ne_of_lt hwn
      exact continuousAt_integral_param hab g (fun _ => a) (fun x => max a (min b (-x 1 / x 0))) θ
        continuousAt_const (by fun_prop (disch := assumption))
        (fun x => ⟨⟨le_rfl, hab⟩, ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩⟩) hg hgunif
    · have hw0 : θ 0 = 0 := le_antisymm (not_lt.mp hw) (not_lt.mp hwn)
      have hR2' : 0 < θ 0 ^ 2 + θ 1 ^ 2 := hR2
      have hbne : θ 1 ≠ 0 := by intro h1; rw [hw0, h1] at hR2'; norm_num at hR2'
      set B := max |a| |b| + 1
      rcases lt_or_gt_of_ne hbne with hbn | hbp
      · have hopen : IsOpen {x : Fin 4 → ℝ | x 1 < -|x 0| * B} :=
          isOpen_lt (continuous_apply 1) (by fun_prop)
        have heq : (fun x => ∫ s in a..b, g x s * (if 0 < x 0 * s + x 1 then (1 : ℝ) else 0)) =ᶠ[𝓝 θ]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [hopen.mem_nhds (by simp [hw0, hbn])] with x hx
          have hneg : ∀ s ∈ uIcc a b, ¬ (0 < x 0 * s + x 1) := by
            intro s hs; rw [uIcc_of_le hab] at hs
            have hxb : x 1 < -|x 0| * B := hx
            have : x 0 * s ≤ |x 0| * max |a| |b| :=
              le_trans (le_abs_self _) (by rw [abs_mul]; gcongr; exact hS s hs)
            nlinarith [abs_nonneg (x 0)]
          have hcon : ∫ s in a..b, g x s * (if 0 < x 0 * s + x 1 then (1 : ℝ) else 0) =
              ∫ _ in a..b, (0 : ℝ) :=
            intervalIntegral.integral_congr (fun s hs => by simp [hneg s hs])
          rw [hcon, intervalIntegral.integral_zero]
        rw [continuousAt_congr heq]; exact continuousAt_const
      · have hopen : IsOpen {x : Fin 4 → ℝ | |x 0| * B < x 1} :=
          isOpen_lt (by fun_prop) (continuous_apply 1)
        have heq : (fun x => ∫ s in a..b, g x s * (if 0 < x 0 * s + x 1 then (1 : ℝ) else 0)) =ᶠ[𝓝 θ]
            (fun x => ∫ s in a..b, g x s) := by
          filter_upwards [hopen.mem_nhds (by simp [hw0, hbp])] with x hx
          have hpos : ∀ s ∈ uIcc a b, 0 < x 0 * s + x 1 := by
            intro s hs; rw [uIcc_of_le hab] at hs
            have hxb : |x 0| * B < x 1 := hx
            have : -(|x 0| * max |a| |b|) ≤ x 0 * s := by
              have := neg_abs_le (x 0 * s); rw [abs_mul] at this
              have h2 : |x 0| * |s| ≤ |x 0| * max |a| |b| := by gcongr; exact hS s hs
              linarith
            nlinarith [abs_nonneg (x 0)]
          exact intervalIntegral.integral_congr (fun s hs => by simp [hpos s hs])
        rw [continuousAt_congr heq]
        exact continuousAt_integral_param hab g (fun _ => a) (fun _ => b) θ
          continuousAt_const continuousAt_const
          (fun _ => ⟨⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩⟩) hg hgunif

lemma continuousOn_grad {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (grad a b f) {θ : Fin 4 → ℝ | 0 < R2 θ} := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  set Mf' := max Mf 0
  have hS : ∀ s ∈ Set.Icc a b, |s| ≤ max |a| |b| := fun s hs => by
    rw [abs_le]
    exact ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) hs.1,
           le_trans hs.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
  have hunif_res : ∀ θ : Fin 4 → ℝ, ∀ ε > 0, ∃ δ > 0, ∀ x, ‖x - θ‖ < δ → ∀ s ∈ Set.Icc a b,
      |(realization x s - f s) - (realization θ s - f s)| ≤ ε := by
    intro θ ε hε
    set M := ‖θ‖ + 1
    have hM : 0 ≤ M := by positivity
    set K := M * (max |a| |b| + 1) + (M * max |a| |b| + M) + 1
    have hK : 0 < K := by positivity
    refine ⟨min 1 (ε / K), lt_min zero_lt_one (by positivity), fun x hx s hs => ?_⟩
    have hxM : ‖x‖ ≤ M := by
      have : ‖x‖ ≤ ‖x - θ‖ + ‖θ‖ := by simpa using norm_add_le (x - θ) θ
      linarith [lt_of_lt_of_le hx (min_le_left _ _)]
    have hsub := abs_realization_sub_le hM (by linarith : ‖θ‖ ≤ M) hxM hs
    have hsimp : (realization x s - f s) - (realization θ s - f s) = realization x s - realization θ s := by ring
    rw [hsimp]
    calc |realization x s - realization θ s| ≤ K * ‖x - θ‖ := hsub
      _ ≤ K * (ε / K) := by gcongr; exact (lt_of_lt_of_le hx (min_le_right _ _)).le
      _ = ε := by field_simp
  have hunif_s : ∀ θ : Fin 4 → ℝ, ∀ ε > 0, ∃ δ > 0, ∀ x, ‖x - θ‖ < δ → ∀ s ∈ Set.Icc a b,
      |(realization x s - f s) * s - (realization θ s - f s) * s| ≤ ε := by
    intro θ ε hε
    set B := max |a| |b| + 1
    have hB : 0 < B := by positivity
    obtain ⟨δ, hδ, h⟩ := hunif_res θ (ε / B) (by positivity)
    refine ⟨δ, hδ, fun x hx s hs => ?_⟩
    have : (realization x s - f s) * s - (realization θ s - f s) * s =
        ((realization x s - f s) - (realization θ s - f s)) * s := by ring
    rw [this, abs_mul]
    calc |(realization x s - f s) - (realization θ s - f s)| * |s|
        ≤ (ε / B) * B := mul_le_mul (h x hx s hs) (by linarith [hS s hs]) (abs_nonneg _) (by positivity)
      _ = ε := by field_simp
  have hunif_max : ∀ θ : Fin 4 → ℝ, ∀ ε > 0, ∃ δ > 0, ∀ x, ‖x - θ‖ < δ → ∀ s ∈ Set.Icc a b,
      |(realization x s - f s) * max (x 0 * s + x 1) 0 -
       (realization θ s - f s) * max (θ 0 * s + θ 1) 0| ≤ ε := by
    intro θ ε hε
    set M := ‖θ‖ + 1
    set B := max |a| |b| + 1
    set M_max := M * max |a| |b| + M + 1
    set M_r := M * (M * max |a| |b| + M) + M + Mf' + 1
    have hB : 0 < B := by positivity
    have hM_max : 0 < M_max := by positivity
    have hM_r : 0 < M_r := by positivity
    obtain ⟨δ1, hδ1, h1⟩ := hunif_res θ (ε / (2 * M_max)) (by positivity)
    refine ⟨min 1 (min δ1 (ε / (2 * M_r * B))), lt_min zero_lt_one (lt_min hδ1 (by positivity)),
      fun x hx s hs => ?_⟩
    have hxM : ‖x‖ ≤ M := by
      have : ‖x‖ ≤ ‖x - θ‖ + ‖θ‖ := by simpa using norm_add_le (x - θ) θ
      linarith [lt_of_lt_of_le hx (min_le_left _ _)]
    have hx1 : ‖x - θ‖ < δ1 := lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _))
    have hx2 : ‖x - θ‖ < ε / (2 * M_r * B) :=
      lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_right _ _))
    have hmax_x : |max (x 0 * s + x 1) 0| ≤ M_max := by
      rw [abs_of_nonneg (le_max_right _ _)]
      apply max_le _ (by positivity)
      have hx0 := le_trans (abs_coord_le_norm x 0) hxM
      have hx1' := le_trans (abs_coord_le_norm x 1) hxM
      calc x 0 * s + x 1 ≤ |x 0| * |s| + |x 1| := by
            rw [← abs_mul]; exact le_trans (le_abs_self _) (abs_add_le _ _)
        _ ≤ M * max |a| |b| + M := by gcongr; exact hS s hs
        _ ≤ M_max := by linarith
    have hr_θ : |realization θ s - f s| ≤ M_r := by
      have hθM : ‖θ‖ ≤ M := by linarith
      have h0 := le_trans (abs_coord_le_norm θ 0) hθM
      have h1' := le_trans (abs_coord_le_norm θ 1) hθM
      have h2 := le_trans (abs_coord_le_norm θ 2) hθM
      have h3 := le_trans (abs_coord_le_norm θ 3) hθM
      have hfs : |f s| ≤ Mf' := le_trans (by simpa [Real.norm_eq_abs] using hMf s hs) (le_max_left _ _)
      have hmax_θ : |max (θ 0 * s + θ 1) 0| ≤ M * max |a| |b| + M := by
        rw [abs_of_nonneg (le_max_right _ _)]
        apply max_le _ (by positivity)
        calc θ 0 * s + θ 1 ≤ |θ 0| * |s| + |θ 1| := by
              rw [← abs_mul]; exact le_trans (le_abs_self _) (abs_add_le _ _)
          _ ≤ M * max |a| |b| + M := by gcongr; exact hS s hs
      unfold realization
      calc |θ 2 * max (θ 0 * s + θ 1) 0 + θ 3 - f s|
          ≤ |θ 2| * |max (θ 0 * s + θ 1) 0| + |θ 3| + |f s| := by
            rw [← abs_mul]; linarith [abs_sub (θ 2 * max (θ 0 * s + θ 1) 0 + θ 3) (f s),
              abs_add_le (θ 2 * max (θ 0 * s + θ 1) 0) (θ 3)]
        _ ≤ M * (M * max |a| |b| + M) + M + Mf' := by gcongr
        _ ≤ M_r := by linarith
    have hdm : |max (x 0 * s + x 1) 0 - max (θ 0 * s + θ 1) 0| ≤ B * ‖x - θ‖ := by
      calc |max (x 0 * s + x 1) 0 - max (θ 0 * s + θ 1) 0|
          ≤ |(x 0 - θ 0) * s + (x 1 - θ 1)| := by
            simpa [sub_mul, add_sub_add_comm] using abs_max_zero_sub_le (x 0 * s + x 1) (θ 0 * s + θ 1)
        _ ≤ |x 0 - θ 0| * |s| + |x 1 - θ 1| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ ‖x - θ‖ * max |a| |b| + ‖x - θ‖ := by
            gcongr
            · exact abs_coord_le_norm (x - θ) 0
            · exact hS s hs
            · exact abs_coord_le_norm (x - θ) 1
        _ = B * ‖x - θ‖ := by ring
    have hsplit : (realization x s - f s) * max (x 0 * s + x 1) 0 -
        (realization θ s - f s) * max (θ 0 * s + θ 1) 0 =
        ((realization x s - f s) - (realization θ s - f s)) * max (x 0 * s + x 1) 0 +
        (realization θ s - f s) * (max (x 0 * s + x 1) 0 - max (θ 0 * s + θ 1) 0) := by ring
    rw [hsplit]
    have htri := abs_add_le
      (((realization x s - f s) - (realization θ s - f s)) * max (x 0 * s + x 1) 0)
      ((realization θ s - f s) * (max (x 0 * s + x 1) 0 - max (θ 0 * s + θ 1) 0))
    rw [abs_mul, abs_mul] at htri
    calc |((realization x s - f s) - (realization θ s - f s)) * max (x 0 * s + x 1) 0 +
          (realization θ s - f s) * (max (x 0 * s + x 1) 0 - max (θ 0 * s + θ 1) 0)|
        ≤ |(realization x s - f s) - (realization θ s - f s)| * |max (x 0 * s + x 1) 0| +
          |realization θ s - f s| * |max (x 0 * s + x 1) 0 - max (θ 0 * s + θ 1) 0| := htri
      _ ≤ (ε / (2 * M_max)) * M_max + M_r * (B * (ε / (2 * M_r * B))) := by
            gcongr
            · exact h1 x hx1 s hs
            · exact le_trans hdm (by gcongr)
      _ = ε := by field_simp; ring
  intro θ hθ
  refine ContinuousAt.continuousWithinAt ?_
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · change ContinuousAt (fun x : Fin 4 → ℝ => 2 * x 2 * ∫ s in a..b, (realization x s - f s) * s *
        (if 0 < x 0 * s + x 1 then (1 : ℝ) else 0)) θ
    exact (continuousAt_const.mul (continuous_apply 2).continuousAt).mul
      (continuousAt_integral_ind hab (fun x s => (realization x s - f s) * s) θ hθ
        (fun x => ((realization_continuous x).continuousOn.sub hfc).mul continuousOn_id)
        (hunif_s θ))
  · change ContinuousAt (fun x : Fin 4 → ℝ => 2 * x 2 * ∫ s in a..b, (realization x s - f s) *
        (if 0 < x 0 * s + x 1 then (1 : ℝ) else 0)) θ
    exact (continuousAt_const.mul (continuous_apply 2).continuousAt).mul
      (continuousAt_integral_ind hab (fun x s => realization x s - f s) θ hθ
        (fun x => (realization_continuous x).continuousOn.sub hfc)
        (hunif_res θ))
  · change ContinuousAt (fun x : Fin 4 → ℝ =>
        2 * ∫ s in a..b, (realization x s - f s) * max (x 0 * s + x 1) 0) θ
    exact continuousAt_const.mul
      (continuousAt_integral_param hab (fun x s => (realization x s - f s) * max (x 0 * s + x 1) 0)
        (fun _ => a) (fun _ => b) θ continuousAt_const continuousAt_const
        (fun _ => ⟨⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩⟩)
        (fun x => ((realization_continuous x).continuousOn.sub hfc).mul (by fun_prop))
        (hunif_max θ))
  · change ContinuousAt (fun x : Fin 4 → ℝ => 2 * ∫ s in a..b, (realization x s - f s)) θ
    exact continuousAt_const.mul
      (continuousAt_integral_param hab (fun x s => realization x s - f s)
        (fun _ => a) (fun _ => b) θ continuousAt_const continuousAt_const
        (fun _ => ⟨⟨le_rfl, hab⟩, ⟨hab, le_rfl⟩⟩)
        (fun x => (realization_continuous x).continuousOn.sub hfc)
        (hunif_res θ))

/-! ### Section 2: Derivative of `risk ∘ Θ`, Balancedness, and Energy Descent -/

/-- Helper lemma: the ReLU linearization error integral is `o(h)` along any trajectory
with `HasDerivAt Θ (-grad θ) t`. -/
lemma risk_delta_littleO {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (_hfc : ContinuousOn f (Set.Icc a b)) {Θ : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hΘ : ∀ i : Fin 4, HasDerivAt (fun u => Θ u i) (-(grad a b f (Θ t) i)) t)
    {M_r G_bd : ℝ} (hMr : 0 < M_r) (hG : 0 < G_bd)
    (hr_θ_bd : ∀ s ∈ Set.Icc a b, |realization (Θ t) s - f s| ≤ M_r)
    (hO_norm : ∀ᶠ h in 𝓝 (0 : ℝ), ‖Θ (t + h) - Θ t‖ ≤ G_bd * |h|)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : ℝ),
      |∫ s in a..b, 2 * (realization (Θ t) s - f s) * Θ t 2 *
        (max (Θ (t + h) 0 * s + Θ (t + h) 1) 0 - max (Θ t 0 * s + Θ t 1) 0 -
          (if 0 < Θ t 0 * s + Θ t 1 then
            (Θ (t + h) 0 - Θ t 0) * s + (Θ (t + h) 1 - Θ t 1) else 0))| ≤
      ε * |h| := by
  set θ := Θ t
  set g := grad a b f θ
  set S := max |a| |b| + 1
  have hS_pos : 0 < S := by positivity
  have hsB : ∀ s ∈ Set.Icc a b, |s| ≤ max |a| |b| := fun s hs => by
    rw [abs_le]
    exact ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) hs.1,
           le_trans hs.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
  by_cases hw0 : θ 0 ≠ 0
  · have hwpos : 0 < |θ 0| := abs_pos.mpr hw0
    set C_flip := 2 * M_r * |θ 2| * (S * G_bd) * (2 * (S * G_bd) / |θ 0|)
    have hC_nn : 0 ≤ C_flip := by positivity
    have hsmall_h : ∀ᶠ h in 𝓝 (0 : ℝ), C_flip * |h| ≤ ε := by
      have hr : 0 < ε / (C_flip + 1) := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      calc C_flip * |h| ≤ (C_flip + 1) * (ε / (C_flip + 1)) := by gcongr; linarith
        _ = ε := by field_simp
    filter_upwards [hO_norm, hsmall_h] with h hhO hhC
    set H := S * G_bd * |h|
    set q := -(θ 1) / θ 0
    set rad := H / |θ 0|
    have hH_nn : 0 ≤ H := by positivity
    have hrad_nn : 0 ≤ rad := by positivity
    set Iflip := Set.Icc (q - rad) (q + rad)
    have hmeas_flip : MeasurableSet Iflip := measurableSet_Icc
    have hint_rhs : IntervalIntegrable
        (Set.indicator Iflip (fun _ => 2 * M_r * |θ 2| * H)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hmeas_flip
    have hpt : ∀ s ∈ Set.Icc a b,
        ‖2 * (realization θ s - f s) * θ 2 *
          (max (Θ (t + h) 0 * s + Θ (t + h) 1) 0 - max (θ 0 * s + θ 1) 0 -
            (if 0 < θ 0 * s + θ 1 then (Θ (t + h) 0 - θ 0) * s + (Θ (t + h) 1 - θ 1) else 0))‖ ≤
        Set.indicator Iflip (fun _ => 2 * M_r * |θ 2| * H) s := by
      intro s hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      set δs := (Θ (t + h) 0 - θ 0) * s + (Θ (t + h) 1 - θ 1)
      have hδs : |δs| ≤ H := by
        calc |δs| ≤ |Θ (t + h) 0 - θ 0| * |s| + |Θ (t + h) 1 - θ 1| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ ‖Θ (t + h) - θ‖ * max |a| |b| + ‖Θ (t + h) - θ‖ := by
              gcongr
              · exact abs_coord_le_norm (Θ (t + h) - θ) 0
              · exact hsB s hs
              · exact abs_coord_le_norm (Θ (t + h) - θ) 1
          _ = S * ‖Θ (t + h) - θ‖ := by ring
          _ ≤ S * (G_bd * |h|) := by gcongr
          _ = H := by ring
      have hlin_err := relu_linear_error (θ 0 * s + θ 1) δs
      rw [show θ 0 * s + θ 1 + δs = Θ (t + h) 0 * s + Θ (t + h) 1 by ring] at hlin_err
      by_cases hflip : |θ 0 * s + θ 1| ≤ |δs|
      · have hs_mem : s ∈ Iflip := by
          have hleH : |θ 0 * s + θ 1| ≤ H := le_trans hflip hδs
          have hsq : |θ 0| * |s - q| ≤ H := by
            rw [← abs_mul]
            have h_eq : θ 0 * (s - q) = θ 0 * s + θ 1 := by
              dsimp only [q]; field_simp [hw0]; ring
            rw [h_eq]; exact hleH
          have hsr : |s - q| ≤ rad := (le_div_iff₀' hwpos).mpr hsq
          rw [abs_le] at hsr
          exact ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_mem hs_mem, if_pos hflip, mul_one] at *
        have hr1 := hr_θ_bd s hs
        calc 2 * |realization θ s - f s| * |θ 2| *
              |max (Θ (t + h) 0 * s + Θ (t + h) 1) 0 - max (θ 0 * s + θ 1) 0 -
                (if 0 < θ 0 * s + θ 1 then δs else 0)|
            ≤ 2 * M_r * |θ 2| * |δs| := by gcongr
          _ ≤ 2 * M_r * |θ 2| * H := by gcongr
      · rw [if_neg hflip, mul_zero] at hlin_err
        have h0 := le_antisymm hlin_err (abs_nonneg _)
        rw [h0, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) s
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun s hs => hpt s ⟨hs.1.le, hs.2⟩) hint_rhs
    rw [Real.norm_eq_abs] at hnorm_le
    have hrhs_le : ∫ s in a..b, Set.indicator Iflip (fun _ => 2 * M_r * |θ 2| * H) s ≤
        2 * M_r * |θ 2| * H * (2 * rad) := by
      rw [intervalIntegral.integral_of_le hab, setIntegral_indicator hmeas_flip]
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hvol : (volume (Set.Ioc a b ∩ Iflip)).toReal ≤ 2 * rad := by
        calc (volume (Set.Ioc a b ∩ Iflip)).toReal
            ≤ (volume Iflip).toReal :=
              ENNReal.toReal_mono (by simp [Iflip]) (measure_mono Set.inter_subset_right)
          _ = 2 * rad := by
              simp only [Iflip, Real.volume_Icc]
              rw [ENNReal.toReal_ofReal (by linarith)]
              ring
      calc (2 * M_r * |θ 2| * H) * volume.real (Set.Ioc a b ∩ Iflip)
          = (2 * M_r * |θ 2| * H) * (volume (Set.Ioc a b ∩ Iflip)).toReal := rfl
        _ ≤ (2 * M_r * |θ 2| * H) * (2 * rad) := by gcongr
    calc |∫ s in a..b, _| ≤ 2 * M_r * |θ 2| * H * (2 * rad) := le_trans hnorm_le hrhs_le
      _ = C_flip * |h| * |h| := by dsimp only [C_flip, H, rad]; ring
      _ ≤ ε * |h| := by gcongr
  · push Not at hw0
    by_cases hb0 : θ 1 ≠ 0
    · have hbpos : 0 < |θ 1| := abs_pos.mpr hb0
      have hsmall : ∀ᶠ h in 𝓝 (0 : ℝ), S * G_bd * |h| < |θ 1| := by
        have hr : 0 < |θ 1| / (S * G_bd) := by positivity
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with h hh
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
        calc S * G_bd * |h| < S * G_bd * (|θ 1| / (S * G_bd)) := by gcongr
          _ = |θ 1| := by field_simp
      filter_upwards [hO_norm, hsmall] with h hhO hhS
      have hzero : ∀ s ∈ uIcc a b,
          2 * (realization θ s - f s) * θ 2 *
            (max (Θ (t + h) 0 * s + Θ (t + h) 1) 0 - max (θ 0 * s + θ 1) 0 -
              (if 0 < θ 0 * s + θ 1 then (Θ (t + h) 0 - θ 0) * s + (Θ (t + h) 1 - θ 1) else 0)) = 0 := by
        intro s hs
        rw [uIcc_of_le hab] at hs
        set δs := (Θ (t + h) 0 - θ 0) * s + (Θ (t + h) 1 - θ 1)
        have hδs : |δs| < |θ 0 * s + θ 1| := by
          rw [hw0, zero_mul, zero_add]
          calc |δs| ≤ |Θ (t + h) 0 - θ 0| * |s| + |Θ (t + h) 1 - θ 1| := by
                rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ ‖Θ (t + h) - θ‖ * max |a| |b| + ‖Θ (t + h) - θ‖ := by
                gcongr
                · exact abs_coord_le_norm (Θ (t + h) - θ) 0
                · exact hsB s hs
                · exact abs_coord_le_norm (Θ (t + h) - θ) 1
            _ = S * ‖Θ (t + h) - θ‖ := by ring
            _ ≤ S * (G_bd * |h|) := by gcongr
            _ < |θ 1| := by linarith
        have herr := relu_linear_error (θ 0 * s + θ 1) δs
        rw [show θ 0 * s + θ 1 + δs = Θ (t + h) 0 * s + Θ (t + h) 1 by ring,
            if_neg (not_le.mpr hδs), mul_zero] at herr
        have h0 := le_antisymm herr (abs_nonneg _)
        rw [abs_eq_zero.mp h0, mul_zero]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, abs_zero]
      positivity
    · push Not at hb0
      have hg0 : g 0 = 0 := by simp [g, grad, hw0, hb0]
      have hg1 : g 1 = 0 := by simp [g, grad, hw0, hb0]
      set D := (b - a + 1) * (2 * M_r * |θ 2| + 1) * S
      have hD : 0 < D := by
        have : 0 < b - a + 1 := by linarith
        positivity
      have ho0 : ∀ᶠ h in 𝓝 (0 : ℝ), |Θ (t + h) 0| ≤ (ε / (2 * D)) * |h| := by
        have hd := hasDerivAt_iff_isLittleO_nhds_zero.mp (hΘ 0)
        have h1 := (Asymptotics.isLittleO_iff.mp hd) (by positivity : 0 < ε / (2 * D))
        filter_upwards [h1] with h hh
        simpa [θ, hw0, hg0, Real.norm_eq_abs] using hh
      have ho1 : ∀ᶠ h in 𝓝 (0 : ℝ), |Θ (t + h) 1| ≤ (ε / (2 * D)) * |h| := by
        have hd := hasDerivAt_iff_isLittleO_nhds_zero.mp (hΘ 1)
        have h1 := (Asymptotics.isLittleO_iff.mp hd) (by positivity : 0 < ε / (2 * D))
        filter_upwards [h1] with h hh
        simpa [θ, hb0, hg1, Real.norm_eq_abs] using hh
      filter_upwards [ho0, ho1] with h hh0 hh1
      have hbd : ∀ s ∈ uIoc a b,
          ‖2 * (realization θ s - f s) * θ 2 *
            (max (Θ (t + h) 0 * s + Θ (t + h) 1) 0 - max (θ 0 * s + θ 1) 0 -
              (if 0 < θ 0 * s + θ 1 then (Θ (t + h) 0 - θ 0) * s + (Θ (t + h) 1 - θ 1) else 0))‖ ≤
          (ε / (b - a + 1)) * |h| := by
        intro s hs
        rw [uIoc_of_le hab] at hs
        have hsIcc : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2⟩
        simp only [hw0, hb0, zero_mul, add_zero, max_self, lt_self_iff_false, ↓reduceIte,
          sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm : |max (Θ (t + h) 0 * s + Θ (t + h) 1) 0| ≤ S * ((ε / (2 * D)) * |h|) := by
          rw [abs_of_nonneg (le_max_right _ _)]
          apply max_le _ (by positivity)
          calc Θ (t + h) 0 * s + Θ (t + h) 1
              ≤ |Θ (t + h) 0| * |s| + |Θ (t + h) 1| := by
                rw [← abs_mul]; exact le_trans (le_abs_self _) (abs_add_le _ _)
            _ ≤ ((ε / (2 * D)) * |h|) * max |a| |b| + ((ε / (2 * D)) * |h|) := by
                gcongr; exact hsB s hsIcc
            _ = S * ((ε / (2 * D)) * |h|) := by ring
        have hr1 := hr_θ_bd s hsIcc
        have h2mr : 2 * |realization θ s - f s| * |θ 2| ≤ 2 * M_r * |θ 2| + 1 := by
          have : 2 * |realization θ s - f s| * |θ 2| ≤ 2 * M_r * |θ 2| := by gcongr
          linarith
        calc 2 * |realization θ s - f s| * |θ 2| * |max (Θ (t + h) 0 * s + Θ (t + h) 1) 0|
            ≤ (2 * M_r * |θ 2| + 1) * (S * ((ε / (2 * D)) * |h|)) :=
              mul_le_mul h2mr hm (abs_nonneg _) (by positivity)
          _ = (ε / (2 * (b - a + 1))) * |h| := by
              have hba1 : (b - a + 1) ≠ 0 := by linarith
              dsimp only [D]; field_simp
          _ ≤ (ε / (b - a + 1)) * |h| := by
              have hba1 : 0 < b - a + 1 := by linarith
              have hle : ε / (2 * (b - a + 1)) ≤ ε / (b - a + 1) := by
                rw [div_le_div_iff₀ (by positivity) hba1]; nlinarith
              gcongr
      have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
      calc |∫ s in a..b, _| ≤ (ε / (b - a + 1)) * |h| * (b - a) := this
        _ ≤ (ε / (b - a + 1)) * |h| * (b - a + 1) := by gcongr; linarith
        _ = ε * |h| := by
            have hba1 : (b - a + 1) ≠ 0 := by linarith
            field_simp

lemma hasDerivAt_risk_comp {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) {Θ : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hΘ : ∀ i : Fin 4, HasDerivAt (fun u => Θ u i) (-(grad a b f (Θ t) i)) t) :
    HasDerivAt (fun u => risk a b f (Θ u)) (-(∑ i : Fin 4, (grad a b f (Θ t) i) ^ 2)) t := by
  set θ := Θ t
  set g := grad a b f θ
  have hlin : HasDerivAt (fun u => ∑ i : Fin 4, g i * (Θ u i - θ i))
      (-(∑ i : Fin 4, (g i) ^ 2)) t := by
    have hsum : HasDerivAt (fun u => ∑ i : Fin 4, g i * (Θ u i - θ i))
        (∑ i : Fin 4, g i * (-(g i))) t := by
      have hterm : ∀ i : Fin 4, HasDerivAt (fun u => g i * (Θ u i - θ i)) (g i * (-(g i))) t :=
        fun i => ((hΘ i).sub_const (θ i)).const_mul (g i)
      simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
    convert hsum using 1
    simp only [Finset.sum_neg_distrib, mul_neg, sq]
  suffices hrem : HasDerivAt (fun u => risk a b f (Θ u) - risk a b f θ -
      ∑ i : Fin 4, g i * (Θ u i - θ i)) 0 t by
    have hfun : (fun u => risk a b f (Θ u)) =
        (fun x => (risk a b f (Θ x) - risk a b f θ - ∑ i : Fin 4, g i * (Θ x i - θ i)) +
          (∑ i : Fin 4, g i * (Θ x i - θ i)) + risk a b f θ) := by
      ext u; ring
    rw [hfun]
    exact ((hrem.fun_add hlin).add_const (risk a b f θ)).congr_deriv (by ring)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  set Mf' := max Mf 0
  set S := max |a| |b| + 1
  have hS_pos : 0 < S := by positivity
  have hsB : ∀ s ∈ Set.Icc a b, |s| ≤ max |a| |b| := fun s hs => by
    rw [abs_le]
    exact ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) hs.1,
           le_trans hs.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
  have hO_coord : ∀ i : Fin 4, ∀ᶠ h in 𝓝 (0 : ℝ), |Θ (t + h) i - θ i| ≤ (|g i| + 1) * |h| := by
    intro i
    have hd := hasDerivAt_iff_isLittleO_nhds_zero.mp (hΘ i)
    have h1 := (Asymptotics.isLittleO_iff.mp hd) zero_lt_one
    filter_upwards [h1] with h hh
    simp only [Real.norm_eq_abs, one_mul, smul_eq_mul] at hh
    have htri : |Θ (t + h) i - θ i| ≤ |Θ (t + h) i - θ i - h * -(g i)| + |h * -(g i)| := by
      simpa using abs_add_le (Θ (t + h) i - θ i - h * -(g i)) (h * -(g i))
    rw [abs_mul, abs_neg] at htri
    linarith
  set G_bd := ∑ i : Fin 4, (|g i| + 1)
  have hG_bd : 0 < G_bd := by
    have : (1 : ℝ) ≤ G_bd := by
      calc (1 : ℝ) ≤ |g 0| + 1 := by linarith [abs_nonneg (g 0)]
        _ ≤ ∑ i : Fin 4, (|g i| + 1) :=
            Finset.single_le_sum (f := fun i : Fin 4 => |g i| + 1)
              (fun i _ => by positivity) (Finset.mem_univ 0)
    linarith
  have hO_norm : ∀ᶠ h in 𝓝 (0 : ℝ), ‖Θ (t + h) - θ‖ ≤ G_bd * |h| := by
    have hall := Filter.eventually_all.mpr hO_coord
    filter_upwards [hall] with h hh
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    calc |Θ (t + h) i - θ i| ≤ (|g i| + 1) * |h| := hh i
      _ ≤ G_bd * |h| := by
          gcongr
          exact Finset.single_le_sum (f := fun j : Fin 4 => |g j| + 1)
            (fun j _ => by positivity) (Finset.mem_univ i)
  set M := ‖θ‖ + 1
  have hM : 0 ≤ M := by positivity
  set K_real := M * S + (M * max |a| |b| + M) + 1
  set M_r := M * (M * max |a| |b| + M) + M + Mf' + 1
  have hM_r : 0 < M_r := by positivity
  have hr_θ_bd : ∀ s ∈ Set.Icc a b, |realization θ s - f s| ≤ M_r := by
    intro s hs
    have hθM : ‖θ‖ ≤ M := by linarith
    have h0 := le_trans (abs_coord_le_norm θ 0) hθM
    have h1 := le_trans (abs_coord_le_norm θ 1) hθM
    have h2 := le_trans (abs_coord_le_norm θ 2) hθM
    have h3 := le_trans (abs_coord_le_norm θ 3) hθM
    have hfs : |f s| ≤ Mf' := le_trans (by simpa [Real.norm_eq_abs] using hMf s hs) (le_max_left _ _)
    have hmax_θ : |max (θ 0 * s + θ 1) 0| ≤ M * max |a| |b| + M := by
      rw [abs_of_nonneg (le_max_right _ _)]
      apply max_le _ (by positivity)
      calc θ 0 * s + θ 1 ≤ |θ 0| * |s| + |θ 1| := by
            rw [← abs_mul]; exact le_trans (le_abs_self _) (abs_add_le _ _)
        _ ≤ M * max |a| |b| + M := by gcongr; exact hsB s hs
    unfold realization
    calc |θ 2 * max (θ 0 * s + θ 1) 0 + θ 3 - f s|
        ≤ |θ 2| * |max (θ 0 * s + θ 1) 0| + |θ 3| + |f s| := by
          rw [← abs_mul]; linarith [abs_sub (θ 2 * max (θ 0 * s + θ 1) 0 + θ 3) (f s),
            abs_add_le (θ 2 * max (θ 0 * s + θ 1) 0) (θ 3)]
      _ ≤ M * (M * max |a| |b| + M) + M + Mf' := by gcongr
      _ ≤ M_r := by linarith
  have hΔ_small := risk_delta_littleO hab hfc hΘ hM_r hG_bd hr_θ_bd hO_norm (half_pos hε)
  set C_quad := (b - a + 1) * (K_real ^ 2 + 2 * M_r * S) * G_bd ^ 2
  have hC_quad_nn : 0 ≤ C_quad := by
    have : 0 ≤ b - a + 1 := by linarith
    positivity
  have hsmall_quad : ∀ᶠ h in 𝓝 (0 : ℝ), C_quad * |h| ≤ ε / 2 ∧ G_bd * |h| ≤ 1 := by
    have hr : 0 < min ((ε / 2) / (C_quad + 1)) (1 / G_bd) :=
      lt_min (by positivity) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    constructor
    · have hlt := lt_of_lt_of_le hh (min_le_left _ _)
      calc C_quad * |h| ≤ (C_quad + 1) * ((ε / 2) / (C_quad + 1)) := by gcongr; linarith
        _ = ε / 2 := by field_simp
    · have hlt := lt_of_lt_of_le hh (min_le_right _ _)
      calc G_bd * |h| ≤ G_bd * (1 / G_bd) := by gcongr
        _ = 1 := by field_simp
  filter_upwards [hO_norm, hΔ_small, hsmall_quad] with h hhO hhΔ ⟨hhQ, hh1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  set θ' := Θ (t + h)
  have hθ'M : ‖θ'‖ ≤ M := by
    have : ‖θ'‖ ≤ ‖θ' - θ‖ + ‖θ‖ := by simpa using norm_add_le (θ' - θ) θ
    linarith
  have hθM : ‖θ‖ ≤ M := by linarith
  have hint_r' : IntervalIntegrable (fun s => (realization θ' s - f s) ^ 2) volume a b :=
    (((realization_continuous θ').continuousOn.sub hfc).pow 2).intervalIntegrable_of_Icc hab
  have hint_r : IntervalIntegrable (fun s => (realization θ s - f s) ^ 2) volume a b :=
    (((realization_continuous θ).continuousOn.sub hfc).pow 2).intervalIntegrable_of_Icc hab
  have hint_res : IntervalIntegrable (fun s => realization θ s - f s) volume a b :=
    ((realization_continuous θ).continuousOn.sub hfc).intervalIntegrable_of_Icc hab
  have hint_s : IntervalIntegrable (fun s => (realization θ s - f s) * s) volume a b :=
    (((realization_continuous θ).continuousOn.sub hfc).mul continuousOn_id).intervalIntegrable_of_Icc hab
  have hint_max : IntervalIntegrable (fun s => (realization θ s - f s) * max (θ 0 * s + θ 1) 0) volume a b :=
    (((realization_continuous θ).continuousOn.sub hfc).mul (by fun_prop)).intervalIntegrable_of_Icc hab
  have hdot : ∑ i : Fin 4, g i * (θ' i - θ i) =
      ∫ s in a..b, 2 * (realization θ s - f s) *
        ((θ' 3 - θ 3) + (θ' 2 - θ 2) * max (θ 0 * s + θ 1) 0 +
         θ 2 * (if 0 < θ 0 * s + θ 1 then (θ' 0 - θ 0) * s + (θ' 1 - θ 1) else 0)) := by
    rw [Fin.sum_univ_four]
    simp only [g, grad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have i0 := (intervalIntegrable_mul_ind hab hint_s (θ 0) (θ 1)).const_mul (2 * θ 2 * (θ' 0 - θ 0))
    have i1 := (intervalIntegrable_mul_ind hab hint_res (θ 0) (θ 1)).const_mul (2 * θ 2 * (θ' 1 - θ 1))
    have i2 := hint_max.const_mul (2 * (θ' 2 - θ 2))
    have i3 := hint_res.const_mul (2 * (θ' 3 - θ 3))
    have eq0 : 2 * θ 2 * (∫ s in a..b, (realization θ s - f s) * s *
        (if 0 < θ 0 * s + θ 1 then 1 else 0)) * (θ' 0 - θ 0) =
        ∫ s in a..b, (2 * θ 2 * (θ' 0 - θ 0)) * ((realization θ s - f s) * s *
          (if 0 < θ 0 * s + θ 1 then 1 else 0)) := by
      rw [intervalIntegral.integral_const_mul]; ring
    have eq1 : 2 * θ 2 * (∫ s in a..b, (realization θ s - f s) *
        (if 0 < θ 0 * s + θ 1 then 1 else 0)) * (θ' 1 - θ 1) =
        ∫ s in a..b, (2 * θ 2 * (θ' 1 - θ 1)) * ((realization θ s - f s) *
          (if 0 < θ 0 * s + θ 1 then 1 else 0)) := by
      rw [intervalIntegral.integral_const_mul]; ring
    have eq2 : 2 * (∫ s in a..b, (realization θ s - f s) * max (θ 0 * s + θ 1) 0) * (θ' 2 - θ 2) =
        ∫ s in a..b, (2 * (θ' 2 - θ 2)) * ((realization θ s - f s) * max (θ 0 * s + θ 1) 0) := by
      rw [intervalIntegral.integral_const_mul]; ring
    have eq3 : 2 * (∫ s in a..b, (realization θ s - f s)) * (θ' 3 - θ 3) =
        ∫ s in a..b, (2 * (θ' 3 - θ 3)) * (realization θ s - f s) := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [eq0, eq1, eq2, eq3, ← intervalIntegral.integral_add i0 i1,
        ← intervalIntegral.integral_add (i0.add i1) i2,
        ← intervalIntegral.integral_add ((i0.add i1).add i2) i3]
    apply intervalIntegral.integral_congr
    intro s _; dsimp only
    by_cases hs : 0 < θ 0 * s + θ 1 <;> simp [hs] <;> ring
  have hint_quad : IntervalIntegrable (fun s =>
      (realization θ' s - realization θ s) ^ 2 +
      2 * (realization θ s - f s) * (θ' 2 - θ 2) *
        (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0)) volume a b := by
    have hq1 : ContinuousOn (fun s => (realization θ' s - realization θ s) ^ 2) (Set.Icc a b) :=
      (((realization_continuous θ').sub (realization_continuous θ)).pow 2).continuousOn
    have hq2 : ContinuousOn (fun s => 2 * (realization θ s - f s) * (θ' 2 - θ 2) *
        (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0)) (Set.Icc a b) :=
      ((((realization_continuous θ).continuousOn.sub hfc).const_mul 2).mul continuousOn_const).mul
        (by fun_prop)
    exact (hq1.add hq2).intervalIntegrable_of_Icc hab
  have hint_Δ : IntervalIntegrable (fun s => 2 * (realization θ s - f s) * θ 2 *
      (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0 -
        (if 0 < θ 0 * s + θ 1 then (θ' 0 - θ 0) * s + (θ' 1 - θ 1) else 0))) volume a b := by
    have h1 : IntervalIntegrable (fun s => 2 * (realization θ s - f s) * θ 2 *
        (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0)) volume a b :=
      ((((realization_continuous θ).continuousOn.sub hfc).const_mul 2).mul continuousOn_const |>.mul
        (by fun_prop)).intervalIntegrable_of_Icc hab
    have h2 : IntervalIntegrable (fun s => 2 * (realization θ s - f s) * θ 2 *
        ((θ' 0 - θ 0) * s + (θ' 1 - θ 1)) * (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0)) volume a b :=
      intervalIntegrable_mul_ind hab
        ((((((realization_continuous θ).continuousOn.sub hfc).const_mul 2).mul continuousOn_const).mul
          (by fun_prop)).intervalIntegrable_of_Icc hab) (θ 0) (θ 1)
    exact (h1.sub h2).congr fun s _ => by
      by_cases hs : 0 < θ 0 * s + θ 1
      · simp [hs]; ring
      · simp [hs]
  have hdecomp : risk a b f θ' - risk a b f θ - ∑ i : Fin 4, g i * (θ' i - θ i) =
      (∫ s in a..b, ((realization θ' s - realization θ s) ^ 2 +
        2 * (realization θ s - f s) * (θ' 2 - θ 2) *
          (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0))) +
      (∫ s in a..b, 2 * (realization θ s - f s) * θ 2 *
        (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0 -
          (if 0 < θ 0 * s + θ 1 then (θ' 0 - θ 0) * s + (θ' 1 - θ 1) else 0))) := by
    unfold risk
    rw [hdot, ← intervalIntegral.integral_sub hint_r' hint_r,
        ← intervalIntegral.integral_add hint_quad hint_Δ]
    have hint_lin : IntervalIntegrable (fun s => 2 * (realization θ s - f s) *
        ((θ' 3 - θ 3) + (θ' 2 - θ 2) * max (θ 0 * s + θ 1) 0 +
         θ 2 * (if 0 < θ 0 * s + θ 1 then (θ' 0 - θ 0) * s + (θ' 1 - θ 1) else 0))) volume a b := by
      have ha1 := hint_res.const_mul (2 * (θ' 3 - θ 3))
      have ha2 := hint_max.const_mul (2 * (θ' 2 - θ 2))
      have ha3 := intervalIntegrable_mul_ind hab
        ((((((realization_continuous θ).continuousOn.sub hfc).const_mul 2).mul
          (continuousOn_const (c := θ 2))).mul
          (((continuousOn_const (c := θ' 0 - θ 0)).mul continuousOn_id).add
            (continuousOn_const (c := θ' 1 - θ 1)))).intervalIntegrable_of_Icc hab)
          (θ 0) (θ 1)
      exact ((ha1.add ha2).add ha3).congr fun s _ => by
        by_cases hs : 0 < θ 0 * s + θ 1 <;> simp [hs] <;> ring
    rw [← intervalIntegral.integral_sub (hint_r'.sub hint_r) hint_lin]
    apply intervalIntegral.integral_congr
    intro s _; dsimp only; unfold realization
    by_cases hs : 0 < θ 0 * s + θ 1 <;> simp [hs] <;> ring
  have hquad_le : |∫ s in a..b, ((realization θ' s - realization θ s) ^ 2 +
      2 * (realization θ s - f s) * (θ' 2 - θ 2) *
        (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0))| ≤ (ε / 2) * |h| := by
    have hbd : ∀ s ∈ uIoc a b,
        ‖(realization θ' s - realization θ s) ^ 2 +
          2 * (realization θ s - f s) * (θ' 2 - θ 2) *
            (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0)‖ ≤
        (K_real ^ 2 + 2 * M_r * S) * (G_bd * |h|) ^ 2 := by
      intro s hs
      rw [uIoc_of_le hab] at hs
      have hsIcc : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2⟩
      rw [Real.norm_eq_abs]
      have hd1 := abs_realization_sub_le hM hθM hθ'M hsIcc
      have hdm : |max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0| ≤ S * ‖θ' - θ‖ := by
        calc |max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0|
            ≤ |(θ' 0 - θ 0) * s + (θ' 1 - θ 1)| := by
              simpa [sub_mul, add_sub_add_comm] using abs_max_zero_sub_le (θ' 0 * s + θ' 1) (θ 0 * s + θ 1)
          _ ≤ |θ' 0 - θ 0| * |s| + |θ' 1 - θ 1| := by rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ ‖θ' - θ‖ * max |a| |b| + ‖θ' - θ‖ := by
              gcongr
              · exact abs_coord_le_norm (θ' - θ) 0
              · exact hsB s hsIcc
              · exact abs_coord_le_norm (θ' - θ) 1
          _ = S * ‖θ' - θ‖ := by ring
      have hKnn : 0 ≤ K_real := by positivity
      calc |(realization θ' s - realization θ s) ^ 2 +
            2 * (realization θ s - f s) * (θ' 2 - θ 2) *
              (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0)|
          ≤ |(realization θ' s - realization θ s) ^ 2| +
            |2 * (realization θ s - f s) * (θ' 2 - θ 2) *
              (max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0)| := abs_add_le _ _
        _ = |realization θ' s - realization θ s| ^ 2 +
            2 * |realization θ s - f s| * |θ' 2 - θ 2| *
              |max (θ' 0 * s + θ' 1) 0 - max (θ 0 * s + θ 1) 0| := by
            simp only [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (K_real * ‖θ' - θ‖) ^ 2 + 2 * M_r * ‖θ' - θ‖ * (S * ‖θ' - θ‖) := by
            gcongr
            · exact hr_θ_bd s hsIcc
            · exact abs_coord_le_norm (θ' - θ) 2
        _ = (K_real ^ 2 + 2 * M_r * S) * ‖θ' - θ‖ ^ 2 := by ring
        _ ≤ (K_real ^ 2 + 2 * M_r * S) * (G_bd * |h|) ^ 2 := by gcongr
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b - a)] at this
    calc |∫ s in a..b, _| ≤ (K_real ^ 2 + 2 * M_r * S) * (G_bd * |h|) ^ 2 * (b - a) := this
      _ ≤ (K_real ^ 2 + 2 * M_r * S) * (G_bd * |h|) ^ 2 * (b - a + 1) := by gcongr; linarith
      _ = C_quad * |h| * |h| := by dsimp only [C_quad]; ring
      _ ≤ (ε / 2) * |h| := by gcongr
  have hbase : risk a b f (Θ t) - risk a b f θ - ∑ i : Fin 4, g i * (Θ t i - θ i) = 0 := by
    simp [θ]
  simp only [smul_eq_mul, mul_zero, sub_zero, hbase]
  rw [hdecomp]
  calc |(_ : ℝ) + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ (ε / 2) * |h| + (ε / 2) * |h| := add_le_add hquad_le hhΔ
    _ = ε * |h| := by ring

lemma intervalIntegrable_coord {g : ℝ → Fin 4 → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (i : Fin 4) :
    IntervalIntegrable (fun u => g u i) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hg ⊢
  exact hg.norm.mono' ((continuous_apply i).comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (g u) i)

lemma coord_integral_eq {a b : ℝ} {f : ℝ → ℝ} {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    (i : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    Θ t i = Θ 0 i - ∫ u in (0 : ℝ)..t, grad a b f (Θ u) i := by
  have h1 := congr_fun (hEq t ht) i
  rw [Pi.sub_apply] at h1
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).intervalIntegral_comp_comm
    (hInt t ht)
  exact h1.trans (by congr 1; exact hproj.symm)

lemma absolutelyContinuousOnInterval_const (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  exact ⟨1, zero_lt_one, fun _ _ _ => by simp [hε]⟩

lemma traj_coord_ac {a b : ℝ} {f : ℝ → ℝ} {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    (i : Fin 4) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t => Θ t i) 0 T := by
  have hi := intervalIntegrable_coord hT (hInt T hT) i
  have hac_int := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0)
    (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩)
  have hac := (absolutelyContinuousOnInterval_const (Θ 0 i) 0 T).sub hac_int
  rw [absolutelyContinuousOnInterval_iff] at hac ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hac ε hε
  refine ⟨δ, hδ, fun p hp hlen => ?_⟩
  have heq : ∑ j ∈ Finset.range p.1, dist (Θ (p.2 j).1 i) (Θ (p.2 j).2 i) =
      ∑ j ∈ Finset.range p.1,
        dist (((fun _ : ℝ => Θ 0 i) - fun x => ∫ u in (0 : ℝ)..x, grad a b f (Θ u) i) (p.2 j).1)
             (((fun _ : ℝ => Θ 0 i) - fun x => ∫ u in (0 : ℝ)..x, grad a b f (Θ u) i) (p.2 j).2) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h1 := (hp.1 j hj).1; have h2 := (hp.1 j hj).2
    rw [uIcc_of_le hT] at h1 h2
    simp only [Pi.sub_apply]
    rw [coord_integral_eq hInt hEq i h1.1, coord_integral_eq hInt hEq i h2.1]
  rw [heq]
  exact h p hp hlen

lemma traj_continuousOn {a b : ℝ} {f : ℝ → ℝ} {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn Θ (Set.Icc 0 T) := by
  rw [continuousOn_pi]
  intro i
  simpa [uIcc_of_le hT] using (traj_coord_ac hInt hEq i hT).continuousOn

lemma traj_ae_hasDerivAt {a b : ℝ} {f : ℝ → ℝ} {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t : ℝ, t ∈ Set.Ioo 0 T → ∀ i : Fin 4, HasDerivAt (fun u => Θ u i) (-(grad a b f (Θ t) i)) t := by
  have hcoord : ∀ i : Fin 4, ∀ᵐ t : ℝ, t ∈ Set.Ioo 0 T →
      HasDerivAt (fun u => Θ u i) (-(grad a b f (Θ t) i)) t := by
    intro i
    have hi := intervalIntegrable_coord hT (hInt T hT) i
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht htIoo
    have htIcc : t ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨htIoo.1.le, htIoo.2.le⟩
    have h0Icc : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
    have hd := (hasDerivAt_const t (Θ 0 i)).sub (ht htIcc 0 h0Icc)
    have h0sub : (0 : ℝ) - grad a b f (Θ t) i = -(grad a b f (Θ t) i) := zero_sub _
    rw [h0sub] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds htIoo] with u hu
    exact coord_integral_eq hInt hEq i hu.1.le
  filter_upwards [ae_all_iff.mpr hcoord] with t ht htIoo i
  exact ht i htIoo

lemma balancedness {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    {T : ℝ} (hT : 0 ≤ T) :
    (Θ T 0) ^ 2 + (Θ T 1) ^ 2 - (Θ T 2) ^ 2 = (Θ 0 0) ^ 2 + (Θ 0 1) ^ 2 - (Θ 0 2) ^ 2 := by
  have hac0 := traj_coord_ac hInt hEq 0 hT
  have hac1 := traj_coord_ac hInt hEq 1 hT
  have hac2 := traj_coord_ac hInt hEq 2 hT
  have hacB : AbsolutelyContinuousOnInterval (fun t => (Θ t 0) ^ 2 + (Θ t 1) ^ 2 - (Θ t 2) ^ 2) 0 T := by
    have h01 := (hac0.mul hac0).add (hac1.mul hac1)
    have h012 := h01.sub (hac2.mul hac2)
    have heq_fn : (fun t => (Θ t 0) ^ 2 + (Θ t 1) ^ 2 - (Θ t 2) ^ 2) =
        (((fun t => Θ t 0) * (fun t => Θ t 0) + (fun t => Θ t 1) * (fun t => Θ t 1)) -
          (fun t => Θ t 2) * (fun t => Θ t 2)) := by
      ext t; simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, sq]
    rw [heq_fn]; exact h012
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hneT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  have hae : ∀ᵐ t : ℝ, t ∈ uIcc 0 T →
      HasDerivAt (fun u => (Θ u 0) ^ 2 + (Θ u 1) ^ 2 - (Θ u 2) ^ 2) 0 t := by
    filter_upwards [traj_ae_hasDerivAt hInt hEq hT, hne0, hneT] with t ht h0 hT' htIcc
    rw [uIcc_of_le hT] at htIcc
    have htIoo : t ∈ Set.Ioo 0 T := ⟨lt_of_le_of_ne htIcc.1 (Ne.symm h0), lt_of_le_of_ne htIcc.2 hT'⟩
    have d0 := (ht htIoo 0).fun_mul (ht htIoo 0)
    have d1 := (ht htIoo 1).fun_mul (ht htIoo 1)
    have d2 := (ht htIoo 2).fun_mul (ht htIoo 2)
    have dB := (d0.fun_add d1).fun_sub d2
    have hfun : (fun u => (Θ u 0) ^ 2 + (Θ u 1) ^ 2 - (Θ u 2) ^ 2) =
        (fun u => Θ u 0 * Θ u 0 + Θ u 1 * Θ u 1 - Θ u 2 * Θ u 2) := by
      ext u; ring
    rw [hfun]
    exact dB.congr_deriv (by have hbal := grad_balanced a b hab hfc (Θ t); linarith)
  obtain ⟨C, hC⟩ := hacB.const_of_ae_hasDerivAt_zero hae
  have hT_mem : T ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨hT, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  rw [hC T hT_mem, hC 0 h0_mem]

lemma risk_comp_ac {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t => risk a b f (Θ t)) 0 T := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (traj_continuousOn hInt hEq hT)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨K, hK_nn, hK⟩ := risk_lipschitz_ball hab hM hfc
  have hac : ∀ i : Fin 4, AbsolutelyContinuousOnInterval (fun t => Θ t i) 0 T :=
    fun i => traj_coord_ac hInt hEq i hT
  simp_rw [absolutelyContinuousOnInterval_iff] at hac ⊢
  intro ε hε
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  have hδ : ∀ i : Fin 4, ∃ δ > 0, ∀ p : ℕ × (ℕ → ℝ × ℝ), p ∈ AbsolutelyContinuousOnInterval.disjWithin 0 T →
      (∑ j ∈ Finset.range p.1, dist (p.2 j).1 (p.2 j).2) < δ →
      (∑ j ∈ Finset.range p.1, dist (Θ (p.2 j).1 i) (Θ (p.2 j).2 i)) < ε / (4 * (K + 1)) :=
    fun i => hac i (ε / (4 * (K + 1))) (by positivity)
  choose δ hδpos hδspec using hδ
  set δmin := min (min (δ 0) (δ 1)) (min (δ 2) (δ 3))
  have hδmin_pos : 0 < δmin := lt_min (lt_min (hδpos 0) (hδpos 1)) (lt_min (hδpos 2) (hδpos 3))
  refine ⟨δmin, hδmin_pos, fun p hp hlen => ?_⟩
  have hsum_i : ∀ i : Fin 4, ∑ j ∈ Finset.range p.1, dist (Θ (p.2 j).1 i) (Θ (p.2 j).2 i) <
      ε / (4 * (K + 1)) := by
    intro i
    apply hδspec i p hp
    apply lt_of_lt_of_le hlen
    fin_cases i
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hpt : ∀ j ∈ Finset.range p.1,
      dist (risk a b f (Θ (p.2 j).1)) (risk a b f (Θ (p.2 j).2)) ≤
        K * ∑ i : Fin 4, dist (Θ (p.2 j).1 i) (Θ (p.2 j).2 i) := by
    intro j hj
    have hmem1 : (p.2 j).1 ∈ Set.Icc 0 T := by
      rw [← uIcc_of_le hT]; exact (hp.1 j hj).1
    have hmem2 : (p.2 j).2 ∈ Set.Icc 0 T := by
      rw [← uIcc_of_le hT]; exact (hp.1 j hj).2
    have hb1 : ‖Θ (p.2 j).1‖ ≤ M := le_trans (hM0 _ hmem1) (le_max_left _ _)
    have hb2 : ‖Θ (p.2 j).2‖ ≤ M := le_trans (hM0 _ hmem2) (le_max_left _ _)
    rw [Real.dist_eq]
    refine le_trans (hK _ _ hb1 hb2) ?_
    gcongr
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)]
    intro i
    have : ‖(Θ (p.2 j).1 - Θ (p.2 j).2) i‖ = dist (Θ (p.2 j).1 i) (Θ (p.2 j).2 i) := by
      rw [Pi.sub_apply, Real.norm_eq_abs, Real.dist_eq]
    rw [this]
    exact Finset.single_le_sum (f := fun k : Fin 4 => dist (Θ (p.2 j).1 k) (Θ (p.2 j).2 k))
      (fun _ _ => dist_nonneg) (Finset.mem_univ i)
  calc ∑ j ∈ Finset.range p.1, dist (risk a b f (Θ (p.2 j).1)) (risk a b f (Θ (p.2 j).2))
      ≤ ∑ j ∈ Finset.range p.1, (K * ∑ i : Fin 4, dist (Θ (p.2 j).1 i) (Θ (p.2 j).2 i)) :=
        Finset.sum_le_sum hpt
    _ = K * ∑ i : Fin 4, ∑ j ∈ Finset.range p.1, dist (Θ (p.2 j).1 i) (Θ (p.2 j).2 i) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (K + 1) * ∑ i : Fin 4, ∑ j ∈ Finset.range p.1, dist (Θ (p.2 j).1 i) (Θ (p.2 j).2 i) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg)
    _ < (K + 1) * (4 * (ε / (4 * (K + 1)))) := by
        gcongr
        have h4 : ∑ _ : Fin 4, (ε / (4 * (K + 1))) = 4 * (ε / (4 * (K + 1))) := by simp
        rw [← h4]
        exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hsum_i i)
    _ = ε := by field_simp

lemma energy_descent {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    {T : ℝ} (hT : 0 ≤ T) :
    risk a b f (Θ T) ≤ risk a b f (Θ 0) := by
  have hac := risk_comp_ac hab hfc hInt hEq hT
  have hftc := hac.integral_deriv_eq_sub
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hneT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  have hnonpos : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), deriv (fun u => risk a b f (Θ u)) t ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [traj_ae_hasDerivAt hInt hEq hT, hne0, hneT] with t ht h0 hT' htIcc
    have htIoo : t ∈ Set.Ioo 0 T := ⟨lt_of_le_of_ne htIcc.1 (Ne.symm h0), lt_of_le_of_ne htIcc.2 hT'⟩
    have hd := hasDerivAt_risk_comp hab hfc (ht htIoo)
    rw [hd.deriv]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hint_nonpos : ∫ t in (0 : ℝ)..T, deriv (fun u => risk a b f (Θ u)) t ≤ 0 := by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, -(deriv (fun u => risk a b f (Θ u)) t) := by
      apply intervalIntegral.integral_nonneg_of_ae_restrict hT
      filter_upwards [hnonpos] with t ht
      change (0 : ℝ) ≤ -(deriv (fun u => risk a b f (Θ u)) t)
      linarith
    rw [intervalIntegral.integral_neg] at hnn
    linarith
  linarith

lemma traj_hasDerivAt_of_R2_pos {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    {u τ : ℝ} (hu : 0 ≤ u) (huτ : u < τ)
    (hpos : ∀ t ∈ Set.Icc u τ, 0 < R2 (Θ t)) :
    ∀ t ∈ Set.Ioo u τ, ∀ i : Fin 4, HasDerivAt (fun x => Θ x i) (-(grad a b f (Θ t) i)) t := by
  have hT : 0 ≤ τ := by linarith
  have hcont_on : ContinuousOn (fun x => grad a b f (Θ x)) (Set.Ioo u τ) := by
    refine (continuousOn_grad hab hfc).comp
      ((traj_continuousOn hInt hEq hT).mono fun x hx => ⟨by linarith [hx.1], hx.2.le⟩) ?_
    intro x hx
    exact hpos x ⟨hx.1.le, hx.2.le⟩
  intro t ht i
  have hi := intervalIntegrable_coord hT (hInt τ hT) i
  have hcont_on_i : ContinuousOn (fun x => grad a b f (Θ x) i) (Set.Ioo u τ) :=
    (continuous_apply i).continuousOn.comp hcont_on (mapsTo_univ _ _)
  have hcont_g : ContinuousAt (fun x => grad a b f (Θ x) i) t :=
    hcont_on_i.continuousAt (isOpen_Ioo.mem_nhds ht)
  have hd_int : HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, grad a b f (Θ y) i) (grad a b f (Θ t) i) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hi.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ⟨by linarith [ht.1], ht.2.le⟩)))
      (hcont_on_i.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      hcont_g
  have hd := (hasDerivAt_const t (Θ 0 i)).sub hd_int
  rw [zero_sub] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
  exact coord_integral_eq hInt hEq i (by linarith [hx.1])

/-! ### Section 3: Affine integral lower bound & interior breakpoint bound -/

lemma integral_affine_sq (α β p q : ℝ) :
    ∫ s in p..q, (α * s + β) ^ 2 =
      α ^ 2 * (q ^ 3 - p ^ 3) / 3 + α * β * (q ^ 2 - p ^ 2) + β ^ 2 * (q - p) := by
  have h1 : ∀ s : ℝ, (α * s + β) ^ 2 = α ^ 2 * s ^ 2 + (2 * α * β) * s + β ^ 2 := fun s => by ring
  simp_rw [h1]
  have i1 : IntervalIntegrable (fun s : ℝ => α ^ 2 * s ^ 2) volume p q :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun s : ℝ => (2 * α * β) * s) volume p q :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun _ : ℝ => β ^ 2) volume p q :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

lemma integral_affine_sq_ge (α β p q : ℝ) (hpq : p ≤ q) :
    α ^ 2 * (q - p) ^ 3 / 12 ≤ ∫ s in p..q, (α * s + β) ^ 2 := by
  rw [integral_affine_sq]
  have hsq : α ^ 2 * (q ^ 3 - p ^ 3) / 3 + α * β * (q ^ 2 - p ^ 2) + β ^ 2 * (q - p) -
      α ^ 2 * (q - p) ^ 3 / 12 = (q - p) * (α * (p + q) / 2 + β) ^ 2 := by ring
  have hnn : 0 ≤ (q - p) * (α * (p + q) / 2 + β) ^ 2 := by
    have : 0 ≤ q - p := by linarith
    positivity
  linarith

lemma vw_active_bound {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (θ : Fin 4 → ℝ) {p q : ℝ}
    (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b)
    (hact : ∀ s ∈ Set.Ioo p q, 0 < θ 0 * s + θ 1) :
    (θ 2 * θ 0) ^ 2 * (q - p) ^ 3 / 12 ≤
      2 * risk a b f θ + 2 * ∫ s in a..b, (f s) ^ 2 := by
  have hint_N : IntervalIntegrable (fun s => (realization θ s) ^ 2) volume a b :=
    ((realization_continuous θ).pow 2).intervalIntegrable _ _
  have hint_r : IntervalIntegrable (fun s => (realization θ s - f s) ^ 2) volume a b :=
    (((realization_continuous θ).continuousOn.sub hfc).pow 2).intervalIntegrable_of_Icc hab
  have hint_f : IntervalIntegrable (fun s => (f s) ^ 2) volume a b :=
    (hfc.pow 2).intervalIntegrable_of_Icc hab
  have hsub1 : ∫ s in p..q, (θ 2 * θ 0 * s + (θ 2 * θ 1 + θ 3)) ^ 2 =
      ∫ s in p..q, (realization θ s) ^ 2 := by
    apply intervalIntegral.integral_congr_ae
    have hnp : ∀ᵐ s : ℝ, s ≠ p := by simp [ae_iff, measure_singleton]
    have hnq : ∀ᵐ s : ℝ, s ≠ q := by simp [ae_iff, measure_singleton]
    filter_upwards [hnp, hnq] with s _ hsq hs
    rw [uIoc_of_le hpq] at hs
    have hsIoo : s ∈ Set.Ioo p q := ⟨hs.1, lt_of_le_of_ne hs.2 hsq⟩
    have hpos := hact s hsIoo
    unfold realization
    rw [max_eq_left hpos.le]
    ring
  have hmem_p : p ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨hap, le_trans hpq hqb⟩
  have hmem_q : q ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨le_trans hap hpq, hqb⟩
  have hsub2 : ∫ s in p..q, (realization θ s) ^ 2 ≤ ∫ s in a..b, (realization θ s) ^ 2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_N.mono_set (uIcc_subset_uIcc_left hmem_p))
      (hint_N.mono_set (uIcc_subset_uIcc_right hmem_p))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_N.mono_set (uIcc_subset_uIcc hmem_p hmem_q))
      (hint_N.mono_set (uIcc_subset_uIcc_right hmem_q))
    have ha_nn : 0 ≤ ∫ s in a..p, (realization θ s) ^ 2 :=
      intervalIntegral.integral_nonneg hap (fun _ _ => sq_nonneg _)
    have hb_nn : 0 ≤ ∫ s in q..b, (realization θ s) ^ 2 :=
      intervalIntegral.integral_nonneg hqb (fun _ _ => sq_nonneg _)
    linarith
  have hsub3 : ∫ s in a..b, (realization θ s) ^ 2 ≤
      2 * risk a b f θ + 2 * ∫ s in a..b, (f s) ^ 2 := by
    unfold risk
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hint_r.const_mul 2) (hint_f.const_mul 2)]
    apply intervalIntegral.integral_mono_on hab hint_N ((hint_r.const_mul 2).add (hint_f.const_mul 2))
    intro s _
    nlinarith [sq_nonneg (realization θ s - 2 * f s)]
  calc (θ 2 * θ 0) ^ 2 * (q - p) ^ 3 / 12
      ≤ ∫ s in p..q, (θ 2 * θ 0 * s + (θ 2 * θ 1 + θ 3)) ^ 2 :=
        integral_affine_sq_ge (θ 2 * θ 0) (θ 2 * θ 1 + θ 3) p q hpq
    _ = ∫ s in p..q, (realization θ s) ^ 2 := hsub1
    _ ≤ ∫ s in a..b, (realization θ s) ^ 2 := hsub2
    _ ≤ 2 * risk a b f θ + 2 * ∫ s in a..b, (f s) ^ 2 := hsub3

lemma activeLen_interior_vw_bound {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (θ : Fin 4 → ℝ)
    (hge : ε ≤ activeLen a b θ) (hlt : activeLen a b θ < b - a) :
    θ 0 ≠ 0 ∧ -(θ 1) / θ 0 ∈ Set.Ioo a b ∧
    (θ 2 * θ 0) ^ 2 * ε ^ 3 / 12 ≤ 2 * risk a b f θ + 2 * ∫ s in a..b, (f s) ^ 2 := by
  unfold activeLen at hge hlt
  split_ifs at hge hlt with hw hwn hb1
  · set q := -(θ 1) / θ 0
    have hqa : a < q := by
      by_contra h; push Not at h
      have h1 : min b q = q := min_eq_right (le_trans h hab.le)
      have h2 : max a (min b q) = a := by rw [h1, max_eq_left h]
      linarith
    have hqb : q < b := by
      by_contra h; push Not at h
      have h1 : min b q = b := min_eq_left h
      have h2 : max a (min b q) = b := by rw [h1, max_eq_right hab.le]
      linarith
    have hmax : max a (min b q) = q := by rw [min_eq_right hqb.le, max_eq_right hqa.le]
    rw [hmax] at hge
    refine ⟨ne_of_gt hw, ⟨hqa, hqb⟩, ?_⟩
    have hact : ∀ s ∈ Set.Ioo q b, 0 < θ 0 * s + θ 1 := fun s hs => by
      have : -θ 1 < θ 0 * s := (div_lt_iff₀' hw).mp hs.1
      linarith
    have hbd := vw_active_bound hab.le hfc θ hqa.le hqb.le le_rfl hact
    have hpow : ε ^ 3 ≤ (b - q) ^ 3 := pow_le_pow_left₀ hε.le hge 3
    have h1 : (θ 2 * θ 0) ^ 2 * ε ^ 3 / 12 ≤ (θ 2 * θ 0) ^ 2 * (b - q) ^ 3 / 12 := by gcongr
    exact le_trans h1 hbd
  · set q := -(θ 1) / θ 0
    have hqa : a < q := by
      by_contra h; push Not at h
      have h1 : min b q = q := min_eq_right (le_trans h hab.le)
      have h2 : max a (min b q) = a := by rw [h1, max_eq_left h]
      linarith
    have hqb : q < b := by
      by_contra h; push Not at h
      have h1 : min b q = b := min_eq_left h
      have h2 : max a (min b q) = b := by rw [h1, max_eq_right hab.le]
      linarith
    have hmax : max a (min b q) = q := by rw [min_eq_right hqb.le, max_eq_right hqa.le]
    rw [hmax] at hge
    refine ⟨ne_of_lt hwn, ⟨hqa, hqb⟩, ?_⟩
    have hact : ∀ s ∈ Set.Ioo a q, 0 < θ 0 * s + θ 1 := fun s hs => by
      have hnw : 0 < -θ 0 := by linarith
      have hrew : q = θ 1 / (-θ 0) := by dsimp only [q]; rw [← neg_div_neg_eq, neg_neg]
      have : s < θ 1 / (-θ 0) := hrew ▸ hs.2
      have : (-θ 0) * s < θ 1 := (lt_div_iff₀' hnw).mp this
      linarith
    have hbd := vw_active_bound hab.le hfc θ le_rfl hqa.le hqb.le hact
    have hpow : ε ^ 3 ≤ (q - a) ^ 3 := pow_le_pow_left₀ hε.le hge 3
    have h1 : (θ 2 * θ 0) ^ 2 * ε ^ 3 / 12 ≤ (θ 2 * θ 0) ^ 2 * (q - a) ^ 3 / 12 := by gcongr
    exact le_trans h1 hbd
  · linarith
  · linarith

/-! ### Section 4: Fully Active Regime via PL Inequality -/

lemma activeLen_eq_full_iff {a b : ℝ} (hab : a < b) {θ : Fin 4 → ℝ} (hR2 : 0 < R2 θ) :
    activeLen a b θ = b - a ↔ ∀ s ∈ Set.Ioo a b, 0 < θ 0 * s + θ 1 := by
  unfold activeLen
  split_ifs with hw hwn hb1
  · constructor
    · intro heq s hs
      have hmax : max a (min b (-θ 1 / θ 0)) = a := by linarith
      have hmin_le : min b (-θ 1 / θ 0) ≤ a := le_trans (le_max_right _ _) hmax.le
      have hqle : -θ 1 / θ 0 ≤ a := by
        rcases min_cases b (-θ 1 / θ 0) with ⟨h1, _⟩ | ⟨h1, _⟩
        · linarith
        · linarith
      have : -θ 1 < θ 0 * s := (div_lt_iff₀' hw).mp (lt_of_le_of_lt hqle hs.1)
      linarith
    · intro hall
      have hqle : -θ 1 / θ 0 ≤ a := by
        rw [div_le_iff₀ hw]
        by_contra h; push Not at h
        have hlt : a < -θ 1 / θ 0 := (lt_div_iff₀ hw).mpr h
        let m := min b (-θ 1 / θ 0)
        have ham : a < m := lt_min hab hlt
        let s0 := (a + m) / 2
        have hs0 : s0 ∈ Set.Ioo a b := ⟨by dsimp [s0]; linarith, by dsimp [s0, m]; linarith [min_le_left b (-θ 1 / θ 0)]⟩
        have hpos := hall s0 hs0
        have hs0_lt : s0 < -θ 1 / θ 0 := by dsimp [s0, m]; linarith [min_le_right b (-θ 1 / θ 0)]
        have : θ 0 * s0 < -θ 1 := (lt_div_iff₀' hw).mp hs0_lt
        linarith
      rw [min_eq_right (le_trans hqle hab.le), max_eq_left hqle]
  · constructor
    · intro heq s hs
      have hmax : max a (min b (-θ 1 / θ 0)) = b := by linarith
      have hmin_eq : min b (-θ 1 / θ 0) = b := by
        rcases max_cases a (min b (-θ 1 / θ 0)) with ⟨h1, _⟩ | ⟨h1, _⟩
        · linarith
        · linarith
      have hbq : b ≤ -θ 1 / θ 0 := min_eq_left_iff.mp hmin_eq
      have hnw : 0 < -θ 0 := by linarith
      have hrew : -θ 1 / θ 0 = θ 1 / (-θ 0) := by rw [← neg_div_neg_eq, neg_neg]
      have : s < θ 1 / (-θ 0) := hrew ▸ lt_of_lt_of_le hs.2 hbq
      have : (-θ 0) * s < θ 1 := (lt_div_iff₀' hnw).mp this
      linarith
    · intro hall
      have hbq : b ≤ -θ 1 / θ 0 := by
        have hnw : 0 < -θ 0 := by linarith
        have hrew : -θ 1 / θ 0 = θ 1 / (-θ 0) := by rw [← neg_div_neg_eq, neg_neg]
        rw [hrew, le_div_iff₀ hnw]
        by_contra h; push Not at h
        have hlt : θ 1 / (-θ 0) < b := (div_lt_iff₀ hnw).mpr h
        let m := max a (θ 1 / (-θ 0))
        have hmb : m < b := max_lt hab hlt
        let s0 := (m + b) / 2
        have hs0 : s0 ∈ Set.Ioo a b := ⟨by dsimp [s0, m]; linarith [le_max_left a (θ 1 / (-θ 0))], by dsimp [s0]; linarith⟩
        have hpos := hall s0 hs0
        have hs0_gt : θ 1 / (-θ 0) < s0 := by dsimp [s0, m]; linarith [le_max_right a (θ 1 / (-θ 0))]
        have : θ 1 < (-θ 0) * s0 := (div_lt_iff₀' hnw).mp hs0_gt
        linarith
      rw [min_eq_left hbq, max_eq_right hab.le]
  · have hw0 : θ 0 = 0 := le_antisymm (not_lt.mp hw) (not_lt.mp hwn)
    simp [hw0, hb1]
  · have hw0 : θ 0 = 0 := le_antisymm (not_lt.mp hw) (not_lt.mp hwn)
    have hR2' : 0 < θ 0 ^ 2 + θ 1 ^ 2 := hR2
    have hbneg : θ 1 < 0 := lt_of_le_of_ne (not_lt.mp hb1) (by intro h; rw [hw0, h] at hR2'; norm_num at hR2')
    constructor
    · intro h; linarith
    · intro hall
      have := hall ((a + b) / 2) ⟨by linarith, by linarith⟩
      rw [hw0, zero_mul, zero_add] at this
      linarith

lemma pl_full_active {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) :
    ∃ (Lstar Λ : ℝ), 0 ≤ Lstar ∧ 0 < Λ ∧
      ∀ θ : Fin 4 → ℝ, (∀ s ∈ Set.Ioo a b, 0 < θ 0 * s + θ 1) →
        Lstar ≤ risk a b f θ ∧
        4 * (θ 2) ^ 2 * (risk a b f θ - Lstar) ≤ Λ * (∑ i : Fin 4, (grad a b f θ i) ^ 2) := by
  have hba : 0 < b - a := by linarith
  have hf_int : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab.le
  have hfs_int : IntervalIntegrable (fun s => f s * s) volume a b :=
    (hfc.mul continuousOn_id).intervalIntegrable_of_Icc hab.le
  set f0 := ∫ s in a..b, f s
  set f1 := ∫ s in a..b, f s * s
  set Astar := (12 / (b - a) ^ 3) * (f1 - (a + b) / 2 * f0)
  set Bstar := (f0 - Astar * (b ^ 2 - a ^ 2) / 2) / (b - a)
  set Lstar := ∫ s in a..b, (Astar * s + Bstar - f s) ^ 2
  set Λ := 4 * (a ^ 2 + a * b + b ^ 2 + 3) / (b - a) ^ 3
  have hpos_num : 0 < a ^ 2 + a * b + b ^ 2 + 3 := by
    nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
  have hΛ : 0 < Λ := div_pos (by linarith) (pow_pos hba 3)
  have hLstar : 0 ≤ Lstar := intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  -- Orthogonality of optimal residual r*(s) = Astar * s + Bstar - f s
  have horth0 : ∫ s in a..b, (Astar * s + Bstar - f s) = 0 := by
    have i1 : IntervalIntegrable (fun s : ℝ => Astar * s) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun _ : ℝ => Bstar) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_sub (i1.add i2) hf_int, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    have hba_ne : b - a ≠ 0 := ne_of_gt hba
    dsimp only [Bstar, f0]
    field_simp
    ring
  have horth1 : ∫ s in a..b, (Astar * s + Bstar - f s) * s = 0 := by
    have heq : ∀ s : ℝ, (Astar * s + Bstar - f s) * s = Astar * s ^ 2 + Bstar * s - f s * s :=
      fun s => by ring
    simp_rw [heq]
    have i1 : IntervalIntegrable (fun s : ℝ => Astar * s ^ 2) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun s : ℝ => Bstar * s) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_sub (i1.add i2) hfs_int, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id]
    have hba_ne : b - a ≠ 0 := ne_of_gt hba
    dsimp only [Bstar, Astar, f0, f1]
    field_simp
    ring
  refine ⟨Lstar, Λ, hLstar, hΛ, fun θ hact => ?_⟩
  set A := θ 2 * θ 0
  set B := θ 2 * θ 1 + θ 3
  set dA := A - Astar
  set dB := B - Bstar
  set e0 := ∫ s in a..b, (realization θ s - f s)
  set e1 := ∫ s in a..b, (realization θ s - f s) * s
  -- On Ioo a b, realization θ s = A * s + B
  have hreal_ae : ∀ᵐ s : ℝ, s ∈ uIoc a b → realization θ s = A * s + B := by
    have hnb : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hnb] with s hsb hs
    rw [uIoc_of_le hab.le] at hs
    have hpos := hact s ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩
    unfold realization
    rw [max_eq_left hpos.le]
    dsimp only [A, B]; ring
  have hgrad0 : grad a b f θ 0 = 2 * θ 2 * e1 := by
    simp only [grad, Matrix.cons_val_zero]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have hnb : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hnb] with s hsb hs
    rw [uIoc_of_le hab.le] at hs
    have hpos := hact s ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩
    simp [hpos]
  have hgrad1 : grad a b f θ 1 = 2 * θ 2 * e0 := by
    simp only [grad, Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    apply intervalIntegral.integral_congr_ae
    have hnb : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hnb] with s hsb hs
    rw [uIoc_of_le hab.le] at hs
    have hpos := hact s ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩
    simp [hpos]
  have hgrad_sq : 4 * (θ 2) ^ 2 * (e0 ^ 2 + e1 ^ 2) ≤ ∑ i : Fin 4, (grad a b f θ i) ^ 2 := by
    rw [Fin.sum_univ_four, hgrad0, hgrad1]
    nlinarith [sq_nonneg (grad a b f θ 2), sq_nonneg (grad a b f θ 3)]
  -- Express e0, e1, and risk - Lstar in terms of dA, dB
  have he0 : e0 = dA * (b ^ 2 - a ^ 2) / 2 + dB * (b - a) := by
    have h1 : e0 = ∫ s in a..b, ((dA * s + dB) + (Astar * s + Bstar - f s)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hreal_ae] with s hs hsm
      rw [hs hsm]; dsimp only [dA, dB]; ring
    rw [h1]
    have i1 : IntervalIntegrable (fun s : ℝ => dA * s + dB) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun s : ℝ => Astar * s + Bstar - f s) volume a b :=
      ((Continuous.continuousOn (by fun_prop)).sub hfc).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_add i1 i2, horth0, add_zero]
    have j1 : IntervalIntegrable (fun s : ℝ => dA * s) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have j2 : IntervalIntegrable (fun _ : ℝ => dB) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul,
        integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  have he1 : e1 = dA * (b ^ 3 - a ^ 3) / 3 + dB * (b ^ 2 - a ^ 2) / 2 := by
    have h1 : e1 = ∫ s in a..b, ((dA * s ^ 2 + dB * s) + (Astar * s + Bstar - f s) * s) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hreal_ae] with s hs hsm
      rw [hs hsm]; dsimp only [dA, dB]; ring
    rw [h1]
    have i1 : IntervalIntegrable (fun s : ℝ => dA * s ^ 2 + dB * s) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun s : ℝ => (Astar * s + Bstar - f s) * s) volume a b :=
      (((Continuous.continuousOn (by fun_prop)).sub hfc).mul continuousOn_id).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_add i1 i2, horth1, add_zero]
    have j1 : IntervalIntegrable (fun s : ℝ => dA * s ^ 2) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have j2 : IntervalIntegrable (fun s : ℝ => dB * s) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_pow, integral_id]
    ring
  have hdiff : risk a b f θ - Lstar =
      dA ^ 2 * (b ^ 3 - a ^ 3) / 3 + dA * dB * (b ^ 2 - a ^ 2) + dB ^ 2 * (b - a) := by
    have h1 : risk a b f θ = ∫ s in a..b, ((dA * s + dB) ^ 2 +
        (2 * dA * ((Astar * s + Bstar - f s) * s) + 2 * dB * (Astar * s + Bstar - f s)) +
        (Astar * s + Bstar - f s) ^ 2) := by
      unfold risk
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hreal_ae] with s hs hsm
      rw [hs hsm]; dsimp only [dA, dB]; ring
    rw [h1]
    have i1 : IntervalIntegrable (fun s : ℝ => (dA * s + dB) ^ 2) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2a : IntervalIntegrable (fun s : ℝ => 2 * dA * ((Astar * s + Bstar - f s) * s)) volume a b :=
      ((((Continuous.continuousOn (by fun_prop)).sub hfc).mul continuousOn_id).intervalIntegrable_of_Icc hab.le).const_mul _
    have i2b : IntervalIntegrable (fun s : ℝ => 2 * dB * (Astar * s + Bstar - f s)) volume a b :=
      (((Continuous.continuousOn (by fun_prop)).sub hfc).intervalIntegrable_of_Icc hab.le).const_mul _
    have i3 : IntervalIntegrable (fun s : ℝ => (Astar * s + Bstar - f s) ^ 2) volume a b :=
      (((Continuous.continuousOn (by fun_prop)).sub hfc).pow 2).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_add (i1.add (i2a.add i2b)) i3,
        intervalIntegral.integral_add i1 (i2a.add i2b),
        intervalIntegral.integral_add i2a i2b,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        horth1, horth0, integral_affine_sq]
    dsimp only [Lstar]; ring
  have hdiff_nn : 0 ≤ risk a b f θ - Lstar := by
    rw [hdiff, ← integral_affine_sq]
    exact intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
  have hpl_quad : risk a b f θ - Lstar ≤ Λ * (e0 ^ 2 + e1 ^ 2) := by
    have hident : Λ * (e0 ^ 2 + e1 ^ 2) - (risk a b f θ - Lstar) =
        (12 / (b - a) ^ 4) *
          (e1 ^ 2 * (b ^ 3 - a ^ 3) / 3 + e1 * e0 * (b ^ 2 - a ^ 2) + e0 ^ 2 * (b - a)) := by
      rw [hdiff, he0, he1]
      have hba_ne : b - a ≠ 0 := ne_of_gt hba
      dsimp only [Λ]
      field_simp
      ring
    have hint_e : 0 ≤ e1 ^ 2 * (b ^ 3 - a ^ 3) / 3 + e1 * e0 * (b ^ 2 - a ^ 2) + e0 ^ 2 * (b - a) := by
      rw [← integral_affine_sq]
      exact intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
    have hcoeff : 0 ≤ 12 / (b - a) ^ 4 := by positivity
    have hprod : 0 ≤ (12 / (b - a) ^ 4) *
        (e1 ^ 2 * (b ^ 3 - a ^ 3) / 3 + e1 * e0 * (b ^ 2 - a ^ 2) + e0 ^ 2 * (b - a)) :=
      mul_nonneg hcoeff hint_e
    linarith [hident, hprod]
  refine ⟨by linarith, ?_⟩
  calc 4 * (θ 2) ^ 2 * (risk a b f θ - Lstar)
      ≤ 4 * (θ 2) ^ 2 * (Λ * (e0 ^ 2 + e1 ^ 2)) := by gcongr
    _ = Λ * (4 * (θ 2) ^ 2 * (e0 ^ 2 + e1 ^ 2)) := by ring
    _ ≤ Λ * (∑ i : Fin 4, (grad a b f θ i) ^ 2) := by gcongr

lemma full_active_excursion_bound {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u)) :
    ∃ D_full : ℝ, 0 ≤ D_full ∧
      ∀ u τ : ℝ, 0 ≤ u → u < τ →
        (∀ t ∈ Set.Icc u τ, 0 < R2 (Θ t) ∧ 1 ≤ |Θ t 2| ∧ activeLen a b (Θ t) = b - a) →
        |Θ τ 0 - Θ u 0| ≤ D_full ∧ |Θ τ 1 - Θ u 1| ≤ D_full := by
  obtain ⟨Lstar, Λ, hLstar, hΛ, hPL⟩ := pl_full_active hab hfc
  set D := Real.sqrt Λ * Real.sqrt (risk a b f (Θ 0))
  refine ⟨D, by positivity, fun u τ hu huτ hcond => ?_⟩
  have hT : 0 ≤ τ := by linarith
  have hpos : ∀ t ∈ Set.Icc u τ, 0 < R2 (Θ t) := fun t ht => (hcond t ht).1
  have hderiv := traj_hasDerivAt_of_R2_pos hab.le hfc hInt hEq hu huτ hpos
  have hcont_Θ : ContinuousOn Θ (Set.Icc u τ) :=
    (traj_continuousOn hInt hEq hT).mono (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
  have hcont_risk : ContinuousOn (fun t => risk a b f (Θ t)) (Set.Icc u τ) := by
    have hac := risk_comp_ac hab.le hfc hInt hEq hT
    exact hac.continuousOn.mono (by rw [uIcc_of_le hT]; intro t ht; exact ⟨by linarith [ht.1], ht.2⟩)
  -- Helper: on any subinterval [u, t1] where risk(Θ t) > Lstar on [u, t1), |Θ t1 k - Θ u k| ≤ D
  have hstep : ∀ k : Fin 4, ∀ t1 ∈ Set.Icc u τ,
      (∀ t ∈ Set.Ico u t1, Lstar < risk a b f (Θ t)) → |Θ t1 k - Θ u k| ≤ D := by
    intro k t1 ht1 hgt
    rcases ht1.1.eq_or_lt with rfl | hut1
    · simp; positivity
    -- For every t2 ∈ (u, t1), risk(Θ t) > Lstar on [u, t2], so antitone bound gives |Θ t2 k - Θ u k| ≤ D
    have hinner : ∀ t2 ∈ Set.Ioo u t1, |Θ t2 k - Θ u k| ≤ D := by
      intro t2 ht2
      have hsub_uτ : Set.Icc u t2 ⊆ Set.Icc u τ := fun x hx => ⟨hx.1, le_trans hx.2 (le_trans ht2.2.le ht1.2)⟩
      have hcont_phi : ContinuousOn (fun t => Real.sqrt Λ * Real.sqrt (risk a b f (Θ t) - Lstar))
          (Set.Icc u t2) :=
        continuousOn_const.mul ((hcont_risk.mono hsub_uτ).sub continuousOn_const).sqrt
      have hcont_k : ContinuousOn (fun t => Θ t k) (Set.Icc u t2) :=
        (continuous_apply k).continuousOn.comp (hcont_Θ.mono hsub_uτ) (mapsTo_univ _ _)
      have hderiv_bound : ∀ t ∈ Set.Ioo u t2,
          HasDerivAt (fun x => Real.sqrt Λ * Real.sqrt (risk a b f (Θ x) - Lstar))
            (Real.sqrt Λ * (1 / (2 * Real.sqrt (risk a b f (Θ t) - Lstar)) *
              (-(∑ i : Fin 4, (grad a b f (Θ t) i) ^ 2)))) t ∧
          |grad a b f (Θ t) k| ≤
            Real.sqrt Λ * ((∑ i : Fin 4, (grad a b f (Θ t) i) ^ 2) /
              (2 * Real.sqrt (risk a b f (Θ t) - Lstar))) := by
        intro t ht
        have ht_Icc : t ∈ Set.Icc u τ := hsub_uτ ⟨ht.1.le, ht.2.le⟩
        have ht_Ioo : t ∈ Set.Ioo u τ := ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans ht2.2.le ht1.2)⟩
        have hpos_diff : 0 < risk a b f (Θ t) - Lstar := sub_pos.mpr (hgt t ⟨ht.1.le, lt_trans ht.2 ht2.2⟩)
        have hdr := hasDerivAt_risk_comp hab.le hfc (hderiv t ht_Ioo)
        have hdsq := (Real.hasDerivAt_sqrt (ne_of_gt hpos_diff)).comp t (hdr.sub_const Lstar)
        have hdphi := hdsq.const_mul (Real.sqrt Λ)
        refine ⟨hdphi, ?_⟩
        have hact := (activeLen_eq_full_iff hab (hcond t ht_Icc).1).mp (hcond t ht_Icc).2.2
        have hpl := (hPL (Θ t) hact).2
        have hv1 : 1 ≤ (Θ t 2) ^ 2 := by
          have := (hcond t ht_Icc).2.1
          nlinarith [sq_abs (Θ t 2)]
        have hpl1 : 4 * (risk a b f (Θ t) - Lstar) ≤ Λ * (∑ i : Fin 4, (grad a b f (Θ t) i) ^ 2) := by
          have : 4 * (risk a b f (Θ t) - Lstar) ≤ 4 * (Θ t 2) ^ 2 * (risk a b f (Θ t) - Lstar) := by
            nlinarith
          exact le_trans this hpl
        set G2 := ∑ i : Fin 4, (grad a b f (Θ t) i) ^ 2
        have hG2_nn : 0 ≤ G2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hgk_le : |grad a b f (Θ t) k| ≤ Real.sqrt G2 := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i : Fin 4 => (grad a b f (Θ t) i) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
        have hsqrt_pl : 2 * Real.sqrt (risk a b f (Θ t) - Lstar) ≤ Real.sqrt Λ * Real.sqrt G2 := by
          have hsq : (2 * Real.sqrt (risk a b f (Θ t) - Lstar)) ^ 2 ≤ (Real.sqrt Λ * Real.sqrt G2) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hpos_diff.le, Real.sq_sqrt hΛ.le, Real.sq_sqrt hG2_nn]
            linarith
          have ha_nn : 0 ≤ 2 * Real.sqrt (risk a b f (Θ t) - Lstar) := by positivity
          have hb_nn : 0 ≤ Real.sqrt Λ * Real.sqrt G2 := by positivity
          nlinarith [sq_nonneg (Real.sqrt Λ * Real.sqrt G2 - 2 * Real.sqrt (risk a b f (Θ t) - Lstar))]
        have hden : 0 < 2 * Real.sqrt (risk a b f (Θ t) - Lstar) := by positivity
        have hG2_pos : 0 < Real.sqrt G2 := by
          by_contra h; push Not at h
          have : Real.sqrt G2 = 0 := le_antisymm h (Real.sqrt_nonneg _)
          rw [this, mul_zero] at hsqrt_pl
          linarith
        have hkey : Real.sqrt G2 ≤ Real.sqrt Λ * (G2 / (2 * Real.sqrt (risk a b f (Θ t) - Lstar))) := by
          rw [← mul_div_assoc, le_div_iff₀ hden]
          calc Real.sqrt G2 * (2 * Real.sqrt (risk a b f (Θ t) - Lstar))
              ≤ Real.sqrt G2 * (Real.sqrt Λ * Real.sqrt G2) := by gcongr
            _ = Real.sqrt Λ * (Real.sqrt G2 * Real.sqrt G2) := by ring
            _ = Real.sqrt Λ * G2 := by rw [Real.mul_self_sqrt hG2_nn]
        exact le_trans hgk_le hkey
      have hplus : AntitoneOn (fun t => Θ t k + Real.sqrt Λ * Real.sqrt (risk a b f (Θ t) - Lstar))
          (Set.Icc u t2) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u t2) (hcont_k.add hcont_phi)
        · intro t ht; rw [interior_Icc] at ht
          have ht_Ioo : t ∈ Set.Ioo u τ := ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans ht2.2.le ht1.2)⟩
          exact ((hderiv t ht_Ioo k).add (hderiv_bound t ht).1).hasDerivWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have hbd := (hderiv_bound t ht).2
          have hle := neg_abs_le (grad a b f (Θ t) k)
          have hrew : Real.sqrt Λ * (1 / (2 * Real.sqrt (risk a b f (Θ t) - Lstar)) *
              (-(∑ i : Fin 4, (grad a b f (Θ t) i) ^ 2))) =
              -(Real.sqrt Λ * ((∑ i : Fin 4, (grad a b f (Θ t) i) ^ 2) /
                (2 * Real.sqrt (risk a b f (Θ t) - Lstar)))) := by ring
          rw [hrew]
          linarith
      have hminus : AntitoneOn (fun t => -Θ t k + Real.sqrt Λ * Real.sqrt (risk a b f (Θ t) - Lstar))
          (Set.Icc u t2) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u t2) (hcont_k.neg.add hcont_phi)
        · intro t ht; rw [interior_Icc] at ht
          have ht_Ioo : t ∈ Set.Ioo u τ := ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans ht2.2.le ht1.2)⟩
          exact (((hderiv t ht_Ioo k).neg).add (hderiv_bound t ht).1).hasDerivWithinAt
        · intro t ht; rw [interior_Icc] at ht
          have hbd := (hderiv_bound t ht).2
          have hle := le_abs_self (grad a b f (Θ t) k)
          have hrew : Real.sqrt Λ * (1 / (2 * Real.sqrt (risk a b f (Θ t) - Lstar)) *
              (-(∑ i : Fin 4, (grad a b f (Θ t) i) ^ 2))) =
              -(Real.sqrt Λ * ((∑ i : Fin 4, (grad a b f (Θ t) i) ^ 2) /
                (2 * Real.sqrt (risk a b f (Θ t) - Lstar)))) := by ring
          rw [neg_neg, hrew]
          linarith
      have hp_le := hplus ⟨le_rfl, ht2.1.le⟩ ⟨ht2.1.le, le_rfl⟩ ht2.1.le
      have hm_le := hminus ⟨le_rfl, ht2.1.le⟩ ⟨ht2.1.le, le_rfl⟩ ht2.1.le
      have hphi_u : Real.sqrt Λ * Real.sqrt (risk a b f (Θ u) - Lstar) ≤ D := by
        dsimp only [D]
        gcongr
        linarith [energy_descent hab.le hfc hInt hEq hu]
      have hphi_t2 : 0 ≤ Real.sqrt Λ * Real.sqrt (risk a b f (Θ t2) - Lstar) := by positivity
      rw [abs_le]
      constructor <;> linarith
    -- Take t2 → t1⁻ by continuity of Θ · k!
    have hcont_t1 : ContinuousWithinAt (fun t => |Θ t k - Θ u k|) (Set.Ioo u t1) t1 := by
      have hc : ContinuousOn (fun t => |Θ t k - Θ u k|) (Set.Icc u t1) :=
        ((((continuous_apply k).continuousOn.comp hcont_Θ (mapsTo_univ _ _)).sub continuousOn_const).abs).mono
          (fun x hx => ⟨hx.1, le_trans hx.2 ht1.2⟩)
      exact (hc t1 ⟨hut1.le, le_rfl⟩).mono Ioo_subset_Icc_self
    have hne_nhds : (𝓝[Set.Ioo u t1] t1).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hut1]; exact nhdsLT_neBot t1
    exact le_of_tendsto hcont_t1 (eventually_nhdsWithin_of_forall hinner)
  -- Helper: on any subinterval [t1, τ] where risk(Θ t) = Lstar, Θ τ k = Θ t1 k
  have hconst_tail : ∀ k : Fin 4, ∀ t1 ∈ Set.Icc u τ,
      (∀ t ∈ Set.Icc t1 τ, risk a b f (Θ t) = Lstar) → Θ τ k = Θ t1 k := by
    intro k t1 ht1 heq_L
    rcases ht1.2.eq_or_lt with rfl | ht1τ
    · rfl
    have hsub : Set.Icc t1 τ ⊆ Set.Icc u τ := fun x hx => ⟨le_trans ht1.1 hx.1, hx.2⟩
    have hcont_k : ContinuousOn (fun t => Θ t k) (Set.Icc t1 τ) :=
      (continuous_apply k).continuousOn.comp (hcont_Θ.mono hsub) (mapsTo_univ _ _)
    have hderiv0 : ∀ t ∈ Set.Ioo t1 τ, HasDerivAt (fun x => Θ x k) 0 t := by
      intro t ht
      have ht_Ioo : t ∈ Set.Ioo u τ := ⟨lt_of_le_of_lt ht1.1 ht.1, ht.2⟩
      have hdr := hasDerivAt_risk_comp hab.le hfc (hderiv t ht_Ioo)
      have hconst_r : HasDerivAt (fun x => risk a b f (Θ x)) 0 t := by
        refine (hasDerivAt_const t Lstar).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
        exact heq_L x ⟨hx.1.le, hx.2.le⟩
      have hG2_zero : ∑ i : Fin 4, (grad a b f (Θ t) i) ^ 2 = 0 := by
        have := hdr.unique hconst_r; linarith
      have hgk_zero : grad a b f (Θ t) k = 0 := by
        have hsq0 : (grad a b f (Θ t) k) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hG2_zero k (Finset.mem_univ k)
        exact sq_eq_zero_iff.mp hsq0
      simpa [hgk_zero] using hderiv t ht_Ioo k
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t1 τ) hcont_k
      (fun t ht => by rw [interior_Icc] at ht; exact (hderiv0 t ht).hasDerivWithinAt)
      (fun _ _ => le_rfl)
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t1 τ) hcont_k
      (fun t ht => by rw [interior_Icc] at ht; exact (hderiv0 t ht).hasDerivWithinAt)
      (fun _ _ => le_rfl)
    exact le_antisymm (hanti ⟨le_rfl, ht1τ.le⟩ ⟨ht1τ.le, le_rfl⟩ ht1τ.le)
      (hmono ⟨le_rfl, ht1τ.le⟩ ⟨ht1τ.le, le_rfl⟩ ht1τ.le)
  -- Risk is non-increasing on [u, τ]!
  have hanti_risk : AntitoneOn (fun t => risk a b f (Θ t)) (Set.Icc u τ) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u τ) hcont_risk
    · intro t ht; rw [interior_Icc] at ht
      exact (hasDerivAt_risk_comp hab.le hfc (hderiv t ht)).hasDerivWithinAt
    · intro t _; exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Split at S = {t ∈ Icc u τ | Lstar < risk(Θ t)}
  have hbound_k : ∀ k : Fin 4, |Θ τ k - Θ u k| ≤ D := by
    intro k
    set S := {t ∈ Set.Icc u τ | Lstar < risk a b f (Θ t)}
    by_cases hS : S.Nonempty
    · set tstar := sSup S
      have hbdd : BddAbove S := ⟨τ, fun t ht => ht.1.2⟩
      have htstar_mem : tstar ∈ Set.Icc u τ := by
        rcases hS with ⟨t0, ht0⟩
        exact ⟨le_trans ht0.1.1 (le_csSup hbdd ht0), csSup_le ⟨t0, ht0⟩ (fun t ht => ht.1.2)⟩
      have hgt : ∀ t ∈ Set.Ico u tstar, Lstar < risk a b f (Θ t) := by
        intro t ht
        obtain ⟨t', ht'S, htt'⟩ := exists_lt_of_lt_csSup hS ht.2
        have hle := hanti_risk ⟨ht.1, le_trans ht.2.le htstar_mem.2⟩ ht'S.1 htt'.le
        exact lt_of_lt_of_le ht'S.2 hle
      rcases htstar_mem.2.eq_or_lt with hts_eq | hts_lt
      · rw [hts_eq] at hgt
        exact hstep k τ ⟨huτ.le, le_rfl⟩ hgt
      · have htail_open : ∀ t ∈ Set.Ioc tstar τ, risk a b f (Θ t) = Lstar := by
          intro t ht
          have ht_uτ : t ∈ Set.Icc u τ := ⟨le_trans htstar_mem.1 ht.1.le, ht.2⟩
          have hge := (hPL (Θ t) ((activeLen_eq_full_iff hab (hcond t ht_uτ).1).mp (hcond t ht_uτ).2.2)).1
          have hle : risk a b f (Θ t) ≤ Lstar := by
            by_contra h; push Not at h
            exact not_lt_of_ge (le_csSup hbdd ⟨ht_uτ, h⟩) ht.1
          exact le_antisymm hle hge
        have htail : ∀ t ∈ Set.Icc tstar τ, risk a b f (Θ t) = Lstar := by
          intro t ht
          rcases ht.1.eq_or_lt with rfl | hlt
          · have hcont_t : ContinuousWithinAt (fun x => risk a b f (Θ x)) (Set.Ioc tstar τ) tstar := by
              have hcm : ContinuousOn (fun x => risk a b f (Θ x)) (Set.Icc tstar τ) :=
                hcont_risk.mono (fun x hx => ⟨le_trans htstar_mem.1 hx.1, hx.2⟩)
              exact (hcm tstar ⟨le_rfl, hts_lt.le⟩).mono Ioc_subset_Icc_self
            have hne_nhds : (𝓝[Set.Ioc tstar τ] tstar).NeBot := by
              rw [nhdsWithin_Ioc_eq_nhdsGT hts_lt]; exact nhdsGT_neBot tstar
            exact tendsto_nhds_unique hcont_t
              (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (htail_open x hx).symm))
          · exact htail_open t ⟨hlt, ht.2⟩
        rw [hconst_tail k tstar htstar_mem htail]
        exact hstep k tstar htstar_mem hgt
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      have htail : ∀ t ∈ Set.Icc u τ, risk a b f (Θ t) = Lstar := by
        intro t ht
        have hge := (hPL (Θ t) ((activeLen_eq_full_iff hab (hcond t ht).1).mp (hcond t ht).2.2)).1
        have hle : risk a b f (Θ t) ≤ Lstar := by
          by_contra h; push Not at h
          have : t ∈ S := ⟨ht, h⟩
          rw [hS] at this; exact this
        exact le_antisymm hle hge
      rw [hconst_tail k u ⟨le_rfl, huτ.le⟩ htail, sub_self, abs_zero]
      positivity
  exact ⟨hbound_k 0, hbound_k 1⟩

/-! ### Section 5: Exact ODE Symmetries and Non-Vanishing of `activeLen` -/

def flipV (θ : Fin 4 → ℝ) : Fin 4 → ℝ := ![θ 0, θ 1, -(θ 2), -(θ 3)]

def flipX (θ : Fin 4 → ℝ) : Fin 4 → ℝ := ![-(θ 0), θ 1, θ 2, θ 3]

lemma flipV_0 (θ : Fin 4 → ℝ) : flipV θ 0 = θ 0 := rfl
lemma flipV_1 (θ : Fin 4 → ℝ) : flipV θ 1 = θ 1 := rfl
lemma flipV_2 (θ : Fin 4 → ℝ) : flipV θ 2 = -(θ 2) := rfl
lemma flipV_3 (θ : Fin 4 → ℝ) : flipV θ 3 = -(θ 3) := rfl

lemma flipX_0 (θ : Fin 4 → ℝ) : flipX θ 0 = -(θ 0) := rfl
lemma flipX_1 (θ : Fin 4 → ℝ) : flipX θ 1 = θ 1 := rfl
lemma flipX_2 (θ : Fin 4 → ℝ) : flipX θ 2 = θ 2 := rfl
lemma flipX_3 (θ : Fin 4 → ℝ) : flipX θ 3 = θ 3 := rfl

lemma grad_0 (a b : ℝ) (f : ℝ → ℝ) (θ : Fin 4 → ℝ) :
    grad a b f θ 0 = 2 * θ 2 * ∫ s in a..b, (realization θ s - f s) * s *
      (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0) := rfl
lemma grad_1 (a b : ℝ) (f : ℝ → ℝ) (θ : Fin 4 → ℝ) :
    grad a b f θ 1 = 2 * θ 2 * ∫ s in a..b, (realization θ s - f s) *
      (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0) := rfl
lemma grad_2 (a b : ℝ) (f : ℝ → ℝ) (θ : Fin 4 → ℝ) :
    grad a b f θ 2 = 2 * ∫ s in a..b, (realization θ s - f s) * max (θ 0 * s + θ 1) 0 := rfl
lemma grad_3 (a b : ℝ) (f : ℝ → ℝ) (θ : Fin 4 → ℝ) :
    grad a b f θ 3 = 2 * ∫ s in a..b, (realization θ s - f s) := rfl

lemma flipV_realization (θ : Fin 4 → ℝ) (s : ℝ) :
    realization (flipV θ) s = -(realization θ s) := by
  unfold realization
  rw [flipV_0, flipV_1, flipV_2, flipV_3]; ring

lemma flipV_R2 (θ : Fin 4 → ℝ) : R2 (flipV θ) = R2 θ := by
  unfold R2; rw [flipV_0, flipV_1]

lemma flipV_activeLen (a b : ℝ) (θ : Fin 4 → ℝ) :
    activeLen a b (flipV θ) = activeLen a b θ := by
  unfold activeLen; rw [flipV_0, flipV_1]

lemma flipV_risk (a b : ℝ) (f : ℝ → ℝ) (θ : Fin 4 → ℝ) :
    risk a b (fun s => -(f s)) (flipV θ) = risk a b f θ := by
  unfold risk
  apply intervalIntegral.integral_congr
  intro s _; dsimp only
  rw [flipV_realization]; ring

lemma flipV_grad (a b : ℝ) (f : ℝ → ℝ) (θ : Fin 4 → ℝ) :
    grad a b (fun s => -(f s)) (flipV θ) = flipV (grad a b f θ) := by
  ext i
  fin_cases i
  · change grad a b (fun s => -(f s)) (flipV θ) 0 = flipV (grad a b f θ) 0
    rw [flipV_0, grad_0, grad_0, flipV_0, flipV_1, flipV_2]
    have hneg : ∀ s, (realization (flipV θ) s - -f s) * s * (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0) =
        -((realization θ s - f s) * s * (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0)) := fun s => by
      rw [flipV_realization]; ring
    simp_rw [hneg, intervalIntegral.integral_neg]; ring
  · change grad a b (fun s => -(f s)) (flipV θ) 1 = flipV (grad a b f θ) 1
    rw [flipV_1, grad_1, grad_1, flipV_0, flipV_1, flipV_2]
    have hneg : ∀ s, (realization (flipV θ) s - -f s) * (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0) =
        -((realization θ s - f s) * (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0)) := fun s => by
      rw [flipV_realization]; ring
    simp_rw [hneg, intervalIntegral.integral_neg]; ring
  · change grad a b (fun s => -(f s)) (flipV θ) 2 = flipV (grad a b f θ) 2
    rw [flipV_2, grad_2, grad_2, flipV_0, flipV_1]
    have hneg : ∀ s, (realization (flipV θ) s - -f s) * max (θ 0 * s + θ 1) 0 =
        -((realization θ s - f s) * max (θ 0 * s + θ 1) 0) := fun s => by
      rw [flipV_realization]; ring
    simp_rw [hneg, intervalIntegral.integral_neg]; ring
  · change grad a b (fun s => -(f s)) (flipV θ) 3 = flipV (grad a b f θ) 3
    rw [flipV_3, grad_3, grad_3]
    have hneg : ∀ s, (realization (flipV θ) s - -f s) = -(realization θ s - f s) := fun s => by
      rw [flipV_realization]; ring
    simp_rw [hneg, intervalIntegral.integral_neg]; ring

noncomputable def flipV_clm : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := flipV
      map_add' := fun x y => by ext i; fin_cases i <;> simp [flipV, add_comm]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [flipV] }

lemma flipV_traj {a b : ℝ} {f : ℝ → ℝ} {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u)) :
    (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b (fun s => -(f s)) (flipV (Θ u))) volume 0 t) ∧
    (∀ t : ℝ, 0 ≤ t → flipV (Θ t) = flipV (Θ 0) -
      ∫ u in (0 : ℝ)..t, grad a b (fun s => -(f s)) (flipV (Θ u))) := by
  have hnorm_eq : ∀ x : Fin 4 → ℝ, ‖flipV x‖ ≤ ‖x‖ := fun x => by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i; fin_cases i <;> simp [flipV, Real.norm_eq_abs, abs_coord_le_norm]
  constructor
  · intro t ht
    simp_rw [flipV_grad]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hInt t ht)
    exact h0.norm.mono' (flipV_clm.continuous.comp_aestronglyMeasurable h0.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => hnorm_eq (grad a b f (Θ u)))
  · intro t ht
    simp_rw [flipV_grad]
    have hcomm := flipV_clm.intervalIntegral_comp_comm (hInt t ht)
    have h1 : flipV (Θ t) = flipV_clm (Θ t) := rfl
    rw [h1, hEq t ht, map_sub]
    exact congrArg (flipV (Θ 0) - ·) hcomm.symm

lemma flipX_realization (θ : Fin 4 → ℝ) (s : ℝ) :
    realization (flipX θ) s = realization θ (-s) := by
  unfold realization
  rw [flipX_0, flipX_1, flipX_2, flipX_3]; ring_nf

lemma flipX_R2 (θ : Fin 4 → ℝ) : R2 (flipX θ) = R2 θ := by
  unfold R2; rw [flipX_0, flipX_1, neg_sq]

lemma flipX_activeLen {a b : ℝ} (hab : a ≤ b) (θ : Fin 4 → ℝ) :
    activeLen (-b) (-a) (flipX θ) = activeLen a b θ := by
  unfold activeLen
  rw [flipX_0, flipX_1]
  by_cases hw : 0 < θ 0
  · have h1 : ¬ (0 < -θ 0) := by linarith
    have h2 : -θ 0 < 0 := by linarith
    rw [if_neg h1, if_pos h2, if_pos hw]
    have hdiv : -(θ 1) / -(θ 0) = -(-(θ 1) / θ 0) := by rw [neg_div_neg_eq, neg_div, neg_neg]
    rw [hdiv]
    set q := -(θ 1) / θ 0
    rcases le_total q a with hqa | haq
    · have hmin1 : min (-a) (-q) = -a := min_eq_left (by linarith)
      have hmax1 : max (-b) (-a) = -a := max_eq_right (by linarith)
      have hmin2 : min b q = q := min_eq_right (le_trans hqa hab)
      have hmax2 : max a q = a := max_eq_left hqa
      rw [hmin1, hmax1, hmin2, hmax2]; ring
    · rcases le_total q b with hqb | hbq
      · have hmin1 : min (-a) (-q) = -q := min_eq_right (by linarith)
        have hmax1 : max (-b) (-q) = -q := max_eq_right (by linarith)
        have hmin2 : min b q = q := min_eq_right hqb
        have hmax2 : max a q = q := max_eq_right haq
        rw [hmin1, hmax1, hmin2, hmax2]; ring
      · have hmin1 : min (-a) (-q) = -q := min_eq_right (by linarith)
        have hmax1 : max (-b) (-q) = -b := max_eq_left (by linarith)
        have hmin2 : min b q = b := min_eq_left hbq
        have hmax2 : max a b = b := max_eq_right hab
        rw [hmin1, hmax1, hmin2, hmax2]; ring
  · by_cases hwn : θ 0 < 0
    · have h1 : 0 < -θ 0 := by linarith
      rw [if_pos h1, if_neg hw, if_pos hwn]
      have hdiv : -(θ 1) / -(θ 0) = -(-(θ 1) / θ 0) := by rw [neg_div_neg_eq, neg_div, neg_neg]
      rw [hdiv]
      set q := -(θ 1) / θ 0
      rcases le_total q a with hqa | haq
      · have hmin1 : min (-a) (-q) = -a := min_eq_left (by linarith)
        have hmax1 : max (-b) (-a) = -a := max_eq_right (by linarith)
        have hmin2 : min b q = q := min_eq_right (le_trans hqa hab)
        have hmax2 : max a q = a := max_eq_left hqa
        rw [hmin1, hmax1, hmin2, hmax2]; ring
      · rcases le_total q b with hqb | hbq
        · have hmin1 : min (-a) (-q) = -q := min_eq_right (by linarith)
          have hmax1 : max (-b) (-q) = -q := max_eq_right (by linarith)
          have hmin2 : min b q = q := min_eq_right hqb
          have hmax2 : max a q = q := max_eq_right haq
          rw [hmin1, hmax1, hmin2, hmax2]; ring
        · have hmin1 : min (-a) (-q) = -q := min_eq_right (by linarith)
          have hmax1 : max (-b) (-q) = -b := max_eq_left (by linarith)
          have hmin2 : min b q = b := min_eq_left hbq
          have hmax2 : max a b = b := max_eq_right hab
          rw [hmin1, hmax1, hmin2, hmax2]; ring
    · have hw0 : θ 0 = 0 := le_antisymm (not_lt.mp hw) (not_lt.mp hwn)
      simp only [hw0, neg_zero, lt_self_iff_false, ↓reduceIte]
      by_cases hb1 : 0 < θ 1
      · simp [hb1]; ring
      · simp [hb1]

lemma flipX_risk (a b : ℝ) (f : ℝ → ℝ) (θ : Fin 4 → ℝ) :
    risk (-b) (-a) (fun s => f (-s)) (flipX θ) = risk a b f θ := by
  unfold risk
  have hcomp := intervalIntegral.integral_comp_neg (a := a) (b := b)
    (f := fun s => (realization (flipX θ) s - f (-s)) ^ 2)
  rw [← hcomp]
  apply intervalIntegral.integral_congr
  intro s _; dsimp only; rw [flipX_realization, neg_neg]

lemma flipX_grad (a b : ℝ) (f : ℝ → ℝ) (θ : Fin 4 → ℝ) :
    grad (-b) (-a) (fun s => f (-s)) (flipX θ) = flipX (grad a b f θ) := by
  ext i
  fin_cases i
  · change grad (-b) (-a) (fun s => f (-s)) (flipX θ) 0 = flipX (grad a b f θ) 0
    rw [flipX_0, grad_0, grad_0, flipX_0, flipX_1, flipX_2]
    have hcomp := intervalIntegral.integral_comp_neg (a := a) (b := b)
      (f := fun s => (realization (flipX θ) s - f (-s)) * s *
        (if 0 < -θ 0 * s + θ 1 then (1 : ℝ) else 0))
    rw [← hcomp]
    have hneg : ∀ s, (realization (flipX θ) (-s) - f (- -s)) * (-s) *
        (if 0 < -θ 0 * (-s) + θ 1 then (1 : ℝ) else 0) =
        -((realization θ s - f s) * s * (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0)) := by
      intro s
      rw [flipX_realization, neg_neg, show -θ 0 * (-s) + θ 1 = θ 0 * s + θ 1 by ring]
      ring
    simp_rw [hneg, intervalIntegral.integral_neg]; ring
  · change grad (-b) (-a) (fun s => f (-s)) (flipX θ) 1 = flipX (grad a b f θ) 1
    rw [flipX_1, grad_1, grad_1, flipX_0, flipX_1, flipX_2]
    have hcomp := intervalIntegral.integral_comp_neg (a := a) (b := b)
      (f := fun s => (realization (flipX θ) s - f (-s)) *
        (if 0 < -θ 0 * s + θ 1 then (1 : ℝ) else 0))
    rw [← hcomp]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _; dsimp only
    rw [flipX_realization, neg_neg, show -θ 0 * (-s) + θ 1 = θ 0 * s + θ 1 by ring]
  · change grad (-b) (-a) (fun s => f (-s)) (flipX θ) 2 = flipX (grad a b f θ) 2
    rw [flipX_2, grad_2, grad_2, flipX_0, flipX_1]
    have hcomp := intervalIntegral.integral_comp_neg (a := a) (b := b)
      (f := fun s => (realization (flipX θ) s - f (-s)) * max (-θ 0 * s + θ 1) 0)
    rw [← hcomp]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _; dsimp only
    rw [flipX_realization, neg_neg, show -θ 0 * (-s) + θ 1 = θ 0 * s + θ 1 by ring]
  · change grad (-b) (-a) (fun s => f (-s)) (flipX θ) 3 = flipX (grad a b f θ) 3
    rw [flipX_3, grad_3, grad_3]
    have hcomp := intervalIntegral.integral_comp_neg (a := a) (b := b)
      (f := fun s => realization (flipX θ) s - f (-s))
    rw [← hcomp]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _; dsimp only
    rw [flipX_realization, neg_neg]

noncomputable def flipX_clm : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := flipX
      map_add' := fun x y => by ext i; fin_cases i <;> simp [flipX, add_comm]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [flipX] }

lemma flipX_traj {a b : ℝ} {f : ℝ → ℝ} {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u)) :
    (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad (-b) (-a) (fun s => f (-s)) (flipX (Θ u))) volume 0 t) ∧
    (∀ t : ℝ, 0 ≤ t → flipX (Θ t) = flipX (Θ 0) -
      ∫ u in (0 : ℝ)..t, grad (-b) (-a) (fun s => f (-s)) (flipX (Θ u))) := by
  have hnorm_eq : ∀ x : Fin 4 → ℝ, ‖flipX x‖ ≤ ‖x‖ := fun x => by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro i; fin_cases i <;> simp [flipX, Real.norm_eq_abs, abs_coord_le_norm]
  constructor
  · intro t ht
    simp_rw [flipX_grad]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hInt t ht)
    exact h0.norm.mono' (flipX_clm.continuous.comp_aestronglyMeasurable h0.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => hnorm_eq (grad a b f (Θ u)))
  · intro t ht
    simp_rw [flipX_grad]
    have hcomm := flipX_clm.intervalIntegral_comp_comm (hInt t ht)
    have h1 : flipX (Θ t) = flipX_clm (Θ t) := rfl
    rw [h1, hEq t ht, map_sub]
    exact congrArg (flipX (Θ 0) - ·) hcomm.symm

lemma no_zero_endpoint_pos_w {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β)
    (hpos : ∀ t ∈ Set.Icc α β, 0 < R2 (Θ t))
    (hmid : ∀ t ∈ Set.Ioo α β, 0 < activeLen a b (Θ t) ∧ activeLen a b (Θ t) < b - a ∧ 0 < Θ t 0) :
    0 < activeLen a b (Θ α) ∧ 0 < activeLen a b (Θ β) := by
  have hT : 0 ≤ β := by linarith
  have hcont_Θ : ContinuousOn Θ (Set.Icc α β) :=
    (traj_continuousOn hInt hEq hT).mono (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
  have hcont_act : ContinuousOn (fun t => activeLen a b (Θ t)) (Set.Icc α β) :=
    (continuousOn_activeLen hab.le).comp hcont_Θ (fun t ht => hpos t ht)
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Θ
  set M := max M0 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcont_R2 : ContinuousOn (fun t => R2 (Θ t)) (Set.Icc α β) := by
    unfold R2
    exact (((continuous_apply 0).continuousOn.comp hcont_Θ (mapsTo_univ _ _)).pow 2).add
      (((continuous_apply 1).continuousOn.comp hcont_Θ (mapsTo_univ _ _)).pow 2)
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hαβ.le) hcont_R2
  set rmin := R2 (Θ t_min)
  have hrmin : 0 < rmin := hpos t_min ht_min_mem
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  set Mf' := max Mf 0
  set S := max |a| |b| + 1
  have hS : 0 < S := by positivity
  have hsB : ∀ s ∈ Set.Icc a b, |s| ≤ max |a| |b| := fun s hs => by
    rw [abs_le]
    exact ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) hs.1,
           le_trans hs.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
  set wmin := Real.sqrt (rmin / (1 + (max |a| |b|) ^ 2))
  have hwmin : 0 < wmin := Real.sqrt_pos.mpr (by positivity)
  set Mr := M * (M * max |a| |b| + M) + M + Mf'
  have hMr_nn : 0 ≤ Mr := by positivity
  set K := (2 * M * Mr * (1 + (max |a| |b|) ^ 2) + 1) / wmin
  have hK : 0 < K := by positivity
  have hderiv := traj_hasDerivAt_of_R2_pos hab.le hfc hInt hEq hα hαβ hpos
  let δ := fun t => b + Θ t 1 / Θ t 0
  have hδ_eq : ∀ t ∈ Set.Ioo α β, δ t = activeLen a b (Θ t) ∧
      a < -(Θ t 1) / Θ t 0 ∧ -(Θ t 1) / Θ t 0 < b ∧ wmin ≤ Θ t 0 := by
    intro t ht
    obtain ⟨h1, h2, hw⟩ := hmid t ht
    unfold activeLen at h1 h2
    rw [if_pos hw] at h1 h2
    set q := -(Θ t 1) / Θ t 0
    have hqa : a < q := by
      by_contra h; push Not at h
      have hm : max a (min b q) = a := by rw [min_eq_right (le_trans h hab.le), max_eq_left h]
      linarith
    have hqb : q < b := by
      by_contra h; push Not at h
      have hm : max a (min b q) = b := by rw [min_eq_left h, max_eq_right hab.le]
      linarith
    have hm : max a (min b q) = q := by rw [min_eq_right hqb.le, max_eq_right hqa.le]
    have hδ_val : δ t = activeLen a b (Θ t) := by
      unfold activeLen; rw [if_pos hw, hm]; dsimp only [δ, q]; ring
    have hqB : |q| ≤ max |a| |b| := hsB q ⟨hqa.le, hqb.le⟩
    have hb_le : |Θ t 1| ≤ max |a| |b| * Θ t 0 := by
      have : |Θ t 1| / Θ t 0 = |q| := by
        dsimp only [q]; rw [abs_div, abs_neg, abs_of_pos hw]
      have hle := (div_le_iff₀ hw).mp (this.trans_le hqB)
      exact hle
    have hR2_le : rmin ≤ (1 + (max |a| |b|) ^ 2) * (Θ t 0) ^ 2 := by
      have h1' : rmin ≤ R2 (Θ t) := ht_min ⟨ht.1.le, ht.2.le⟩
      have hsq : (Θ t 1) ^ 2 ≤ (max |a| |b|) ^ 2 * (Θ t 0) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg (Θ t 1)) hb_le 2
        rw [sq_abs, mul_pow] at this; exact this
      unfold R2 at h1'; linarith
    have hw_sq : rmin / (1 + (max |a| |b|) ^ 2) ≤ (Θ t 0) ^ 2 :=
      (div_le_iff₀ (by positivity : 0 < 1 + (max |a| |b|) ^ 2)).mpr (by linarith)
    have hw_ge : wmin ≤ Θ t 0 := by
      rw [← Real.sqrt_sq hw.le]
      exact Real.sqrt_le_sqrt hw_sq
    exact ⟨hδ_val, hqa, hqb, hw_ge⟩
  have hδ_deriv : ∀ t ∈ Set.Ioo α β,
      ∃ dδ : ℝ, HasDerivAt δ dδ t ∧ |dδ| ≤ K * δ t := by
    intro t ht
    obtain ⟨hδ_val, hqa, hqb, hw_ge⟩ := hδ_eq t ht
    have hw : 0 < Θ t 0 := (hmid t ht).2.2
    have hδ_pos : 0 < δ t := hδ_val ▸ (hmid t ht).1
    have h1 := hderiv t ht 1
    have h0 := hderiv t ht 0
    have hdiv := h1.fun_div h0 (ne_of_gt hw)
    have hdδ := hdiv.const_add b
    refine ⟨((-grad a b f (Θ t) 1) * Θ t 0 - Θ t 1 * (-grad a b f (Θ t) 0)) / (Θ t 0) ^ 2, hdδ, ?_⟩
    set q := -(Θ t 1) / Θ t 0
    have hsimp : ((-grad a b f (Θ t) 1) * Θ t 0 - Θ t 1 * (-grad a b f (Θ t) 0)) / (Θ t 0) ^ 2 =
        -(grad a b f (Θ t) 1 + q * grad a b f (Θ t) 0) / Θ t 0 := by
      have hwne : Θ t 0 ≠ 0 := ne_of_gt hw
      dsimp only [q]; field_simp; ring
    rw [hsimp, abs_div, abs_neg, abs_of_pos hw]
    -- Bound grad 0 and grad 1 on [q, b] of length δ t
    have hθM : ‖Θ t‖ ≤ M := le_trans (hM0 t ⟨ht.1.le, ht.2.le⟩) (le_max_left _ _)
    have hr_bd : ∀ s ∈ Set.Icc a b, |realization (Θ t) s - f s| ≤ Mr := by
      intro s hs
      have h0' := le_trans (abs_coord_le_norm (Θ t) 0) hθM
      have h1' := le_trans (abs_coord_le_norm (Θ t) 1) hθM
      have h2' := le_trans (abs_coord_le_norm (Θ t) 2) hθM
      have h3' := le_trans (abs_coord_le_norm (Θ t) 3) hθM
      have hfs : |f s| ≤ Mf' := le_trans (by simpa [Real.norm_eq_abs] using hMf s hs) (le_max_left _ _)
      have hmax : |max (Θ t 0 * s + Θ t 1) 0| ≤ M * max |a| |b| + M := by
        rw [abs_of_nonneg (le_max_right _ _)]
        apply max_le _ (by positivity)
        calc Θ t 0 * s + Θ t 1 ≤ |Θ t 0| * |s| + |Θ t 1| := by
              rw [← abs_mul]; exact le_trans (le_abs_self _) (abs_add_le _ _)
          _ ≤ M * max |a| |b| + M := by gcongr; exact hsB s hs
      unfold realization
      calc |Θ t 2 * max (Θ t 0 * s + Θ t 1) 0 + Θ t 3 - f s|
          ≤ |Θ t 2| * |max (Θ t 0 * s + Θ t 1) 0| + |Θ t 3| + |f s| := by
            rw [← abs_mul]; linarith [abs_sub (Θ t 2 * max (Θ t 0 * s + Θ t 1) 0 + Θ t 3) (f s),
              abs_add_le (Θ t 2 * max (Θ t 0 * s + Θ t 1) 0) (Θ t 3)]
        _ ≤ M * (M * max |a| |b| + M) + M + Mf' := by gcongr
    have hm_eq : max a (min b q) = q := by rw [min_eq_right hqb.le, max_eq_right hqa.le]
    have hbq_eq : b - q = δ t := by dsimp only [δ, q]; ring
    have hg1_bd : |grad a b f (Θ t) 1| ≤ 2 * M * Mr * δ t := by
      rw [grad_1]
      have hint_res : IntervalIntegrable (fun s => realization (Θ t) s - f s) volume a b :=
        ((realization_continuous (Θ t)).continuousOn.sub hfc).intervalIntegrable_of_Icc hab.le
      rw [integral_mul_ind_pos_w hab.le hint_res hw]
      rw [show max a (min b (-Θ t 1 / Θ t 0)) = q from hm_eq]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hint_le : |∫ s in q..b, (realization (Θ t) s - f s)| ≤ Mr * δ t := by
        have hbd : ∀ s ∈ uIoc q b, ‖realization (Θ t) s - f s‖ ≤ Mr := fun s hs => by
          rw [uIoc_of_le hqb.le] at hs; rw [Real.norm_eq_abs]
          exact hr_bd s ⟨le_trans hqa.le hs.1.le, hs.2⟩
        have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        rw [Real.norm_eq_abs, hbq_eq, abs_of_pos hδ_pos] at this; exact this
      have hvM : |Θ t 2| ≤ M := le_trans (abs_coord_le_norm (Θ t) 2) hθM
      calc 2 * |Θ t 2| * |∫ s in q..b, (realization (Θ t) s - f s)|
          ≤ 2 * M * (Mr * δ t) := by gcongr
        _ = 2 * M * Mr * δ t := by ring
    have hg0_bd : |grad a b f (Θ t) 0| ≤ 2 * M * Mr * max |a| |b| * δ t := by
      rw [grad_0]
      have hint_s : IntervalIntegrable (fun s => (realization (Θ t) s - f s) * s) volume a b :=
        (((realization_continuous (Θ t)).continuousOn.sub hfc).mul continuousOn_id).intervalIntegrable_of_Icc hab.le
      rw [integral_mul_ind_pos_w hab.le hint_s hw]
      rw [show max a (min b (-Θ t 1 / Θ t 0)) = q from hm_eq]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hint_le : |∫ s in q..b, (realization (Θ t) s - f s) * s| ≤ Mr * max |a| |b| * δ t := by
        have hbd : ∀ s ∈ uIoc q b, ‖(realization (Θ t) s - f s) * s‖ ≤ Mr * max |a| |b| := fun s hs => by
          rw [uIoc_of_le hqb.le] at hs; rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hr_bd s ⟨le_trans hqa.le hs.1.le, hs.2⟩)
            (hsB s ⟨le_trans hqa.le hs.1.le, hs.2⟩) (abs_nonneg _) hMr_nn
        have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        rw [Real.norm_eq_abs, hbq_eq, abs_of_pos hδ_pos] at this; exact this
      have hvM : |Θ t 2| ≤ M := le_trans (abs_coord_le_norm (Θ t) 2) hθM
      calc 2 * |Θ t 2| * |∫ s in q..b, (realization (Θ t) s - f s) * s|
          ≤ 2 * M * (Mr * max |a| |b| * δ t) := by gcongr
        _ = 2 * M * Mr * max |a| |b| * δ t := by ring
    have hqB : |q| ≤ max |a| |b| := hsB q ⟨hqa.le, hqb.le⟩
    have hnum : |grad a b f (Θ t) 1 + q * grad a b f (Θ t) 0| ≤
        (2 * M * Mr * (1 + (max |a| |b|) ^ 2) + 1) * δ t := by
      calc |grad a b f (Θ t) 1 + q * grad a b f (Θ t) 0|
          ≤ |grad a b f (Θ t) 1| + |q| * |grad a b f (Θ t) 0| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ 2 * M * Mr * δ t + max |a| |b| * (2 * M * Mr * max |a| |b| * δ t) := by gcongr
        _ = 2 * M * Mr * (1 + (max |a| |b|) ^ 2) * δ t := by ring
        _ ≤ (2 * M * Mr * (1 + (max |a| |b|) ^ 2) + 1) * δ t := by nlinarith
    calc |grad a b f (Θ t) 1 + q * grad a b f (Θ t) 0| / Θ t 0
        ≤ ((2 * M * Mr * (1 + (max |a| |b|) ^ 2) + 1) * δ t) / wmin :=
          div_le_div₀ (by positivity) hnum hwmin hw_ge
      _ = K * δ t := by dsimp only [K]; ring
  set mid := (α + β) / 2
  have hmid_mem : mid ∈ Set.Ioo α β := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hδm_pos : 0 < δ mid := (hδ_eq mid hmid_mem).1 ▸ (hmid mid hmid_mem).1
  have hcont_δ : ContinuousOn δ (Set.Ioo α β) := by
    have hcont_0 : ContinuousOn (fun t => Θ t 0) (Set.Ioo α β) :=
      ((continuous_apply 0).continuousOn.comp hcont_Θ (mapsTo_univ _ _)).mono Ioo_subset_Icc_self
    have hcont_1 : ContinuousOn (fun t => Θ t 1) (Set.Ioo α β) :=
      ((continuous_apply 1).continuousOn.comp hcont_Θ (mapsTo_univ _ _)).mono Ioo_subset_Icc_self
    exact continuousOn_const.add (hcont_1.div hcont_0 fun t ht => ne_of_gt (hmid t ht).2.2)
  constructor
  · -- Show activeLen (Θ α) > 0 via antitone log(δ t) - K * t on (α, mid]
    have hlow : ∀ t ∈ Set.Ioo α mid, δ mid * Real.exp (-K * (mid - α)) ≤ activeLen a b (Θ t) := by
      intro t ht
      have hsub : Set.Icc t mid ⊆ Set.Ioo α β := fun x hx =>
        ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 hmid_mem.2⟩
      have hcont_log : ContinuousOn (fun x => Real.log (δ x) - K * x) (Set.Icc t mid) :=
        ((hcont_δ.mono hsub).log fun x hx => ne_of_gt ((hδ_eq x (hsub hx)).1 ▸ (hmid x (hsub hx)).1)).sub
          (continuousOn_const.mul continuousOn_id)
      have hanti : AntitoneOn (fun x => Real.log (δ x) - K * x) (Set.Icc t mid) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos
          (f' := fun x => deriv (fun y => Real.log (δ y) - K * y) x) (convex_Icc t mid) hcont_log
        · intro x hx; rw [interior_Icc] at hx
          have hx_Ioo : x ∈ Set.Ioo α β := hsub ⟨hx.1.le, hx.2.le⟩
          have hdδ := (hδ_deriv x hx_Ioo).choose_spec.1
          have hδx : 0 < δ x := (hδ_eq x hx_Ioo).1 ▸ (hmid x hx_Ioo).1
          have hlog : HasDerivAt (fun y => Real.log (δ y)) ((δ x)⁻¹ * (hδ_deriv x hx_Ioo).choose) x :=
            (Real.hasDerivAt_log (ne_of_gt hδx)).comp x hdδ
          have hd := hlog.fun_sub ((hasDerivAt_id' x).const_mul K)
          rw [hd.deriv]
          exact hd.hasDerivWithinAt
        · intro x hx; rw [interior_Icc] at hx
          have hx_Ioo : x ∈ Set.Ioo α β := hsub ⟨hx.1.le, hx.2.le⟩
          have hdδ := (hδ_deriv x hx_Ioo).choose_spec.1
          have hbd := (hδ_deriv x hx_Ioo).choose_spec.2
          have hδx : 0 < δ x := (hδ_eq x hx_Ioo).1 ▸ (hmid x hx_Ioo).1
          have hlog : HasDerivAt (fun y => Real.log (δ y)) ((δ x)⁻¹ * (hδ_deriv x hx_Ioo).choose) x :=
            (Real.hasDerivAt_log (ne_of_gt hδx)).comp x hdδ
          have hd := hlog.fun_sub ((hasDerivAt_id' x).const_mul K)
          rw [hd.deriv]
          have hd_le : (hδ_deriv x hx_Ioo).choose ≤ K * δ x := le_trans (le_abs_self _) hbd
          have hmul : (δ x)⁻¹ * (hδ_deriv x hx_Ioo).choose ≤ (δ x)⁻¹ * (K * δ x) := by gcongr
          have hcancel : (δ x)⁻¹ * (K * δ x) = K := by field_simp [ne_of_gt hδx]
          linarith
      have hle := hanti ⟨le_rfl, ht.2.le⟩ ⟨ht.2.le, le_rfl⟩ ht.2.le
      have hlog_le : Real.log (δ mid) + (-K * (mid - α)) ≤ Real.log (δ t) := by
        have : K * (mid - t) ≤ K * (mid - α) := by gcongr; exact ht.1.le
        linarith
      have hδt_pos : 0 < δ t := (hδ_eq t ⟨ht.1, lt_trans ht.2 hmid_mem.2⟩).1 ▸
        (hmid t ⟨ht.1, lt_trans ht.2 hmid_mem.2⟩).1
      rw [← (hδ_eq t ⟨ht.1, lt_trans ht.2 hmid_mem.2⟩).1, ← Real.exp_log hδt_pos,
          ← Real.exp_log hδm_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hlog_le
    have hcont_α : ContinuousWithinAt (fun t => activeLen a b (Θ t)) (Set.Ioo α mid) α := by
      have hcm : ContinuousOn (fun t => activeLen a b (Θ t)) (Set.Icc α mid) :=
        hcont_act.mono (fun x hx => ⟨hx.1, le_trans hx.2 hmid_mem.2.le⟩)
      exact (hcm α ⟨le_rfl, hmid_mem.1.le⟩).mono Ioo_subset_Icc_self
    have hne : (𝓝[Set.Ioo α mid] α).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT hmid_mem.1]; exact nhdsGT_neBot α
    have hge := ge_of_tendsto hcont_α (eventually_nhdsWithin_of_forall hlow)
    exact lt_of_lt_of_le (by positivity) hge
  · -- Show activeLen (Θ β) > 0 via monotone log(δ t) + K * t on [mid, β)
    have hlow : ∀ t ∈ Set.Ioo mid β, δ mid * Real.exp (-K * (β - mid)) ≤ activeLen a b (Θ t) := by
      intro t ht
      have hsub : Set.Icc mid t ⊆ Set.Ioo α β := fun x hx =>
        ⟨lt_of_lt_of_le hmid_mem.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩
      have hcont_log : ContinuousOn (fun x => Real.log (δ x) + K * x) (Set.Icc mid t) :=
        ((hcont_δ.mono hsub).log fun x hx => ne_of_gt ((hδ_eq x (hsub hx)).1 ▸ (hmid x (hsub hx)).1)).add
          (continuousOn_const.mul continuousOn_id)
      have hmono : MonotoneOn (fun x => Real.log (δ x) + K * x) (Set.Icc mid t) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun x => deriv (fun y => Real.log (δ y) + K * y) x) (convex_Icc mid t) hcont_log
        · intro x hx; rw [interior_Icc] at hx
          have hx_Ioo : x ∈ Set.Ioo α β := hsub ⟨hx.1.le, hx.2.le⟩
          have hdδ := (hδ_deriv x hx_Ioo).choose_spec.1
          have hδx : 0 < δ x := (hδ_eq x hx_Ioo).1 ▸ (hmid x hx_Ioo).1
          have hlog : HasDerivAt (fun y => Real.log (δ y)) ((δ x)⁻¹ * (hδ_deriv x hx_Ioo).choose) x :=
            (Real.hasDerivAt_log (ne_of_gt hδx)).comp x hdδ
          have hd := hlog.fun_add ((hasDerivAt_id' x).const_mul K)
          rw [hd.deriv]
          exact hd.hasDerivWithinAt
        · intro x hx; rw [interior_Icc] at hx
          have hx_Ioo : x ∈ Set.Ioo α β := hsub ⟨hx.1.le, hx.2.le⟩
          have hdδ := (hδ_deriv x hx_Ioo).choose_spec.1
          have hbd := (hδ_deriv x hx_Ioo).choose_spec.2
          have hδx : 0 < δ x := (hδ_eq x hx_Ioo).1 ▸ (hmid x hx_Ioo).1
          have hlog : HasDerivAt (fun y => Real.log (δ y)) ((δ x)⁻¹ * (hδ_deriv x hx_Ioo).choose) x :=
            (Real.hasDerivAt_log (ne_of_gt hδx)).comp x hdδ
          have hd := hlog.fun_add ((hasDerivAt_id' x).const_mul K)
          rw [hd.deriv]
          have hd_ge : -(K * δ x) ≤ (hδ_deriv x hx_Ioo).choose := by linarith [neg_abs_le (hδ_deriv x hx_Ioo).choose]
          have hmul : (δ x)⁻¹ * (-(K * δ x)) ≤ (δ x)⁻¹ * (hδ_deriv x hx_Ioo).choose := by gcongr
          have hcancel : (δ x)⁻¹ * (-(K * δ x)) = -K := by field_simp [ne_of_gt hδx]
          linarith
      have hle := hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
      have hlog_le : Real.log (δ mid) + (-K * (β - mid)) ≤ Real.log (δ t) := by
        have : K * (t - mid) ≤ K * (β - mid) := by gcongr; exact ht.2.le
        linarith
      have hδt_pos : 0 < δ t := (hδ_eq t ⟨lt_trans hmid_mem.1 ht.1, ht.2⟩).1 ▸
        (hmid t ⟨lt_trans hmid_mem.1 ht.1, ht.2⟩).1
      rw [← (hδ_eq t ⟨lt_trans hmid_mem.1 ht.1, ht.2⟩).1, ← Real.exp_log hδt_pos,
          ← Real.exp_log hδm_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hlog_le
    have hcont_β : ContinuousWithinAt (fun t => activeLen a b (Θ t)) (Set.Ioo mid β) β := by
      have hcm : ContinuousOn (fun t => activeLen a b (Θ t)) (Set.Icc mid β) :=
        hcont_act.mono (fun x hx => ⟨le_trans hmid_mem.1.le hx.1, hx.2⟩)
      exact (hcm β ⟨hmid_mem.2.le, le_rfl⟩).mono Ioo_subset_Icc_self
    have hne : (𝓝[Set.Ioo mid β] β).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT hmid_mem.2]; exact nhdsLT_neBot β
    have hge := ge_of_tendsto hcont_β (eventually_nhdsWithin_of_forall hlow)
    exact lt_of_lt_of_le (by positivity) hge

lemma no_zero_crossing_activeLen {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    {u τ : ℝ} (hu : 0 ≤ u) (huτ : u < τ)
    (hpos : ∀ t ∈ Set.Icc u τ, 0 < R2 (Θ t))
    (hsmall : ∀ t ∈ Set.Icc u τ, activeLen a b (Θ t) < b - a) :
    ¬ ((∃ t1 ∈ Set.Icc u τ, 0 < activeLen a b (Θ t1)) ∧
       (∃ t2 ∈ Set.Icc u τ, activeLen a b (Θ t2) = 0)) := by
  rintro ⟨⟨t1, ht1, h1pos⟩, ⟨t2, ht2, h2zero⟩⟩
  have hT : 0 ≤ τ := by linarith
  have hcont_Θ : ContinuousOn Θ (Set.Icc u τ) :=
    (traj_continuousOn hInt hEq hT).mono (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
  have hcont_act : ContinuousOn (fun t => activeLen a b (Θ t)) (Set.Icc u τ) :=
    (continuousOn_activeLen hab.le).comp hcont_Θ (fun t ht => hpos t ht)
  -- Helper: given an open interval (α, β) ⊆ [u, τ] with activeLen > 0 on (α, β),
  -- both endpoints have activeLen > 0!
  have hno_end : ∀ α β : ℝ, u ≤ α → α < β → β ≤ τ →
      (∀ t ∈ Set.Ioo α β, 0 < activeLen a b (Θ t)) →
      0 < activeLen a b (Θ α) ∧ 0 < activeLen a b (Θ β) := by
    intro α β huα hαβ hβτ hgt
    have hsub : Set.Icc α β ⊆ Set.Icc u τ := fun x hx => ⟨le_trans huα hx.1, le_trans hx.2 hβτ⟩
    have hne0 : ∀ t ∈ Set.Ioo α β, Θ t 0 ≠ 0 := by
      intro t ht hw0
      have h1 := hgt t ht
      have h2 := hsmall t (hsub ⟨ht.1.le, ht.2.le⟩)
      unfold activeLen at h1 h2
      rw [hw0] at h1 h2
      simp only [lt_self_iff_false, ↓reduceIte] at h1 h2
      split_ifs at h1 h2 <;> linarith
    have hcont_w : ContinuousOn (fun t => Θ t 0) (Set.Ioo α β) :=
      ((continuous_apply 0).continuousOn.comp hcont_Θ (mapsTo_univ _ _)).mono
        (fun x hx => hsub ⟨hx.1.le, hx.2.le⟩)
    set m0 := (α + β) / 2
    have hm0 : m0 ∈ Set.Ioo α β := ⟨by dsimp [m0]; linarith, by dsimp [m0]; linarith⟩
    rcases lt_or_gt_of_ne (hne0 m0 hm0) with hw_neg | hw_pos
    · -- Θ t 0 < 0 on all of (α, β): reflect via flipX!
      have hall_neg : ∀ t ∈ Set.Ioo α β, Θ t 0 < 0 := by
        intro t ht
        by_contra h; push Not at h
        have hpos_t : 0 < Θ t 0 := lt_of_le_of_ne h (Ne.symm (hne0 t ht))
        rcases le_total t m0 with htm | hmt
        · have hsub' : Set.Icc t m0 ⊆ Set.Ioo α β := fun x hx => ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 hm0.2⟩
          have hivt := intermediate_value_Icc' htm (hcont_w.mono hsub') ⟨hw_neg.le, hpos_t.le⟩
          obtain ⟨c, hc, hc0⟩ := hivt
          exact hne0 c (hsub' hc) hc0
        · have hsub' : Set.Icc m0 t ⊆ Set.Ioo α β := fun x hx => ⟨lt_of_lt_of_le hm0.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩
          have hivt := intermediate_value_Icc hmt (hcont_w.mono hsub') ⟨hw_neg.le, hpos_t.le⟩
          obtain ⟨c, hc, hc0⟩ := hivt
          exact hne0 c (hsub' hc) hc0
      have hfc_neg : ContinuousOn (fun s => f (-s)) (Set.Icc (-b) (-a)) :=
        hfc.comp continuousOn_neg (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      obtain ⟨hInt', hEq'⟩ := flipX_traj hInt hEq
      have hres := no_zero_endpoint_pos_w (a := -b) (b := -a) (by linarith) hfc_neg hInt' hEq'
        (by linarith : 0 ≤ α) hαβ
        (fun t ht => by rw [flipX_R2]; exact hpos t (hsub ht))
        (fun t ht => by
          rw [flipX_activeLen hab.le]
          refine ⟨hgt t ht, ?_, ?_⟩
          · have := hsmall t (hsub ⟨ht.1.le, ht.2.le⟩); linarith
          · simp only [flipX, Matrix.cons_val_zero]; linarith [hall_neg t ht])
      simpa [flipX_activeLen hab.le] using hres
    · have hall_pos : ∀ t ∈ Set.Ioo α β, 0 < Θ t 0 := by
        intro t ht
        by_contra h; push Not at h
        have hneg_t : Θ t 0 < 0 := lt_of_le_of_ne h (hne0 t ht)
        rcases le_total t m0 with htm | hmt
        · have hsub' : Set.Icc t m0 ⊆ Set.Ioo α β := fun x hx => ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 hm0.2⟩
          have hivt := intermediate_value_Icc htm (hcont_w.mono hsub') ⟨hneg_t.le, hw_pos.le⟩
          obtain ⟨c, hc, hc0⟩ := hivt
          exact hne0 c (hsub' hc) hc0
        · have hsub' : Set.Icc m0 t ⊆ Set.Ioo α β := fun x hx => ⟨lt_of_lt_of_le hm0.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩
          have hivt := intermediate_value_Icc' hmt (hcont_w.mono hsub') ⟨hneg_t.le, hw_pos.le⟩
          obtain ⟨c, hc, hc0⟩ := hivt
          exact hne0 c (hsub' hc) hc0
      exact no_zero_endpoint_pos_w hab hfc hInt hEq (by linarith) hαβ
        (fun t ht => hpos t (hsub ht))
        (fun t ht => ⟨hgt t ht, hsmall t (hsub ⟨ht.1.le, ht.2.le⟩), hall_pos t ht⟩)
  -- Compare t1 and t2 to extract a first/last zero!
  have hne12 : t1 ≠ t2 := by intro h; rw [h, h2zero] at h1pos; exact lt_irrefl 0 h1pos
  rcases lt_or_gt_of_ne hne12 with h12 | h21
  · set Z := {t ∈ Set.Icc t1 t2 | activeLen a b (Θ t) = 0}
    have hZ_ne : Z.Nonempty := ⟨t2, ⟨h12.le, le_rfl⟩, h2zero⟩
    have hZ_bdd : BddBelow Z := ⟨t1, fun t ht => ht.1.1⟩
    set t0 := sInf Z
    have ht0_mem : t0 ∈ Set.Icc t1 t2 :=
      ⟨le_csInf hZ_ne fun t ht => ht.1.1, csInf_le hZ_bdd ⟨⟨h12.le, le_rfl⟩, h2zero⟩⟩
    have hZ_closed : IsClosed Z := by
      have hc : ContinuousOn (fun t => activeLen a b (Θ t)) (Set.Icc t1 t2) :=
        hcont_act.mono (fun x hx => ⟨le_trans ht1.1 hx.1, le_trans hx.2 ht2.2⟩)
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have ht0_in : t0 ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have ht0_zero : activeLen a b (Θ t0) = 0 := ht0_in.2
    have ht1_lt : t1 < t0 := lt_of_le_of_ne ht0_mem.1 (by intro h; rw [h, ht0_zero] at h1pos; exact lt_irrefl 0 h1pos)
    have hgt_open : ∀ t ∈ Set.Ioo t1 t0, 0 < activeLen a b (Θ t) := by
      intro t ht
      have hnn : 0 ≤ activeLen a b (Θ t) := by
        unfold activeLen; split_ifs with hw hwn hb1
        · have : max a (min b (-Θ t 1 / Θ t 0)) ≤ b := max_le hab.le (min_le_left _ _); linarith
        · have : a ≤ max a (min b (-Θ t 1 / Θ t 0)) := le_max_left _ _; linarith
        · linarith
        · exact le_rfl
      refine lt_of_le_of_ne hnn ?_
      intro heq
      have hmemZ : t ∈ Z := ⟨⟨ht.1.le, le_trans ht.2.le ht0_mem.2⟩, heq.symm⟩
      exact not_lt_of_ge (csInf_le hZ_bdd hmemZ) ht.2
    have hres := hno_end t1 t0 ht1.1 ht1_lt (le_trans ht0_mem.2 ht2.2) hgt_open
    linarith [hres.2]
  · set Z := {t ∈ Set.Icc t2 t1 | activeLen a b (Θ t) = 0}
    have hZ_ne : Z.Nonempty := ⟨t2, ⟨le_rfl, h21.le⟩, h2zero⟩
    have hZ_bdd : BddAbove Z := ⟨t1, fun t ht => ht.1.2⟩
    set t0 := sSup Z
    have ht0_mem : t0 ∈ Set.Icc t2 t1 :=
      ⟨le_csSup hZ_bdd ⟨⟨le_rfl, h21.le⟩, h2zero⟩, csSup_le hZ_ne fun t ht => ht.1.2⟩
    have hZ_closed : IsClosed Z := by
      have hc : ContinuousOn (fun t => activeLen a b (Θ t)) (Set.Icc t2 t1) :=
        hcont_act.mono (fun x hx => ⟨le_trans ht2.1 hx.1, le_trans hx.2 ht1.2⟩)
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have ht0_in : t0 ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
    have ht0_zero : activeLen a b (Θ t0) = 0 := ht0_in.2
    have ht0_lt : t0 < t1 := lt_of_le_of_ne ht0_mem.2 (by intro h; rw [← h, ht0_zero] at h1pos; exact lt_irrefl 0 h1pos)
    have hgt_open : ∀ t ∈ Set.Ioo t0 t1, 0 < activeLen a b (Θ t) := by
      intro t ht
      have hnn : 0 ≤ activeLen a b (Θ t) := by
        unfold activeLen; split_ifs with hw hwn hb1
        · have : max a (min b (-Θ t 1 / Θ t 0)) ≤ b := max_le hab.le (min_le_left _ _); linarith
        · have : a ≤ max a (min b (-Θ t 1 / Θ t 0)) := le_max_left _ _; linarith
        · linarith
        · exact le_rfl
      refine lt_of_le_of_ne hnn ?_
      intro heq
      have hmemZ : t ∈ Z := ⟨⟨le_trans ht0_mem.1 ht.1.le, ht.2.le⟩, heq.symm⟩
      exact not_lt_of_ge (le_csSup hZ_bdd hmemZ) ht.1
    have hres := hno_end t0 t1 (le_trans ht2.1 ht0_mem.1) ht0_lt ht1.2 hgt_open
    linarith [hres.1]

/-! ### Section 6: Right-Endpoint Lyapunov Bound (`w > 0, v > 0`) & Sign-Change Lemma -/

lemma right_endpoint_grad_formulas {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (θ : Fin 4 → ℝ)
    (hw : 0 < θ 0) (hqa : a < -(θ 1) / θ 0) (hqb : -(θ 1) / θ 0 < b) :
    let q := -(θ 1) / θ 0
    let δ := b - q
    let η := f b - θ 3
    let rf := fun s => f s - f b
    grad a b f θ 2 =
      2 * θ 0 * (θ 2 * θ 0 * δ ^ 3 / 3 - η * δ ^ 2 / 2 - ∫ s in q..b, rf s * (s - q)) ∧
    grad a b f θ 1 + q * grad a b f θ 0 =
      2 * θ 2 * (θ 2 * θ 0 * δ ^ 2 * (1 + q * b - q * δ / 3) / 2 -
        η * δ * (1 + q * b - q * δ / 2) - ∫ s in q..b, rf s * (1 + q * s)) ∧
    grad a b f θ 3 =
      2 * (θ 2 * θ 0 * δ ^ 2 / 2 + (b - a) * θ 3 - ∫ s in a..b, f s) := by
  intro q δ η rf
  have hwne : θ 0 ≠ 0 := ne_of_gt hw
  have hqb_le : q ≤ b := hqb.le
  have hqa_le : a ≤ q := hqa.le
  have hqmem : q ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact ⟨hqa_le, hqb_le⟩
  have hmax_eq : max a (min b q) = q := by rw [min_eq_right hqb_le, max_eq_right hqa_le]
  have hres_on_qb : ∀ s ∈ uIcc q b, realization θ s - f s = θ 2 * θ 0 * (s - q) - η - rf s := by
    intro s hs; rw [uIcc_of_le hqb_le] at hs
    have hpos : 0 ≤ θ 0 * s + θ 1 := by
      have : -θ 1 ≤ θ 0 * s := (div_le_iff₀' hw).mp hs.1
      linarith
    unfold realization; rw [max_eq_left hpos]
    have hmul : θ 0 * (s - q) = θ 0 * s + θ 1 := by dsimp only [q]; field_simp; ring
    rw [← hmul]; dsimp only [η, rf]; ring
  have hrf_cont : ContinuousOn rf (Set.Icc q b) :=
    (hfc.mono (fun s hs => ⟨le_trans hqa_le hs.1, hs.2⟩)).sub continuousOn_const
  -- Elementary polynomial integrals on [q, b]
  have int_u1 : ∫ s in q..b, (s - q) = δ ^ 2 / 2 := by
    have i1 : IntervalIntegrable (fun s : ℝ => s) volume q b := Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun _ : ℝ => q) volume q b := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_sub i1 i2, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; dsimp only [δ]; ring
  have int_u2 : ∫ s in q..b, (s - q) ^ 2 = δ ^ 3 / 3 := by
    have hpoly : ∀ s : ℝ, (s - q) ^ 2 = s ^ 2 - 2 * q * s + q ^ 2 := fun s => by ring
    simp_rw [hpoly]
    have i1 : IntervalIntegrable (fun s : ℝ => s ^ 2) volume q b := Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun s : ℝ => 2 * q * s) volume q b := Continuous.intervalIntegrable (by fun_prop) _ _
    have i3 : IntervalIntegrable (fun _ : ℝ => q ^ 2) volume q b := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, integral_pow, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; dsimp only [δ]; ring
  have int_us : ∫ s in q..b, (s - q) * (1 + q * s) = δ ^ 2 * (1 + q * b - q * δ / 3) / 2 := by
    have hpoly : ∀ s : ℝ, (s - q) * (1 + q * s) = q * s ^ 2 + (1 - q ^ 2) * s - q := fun s => by ring
    simp_rw [hpoly]
    have i1 : IntervalIntegrable (fun s : ℝ => q * s ^ 2) volume q b := Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun s : ℝ => (1 - q ^ 2) * s) volume q b := Continuous.intervalIntegrable (by fun_prop) _ _
    have i3 : IntervalIntegrable (fun _ : ℝ => q) volume q b := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; dsimp only [δ]; ring
  have int_1s : ∫ s in q..b, (1 + q * s) = δ * (1 + q * b - q * δ / 2) := by
    have i1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume q b := Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun s : ℝ => q * s) volume q b := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]; dsimp only [δ]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- Formula for grad 2
    rw [grad_2]
    have hint : IntervalIntegrable (fun s => (realization θ s - f s) * max (θ 0 * s + θ 1) 0) volume a b :=
      (((realization_continuous θ).continuousOn.sub hfc).mul (by fun_prop)).intervalIntegrable_of_Icc hab.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left hqmem)) (hint.mono_set (uIcc_subset_uIcc_right hqmem))]
    have hzero : ∫ s in a..q, (realization θ s - f s) * max (θ 0 * s + θ 1) 0 = 0 := by
      have hcon : ∫ s in a..q, (realization θ s - f s) * max (θ 0 * s + θ 1) 0 = ∫ _ in a..q, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs; dsimp only; rw [uIcc_of_le hqa_le] at hs
        have hle : θ 0 * s + θ 1 ≤ 0 := by
          have : θ 0 * s ≤ -θ 1 := (le_div_iff₀' hw).mp hs.2
          linarith
        rw [max_eq_right hle, mul_zero]
      rw [hcon, intervalIntegral.integral_zero]
    rw [hzero, zero_add]
    have hmain : ∫ s in q..b, (realization θ s - f s) * max (θ 0 * s + θ 1) 0 =
        θ 0 * ∫ s in q..b, (θ 2 * θ 0 * (s - q) ^ 2 - η * (s - q) - rf s * (s - q)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs; dsimp only
      have hpos : 0 ≤ θ 0 * s + θ 1 := by
        rw [uIcc_of_le hqb_le] at hs
        have : -θ 1 ≤ θ 0 * s := (div_le_iff₀' hw).mp hs.1
        linarith
      rw [hres_on_qb s hs, max_eq_left hpos]
      have hmul : θ 0 * (s - q) = θ 0 * s + θ 1 := by dsimp only [q]; field_simp; ring
      rw [← hmul]; ring
    rw [hmain]
    have j1 : IntervalIntegrable (fun s : ℝ => θ 2 * θ 0 * (s - q) ^ 2) volume q b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have j2 : IntervalIntegrable (fun s : ℝ => η * (s - q)) volume q b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have j3 : IntervalIntegrable (fun s : ℝ => rf s * (s - q)) volume q b :=
      (hrf_cont.mul (continuousOn_id.sub continuousOn_const)).intervalIntegrable_of_Icc hqb_le
    rw [intervalIntegral.integral_sub (j1.sub j2) j3, intervalIntegral.integral_sub j1 j2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_u2, int_u1]
    ring
  · -- Formula for grad 1 + q * grad 0
    rw [grad_1, grad_0]
    have h1 : (∫ s in a..b, (realization θ s - f s) * (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0)) =
        ∫ s in max a (min b (-θ 1 / θ 0))..b, (realization θ s - f s) :=
      integral_mul_ind_pos_w hab.le
        (((realization_continuous θ).continuousOn.sub hfc).intervalIntegrable_of_Icc hab.le) hw
    have h0 : (∫ s in a..b, (realization θ s - f s) * s * (if 0 < θ 0 * s + θ 1 then (1 : ℝ) else 0)) =
        ∫ s in max a (min b (-θ 1 / θ 0))..b, (realization θ s - f s) * s :=
      integral_mul_ind_pos_w hab.le
        ((((realization_continuous θ).continuousOn.sub hfc).mul continuousOn_id).intervalIntegrable_of_Icc hab.le) hw
    rw [h1, h0, show max a (min b (-θ 1 / θ 0)) = q from hmax_eq]
    have k1 : IntervalIntegrable (fun s => realization θ s - f s) volume q b :=
      ((realization_continuous θ).continuousOn.sub hfc |>.mono
        (fun s hs => ⟨le_trans hqa_le hs.1, hs.2⟩)).intervalIntegrable_of_Icc hqb_le
    have k0 : IntervalIntegrable (fun s => (realization θ s - f s) * s) volume q b :=
      ((((realization_continuous θ).continuousOn.sub hfc).mul continuousOn_id).mono
        (fun s hs => ⟨le_trans hqa_le hs.1, hs.2⟩)).intervalIntegrable_of_Icc hqb_le
    have hcomb : 2 * θ 2 * (∫ s in q..b, (realization θ s - f s)) +
        q * (2 * θ 2 * (∫ s in q..b, (realization θ s - f s) * s)) =
        2 * θ 2 * ∫ s in q..b, (realization θ s - f s) * (1 + q * s) := by
      have hrw : q * (2 * θ 2 * ∫ s in q..b, (realization θ s - f s) * s) =
          2 * θ 2 * ∫ s in q..b, q * ((realization θ s - f s) * s) := by
        rw [intervalIntegral.integral_const_mul]; ring
      rw [hrw, ← mul_add, ← intervalIntegral.integral_add k1 (k0.const_mul q)]
      congr 1
      apply intervalIntegral.integral_congr
      intro s _; dsimp only; ring
    rw [hcomb]
    have hrew : ∫ s in q..b, (realization θ s - f s) * (1 + q * s) =
        ∫ s in q..b, (θ 2 * θ 0 * ((s - q) * (1 + q * s)) - η * (1 + q * s) - rf s * (1 + q * s)) := by
      apply intervalIntegral.integral_congr
      intro s hs; dsimp only; rw [hres_on_qb s hs]; ring
    rw [hrew]
    have j1 : IntervalIntegrable (fun s : ℝ => θ 2 * θ 0 * ((s - q) * (1 + q * s))) volume q b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have j2 : IntervalIntegrable (fun s : ℝ => η * (1 + q * s)) volume q b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have j3 : IntervalIntegrable (fun s : ℝ => rf s * (1 + q * s)) volume q b :=
      (hrf_cont.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_id))).intervalIntegrable_of_Icc hqb_le
    rw [intervalIntegral.integral_sub (j1.sub j2) j3, intervalIntegral.integral_sub j1 j2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_us, int_1s]
    ring
  · -- Formula for grad 3
    rw [grad_3]
    have i_max : IntervalIntegrable (fun s => θ 2 * max (θ 0 * s + θ 1) 0) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i_c : IntervalIntegrable (fun _ : ℝ => θ 3) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i_f : IntervalIntegrable f volume a b := hfc.intervalIntegrable_of_Icc hab.le
    unfold realization
    rw [intervalIntegral.integral_sub (i_max.add i_c) i_f, intervalIntegral.integral_add i_max i_c,
        intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (i_max.mono_set (uIcc_subset_uIcc_left hqmem)) (i_max.mono_set (uIcc_subset_uIcc_right hqmem))]
    have hzero : ∫ s in a..q, θ 2 * max (θ 0 * s + θ 1) 0 = 0 := by
      have hcon : ∫ s in a..q, θ 2 * max (θ 0 * s + θ 1) 0 = ∫ _ in a..q, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs; dsimp only; rw [uIcc_of_le hqa_le] at hs
        have hle : θ 0 * s + θ 1 ≤ 0 := by
          have : θ 0 * s ≤ -θ 1 := (le_div_iff₀' hw).mp hs.2
          linarith
        rw [max_eq_right hle, mul_zero]
      rw [hcon, intervalIntegral.integral_zero]
    have hpos_int : ∫ s in q..b, θ 2 * max (θ 0 * s + θ 1) 0 = θ 2 * θ 0 * δ ^ 2 / 2 := by
      have hcon : ∫ s in q..b, θ 2 * max (θ 0 * s + θ 1) 0 = ∫ s in q..b, (θ 2 * θ 0) * (s - q) := by
        apply intervalIntegral.integral_congr
        intro s hs; dsimp only; rw [uIcc_of_le hqb_le] at hs
        have hge : 0 ≤ θ 0 * s + θ 1 := by
          have : -θ 1 ≤ θ 0 * s := (div_le_iff₀' hw).mp hs.1
          linarith
        rw [max_eq_left hge]
        have hmul : θ 0 * (s - q) = θ 0 * s + θ 1 := by dsimp only [q]; field_simp; ring
        rw [← hmul]; ring
      rw [hcon, intervalIntegral.integral_const_mul, int_u1]; ring
    rw [hzero, zero_add, hpos_int]

lemma right_endpoint_kappa_exists (b : ℝ) :
    let κ := 7 / (12 * (1 + b ^ 2) ^ 2)
    ∃ ε0 > 0, ∀ δ ∈ Set.Icc 0 ε0,
      2 / (1 + (b - δ) ^ 2) - 4 * κ * (1 + (b - δ) * b - (b - δ) * δ / 2) ≤ 0 ∧
      -(4 / 3) / (1 + (b - δ) ^ 2) + 2 * κ * (1 + (b - δ) * b - (b - δ) * δ / 3) ≤
        -(1 / (12 * (1 + b ^ 2))) := by
  intro κ
  set cb : ℝ → ℝ := fun δ => 2 / (1 + (b - δ) ^ 2) - 4 * κ * (1 + (b - δ) * b - (b - δ) * δ / 2)
  set cx : ℝ → ℝ := fun δ => -(4 / 3) / (1 + (b - δ) ^ 2) + 2 * κ * (1 + (b - δ) * b - (b - δ) * δ / 3)
  have h1b : (0 : ℝ) < 1 + b ^ 2 := by positivity
  have hcb0 : cb 0 = -(1 / (3 * (1 + b ^ 2))) := by
    dsimp only [cb, κ]; field_simp; ring
  have hcx0 : cx 0 = -(1 / (6 * (1 + b ^ 2))) := by
    dsimp only [cx, κ]; field_simp; ring
  have hcb_cont : ContinuousAt cb 0 := by
    dsimp only [cb]
    have hne : 1 + (b - (0 : ℝ)) ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hcx_cont : ContinuousAt cx 0 := by
    dsimp only [cx]
    have hne : 1 + (b - (0 : ℝ)) ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have hcb_lt : cb 0 < 0 := by rw [hcb0]; exact neg_lt_zero.mpr (by positivity)
  have hcx_lt : cx 0 < -(1 / (12 * (1 + b ^ 2))) := by
    rw [hcx0]
    have : 1 / (12 * (1 + b ^ 2)) < 1 / (6 * (1 + b ^ 2)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  obtain ⟨r1, hr1, h1⟩ := Metric.continuousAt_iff.mp hcb_cont (-cb 0) (by linarith)
  obtain ⟨r2, hr2, h2⟩ := Metric.continuousAt_iff.mp hcx_cont (-(1 / (12 * (1 + b ^ 2))) - cx 0) (by linarith)
  refine ⟨min (r1 / 2) (r2 / 2), lt_min (half_pos hr1) (half_pos hr2), fun δ hδ => ?_⟩
  have hδ1 : dist δ 0 < r1 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1]
    linarith [le_trans hδ.2 (min_le_left _ _)]
  have hδ2 : dist δ 0 < r2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1]
    linarith [le_trans hδ.2 (min_le_right _ _)]
  have hc1 := h1 hδ1; rw [Real.dist_eq] at hc1
  have hc2 := h2 hδ2; rw [Real.dist_eq] at hc2
  change cb δ ≤ 0 ∧ cx δ ≤ -(1 / (12 * (1 + b ^ 2)))
  exact ⟨by linarith [(abs_lt.mp hc1).2], by linarith [(abs_lt.mp hc2).2]⟩

lemma eta_sign_split_up {u τ : ℝ} (huτ : u < τ) {η η' : ℝ → ℝ}
    (hcont : ContinuousOn η (Set.Icc u τ))
    (hderiv : ∀ t ∈ Set.Ioo u τ, HasDerivAt η (η' t) t)
    (hcross : ∀ t ∈ Set.Ioo u τ, η t = 0 → 0 < η' t) :
    ∃ tstar ∈ Set.Icc u τ, (∀ t ∈ Set.Ioo u tstar, η t ≤ 0) ∧ (∀ t ∈ Set.Ioo tstar τ, 0 ≤ η t) := by
  set S := {t ∈ Set.Icc u τ | 0 < η t}
  by_cases hS : S.Nonempty
  · set tstar := sInf S
    have hbdd : BddBelow S := ⟨u, fun t ht => ht.1.1⟩
    have htstar_mem : tstar ∈ Set.Icc u τ := by
      rcases hS with ⟨t0, ht0⟩
      exact ⟨le_csInf ⟨t0, ht0⟩ fun t ht => ht.1.1, le_trans (csInf_le hbdd ht0) ht0.1.2⟩
    refine ⟨tstar, htstar_mem, ?_, ?_⟩
    · intro t ht
      by_contra h; push Not at h
      exact not_lt_of_ge (csInf_le hbdd ⟨⟨ht.1.le, le_trans ht.2.le htstar_mem.2⟩, h⟩) ht.2
    · intro t2 ht2
      by_contra hneg; push Not at hneg
      obtain ⟨t1, ht1S, ht1_lt⟩ := exists_lt_of_csInf_lt hS ht2.1
      set Z := {t ∈ Set.Icc t1 t2 | η t ≤ 0}
      have hZ_ne : Z.Nonempty := ⟨t2, ⟨ht1_lt.le, le_rfl⟩, hneg.le⟩
      have hZ_bdd : BddBelow Z := ⟨t1, fun t ht => ht.1.1⟩
      have hZ_closed : IsClosed Z := by
        have hc : ContinuousOn η (Set.Icc t1 t2) :=
          hcont.mono (fun x hx => ⟨le_trans ht1S.1.1 hx.1, le_trans hx.2 ht2.2.le⟩)
        exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      set t0 := sInf Z
      have ht0_in : t0 ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
      have ht0_le : η t0 ≤ 0 := ht0_in.2
      have ht1_lt_t0 : t1 < t0 :=
        lt_of_le_of_ne ht0_in.1.1 (by intro h; rw [← h] at ht0_le; linarith [ht1S.2])
      have ht0_Ioo : t0 ∈ Set.Ioo u τ :=
        ⟨lt_of_le_of_lt ht1S.1.1 ht1_lt_t0, lt_of_le_of_lt ht0_in.1.2 ht2.2⟩
      have hpos_left : ∀ x ∈ Set.Ioo t1 t0, 0 < η x := by
        intro x hx; by_contra hle; push Not at hle
        exact not_lt_of_ge (csInf_le hZ_bdd ⟨⟨hx.1.le, le_trans hx.2.le ht0_in.1.2⟩, hle⟩) hx.2
      have ht0_ge : 0 ≤ η t0 := by
        have hcm : ContinuousOn η (Set.Icc t1 t0) :=
          hcont.mono (fun x hx => ⟨le_trans ht1S.1.1 hx.1, le_trans hx.2 (le_trans ht0_in.1.2 ht2.2.le)⟩)
        have hct : ContinuousWithinAt η (Set.Ioo t1 t0) t0 :=
          (hcm t0 ⟨ht1_lt_t0.le, le_rfl⟩).mono Ioo_subset_Icc_self
        have hne : (𝓝[Set.Ioo t1 t0] t0).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT ht1_lt_t0]; exact nhdsLT_neBot t0
        exact ge_of_tendsto hct (eventually_nhdsWithin_of_forall fun x hx => (hpos_left x hx).le)
      have ht0_zero : η t0 = 0 := le_antisymm ht0_le ht0_ge
      have hslope_le : η' t0 ≤ 0 := by
        have hd := hasDerivAt_iff_tendsto_slope.mp (hderiv t0 ht0_Ioo)
        have hne : (𝓝[Set.Ioo t1 t0] t0).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT ht1_lt_t0]; exact nhdsLT_neBot t0
        have htend : Tendsto (slope η t0) (𝓝[Set.Ioo t1 t0] t0) (𝓝 (η' t0)) :=
          hd.mono_left (nhdsWithin_mono t0 fun x hx => ne_of_lt hx.2)
        apply le_of_tendsto htend
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [slope_def_field, ht0_zero, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos (hpos_left x hx).le (sub_nonpos.mpr hx.2.le)
      linarith [hcross t0 ht0_Ioo ht0_zero]
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    refine ⟨τ, ⟨huτ.le, le_rfl⟩, fun t ht => ?_, fun t ht => by linarith [ht.1, ht.2]⟩
    by_contra h; push Not at h
    have : t ∈ S := ⟨⟨ht.1.le, ht.2.le⟩, h⟩
    rw [hS] at this; exact this

lemma eta_sign_split_down {u τ : ℝ} (huτ : u < τ) {η η' : ℝ → ℝ}
    (hcont : ContinuousOn η (Set.Icc u τ))
    (hderiv : ∀ t ∈ Set.Ioo u τ, HasDerivAt η (η' t) t)
    (hcross : ∀ t ∈ Set.Ioo u τ, η t = 0 → η' t < 0) :
    ∃ tstar ∈ Set.Icc u τ, (∀ t ∈ Set.Ioo u tstar, 0 ≤ η t) ∧ (∀ t ∈ Set.Ioo tstar τ, η t ≤ 0) := by
  have hres := eta_sign_split_up huτ hcont.neg
    (fun t ht => (hderiv t ht).neg)
    (fun t ht h0 => by
      have h0' : η t = 0 := neg_eq_zero.mp h0
      linarith [hcross t ht h0'])
  rcases hres with ⟨tstar, htstar, h1, h2⟩
  refine ⟨tstar, htstar, fun t ht => ?_, fun t ht => ?_⟩
  · have := h1 t ht; change -(η t) ≤ 0 at this; linarith
  · have := h2 t ht; change 0 ≤ -(η t) at this; linarith

lemma rf_integral_linear_le {a b q Lr : ℝ} (hqa : a < q) (hqb : q < b) {f : ℝ → ℝ}
    (hrf_bound : ∀ s ∈ Set.Icc a b, |f s - f b| ≤ Lr * (b - s)) :
    |∫ s in q..b, (f s - f b) * (s - q)| ≤ Lr * (b - q) ^ 3 / 6 := by
  have hint_rhs : IntervalIntegrable (fun s => Lr * (b - s) * (s - q)) volume q b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hpt : ∀ s ∈ Set.Ioc q b, ‖(f s - f b) * (s - q)‖ ≤ Lr * (b - s) * (s - q) := by
    intro s hs
    have hsq : 0 ≤ s - q := sub_nonneg.mpr hs.1.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsq]
    have hb1 := hrf_bound s ⟨le_trans hqa.le hs.1.le, hs.2⟩
    exact mul_le_mul_of_nonneg_right hb1 hsq
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hqb.le
    (Filter.Eventually.of_forall hpt) hint_rhs
  rw [Real.norm_eq_abs] at hnorm
  have heval : ∫ s in q..b, Lr * (b - s) * (s - q) = Lr * (b - q) ^ 3 / 6 := by
    have hpoly : ∀ s : ℝ, Lr * (b - s) * (s - q) = (-Lr) * s ^ 2 + (Lr * (b + q)) * s + (-Lr * b * q) :=
      fun s => by ring
    simp_rw [hpoly]
    have i1 : IntervalIntegrable (fun s : ℝ => (-Lr) * s ^ 2) volume q b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun s : ℝ => (Lr * (b + q)) * s) volume q b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i3 : IntervalIntegrable (fun _ : ℝ => -Lr * b * q) volume q b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_id, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  linarith

lemma rf_integral_weight_le {a b q Lr : ℝ} (hqa : a < q) (hqb : q < b) (hLr_nn : 0 ≤ Lr)
    {f : ℝ → ℝ} (hrf_bound : ∀ s ∈ Set.Icc a b, |f s - f b| ≤ Lr * (b - s)) :
    |∫ s in q..b, (f s - f b) * (1 + q * s)| ≤ (1 + (max |a| |b|) ^ 2) * Lr * (b - q) ^ 2 / 2 := by
  set Pab := 1 + (max |a| |b|) ^ 2
  have hint_rhs : IntervalIntegrable (fun s => Pab * Lr * (b - s)) volume q b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hqB : |q| ≤ max |a| |b| := by
    rw [abs_le]
    exact ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) hqa.le,
           le_trans hqb.le (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
  have hpt : ∀ s ∈ Set.Ioc q b, ‖(f s - f b) * (1 + q * s)‖ ≤ Pab * Lr * (b - s) := by
    intro s hs
    have hsIcc : s ∈ Set.Icc a b := ⟨le_trans hqa.le hs.1.le, hs.2⟩
    have hsB : |s| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) hsIcc.1,
             le_trans hsIcc.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
    have h1qs : |1 + q * s| ≤ Pab := by
      calc |1 + q * s| ≤ |1| + |q * s| := abs_add_le _ _
        _ = 1 + |q| * |s| := by rw [abs_one, abs_mul]
        _ ≤ 1 + max |a| |b| * max |a| |b| := by gcongr
        _ = Pab := by dsimp only [Pab]; ring
    rw [Real.norm_eq_abs, abs_mul]
    calc |f s - f b| * |1 + q * s| ≤ (Lr * (b - s)) * Pab :=
          mul_le_mul (hrf_bound s hsIcc) h1qs (abs_nonneg _)
            (mul_nonneg hLr_nn (sub_nonneg.mpr hs.2))
      _ = Pab * Lr * (b - s) := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le hqb.le
    (Filter.Eventually.of_forall hpt) hint_rhs
  rw [Real.norm_eq_abs] at hnorm
  have heval : ∫ s in q..b, Pab * Lr * (b - s) = Pab * Lr * (b - q) ^ 2 / 2 := by
    have hpoly : ∀ s : ℝ, Pab * Lr * (b - s) = (Pab * Lr * b) - (Pab * Lr) * s := fun s => by ring
    simp_rw [hpoly]
    have i1 : IntervalIntegrable (fun _ : ℝ => Pab * Lr * b) volume q b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun s : ℝ => (Pab * Lr) * s) volume q b :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]; ring
  linarith

lemma right_endpoint_deriv_log_le {a b Lr : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hrf_bound : ∀ s ∈ Set.Icc a b, |f s - f b| ≤ Lr * (b - s))
    {Θ : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hderiv_t : ∀ i : Fin 4, HasDerivAt (fun x => Θ x i) (-(grad a b f (Θ t) i)) t)
    (hw : 0 < Θ t 0) (hv : 0 < Θ t 2)
    (hqa : a < -(Θ t 1) / Θ t 0) (hqb : -(Θ t 1) / Θ t 0 < b)
    (hvw_ge : Lr ≤ Θ t 2 * Θ t 0) (hη : f b - Θ t 3 ≤ 0) :
    ∃ d : ℝ, HasDerivAt (fun x => Real.log (R2 (Θ x))) d t ∧ d ≤ 0 := by
  set q := -(Θ t 1) / Θ t 0
  set δ := b - q
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hR2_pos : 0 < R2 (Θ t) := by unfold R2; positivity
  have hdR2 : HasDerivAt (fun x => R2 (Θ x)) (-2 * Θ t 2 * grad a b f (Θ t) 2) t := by
    have d0 := (hderiv_t 0).fun_mul (hderiv_t 0)
    have d1 := (hderiv_t 1).fun_mul (hderiv_t 1)
    have dsum := d0.fun_add d1
    have hfun : (fun x => R2 (Θ x)) = (fun x => Θ x 0 * Θ x 0 + Θ x 1 * Θ x 1) := by
      ext x; unfold R2; ring
    rw [hfun]
    exact dsum.congr_deriv (by have hbal := grad_balanced a b hab.le hfc (Θ t); linarith)
  have hdlog := (Real.hasDerivAt_log (ne_of_gt hR2_pos)).comp t hdR2
  refine ⟨(R2 (Θ t))⁻¹ * (-2 * Θ t 2 * grad a b f (Θ t) 2), hdlog, ?_⟩
  obtain ⟨hg2, _, _⟩ := right_endpoint_grad_formulas hab hfc (Θ t) hw hqa hqb
  have hrf_int := rf_integral_linear_le hqa hqb hrf_bound
  have hgrad2_nn : 0 ≤ grad a b f (Θ t) 2 := by
    rw [hg2]
    have h1 : -(Lr * δ ^ 3 / 6) ≤ -(∫ s in q..b, (f s - f b) * (s - q)) := by
      linarith [(abs_le.mp hrf_int).2]
    have hη_term : 0 ≤ -((f b - Θ t 3) * δ ^ 2 / 2) := by
      have : (f b - Θ t 3) * δ ^ 2 / 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hη (sq_nonneg _)) (by norm_num)
      linarith only [this]
    have hpow_pos : 0 < δ ^ 3 := pow_pos hδ_pos 3
    have hvw_pos : 0 < Θ t 2 * Θ t 0 := mul_pos hv hw
    have hmain : Lr * δ ^ 3 / 6 ≤ Θ t 2 * Θ t 0 * δ ^ 3 / 3 := by
      nlinarith only [hvw_ge, hvw_pos, hpow_pos]
    have h3 : 0 ≤ Θ t 2 * Θ t 0 * δ ^ 3 / 3 - (f b - Θ t 3) * δ ^ 2 / 2 -
        ∫ s in q..b, (f s - f b) * (s - q) := by
      linarith only [h1, hη_term, hmain]
    exact mul_nonneg (by positivity) h3
  have hinv_nn : 0 ≤ (R2 (Θ t))⁻¹ := inv_nonneg.mpr hR2_pos.le
  have hneg_prod : -2 * Θ t 2 * grad a b f (Θ t) 2 ≤ 0 := by nlinarith only [hv, hgrad2_nn]
  exact mul_nonpos_of_nonneg_of_nonpos hinv_nn hneg_prod

lemma right_endpoint_deriv_lyap_le {a b Lr : ℝ} (hab : a < b) (hLr_nn : 0 ≤ Lr) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b))
    (hrf_bound : ∀ s ∈ Set.Icc a b, |f s - f b| ≤ Lr * (b - s))
    {Θ : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hderiv_t : ∀ i : Fin 4, HasDerivAt (fun x => Θ x i) (-(grad a b f (Θ t) i)) t)
    (hw : 0 < Θ t 0) (hv : 0 < Θ t 2)
    (hqa : a < -(Θ t 1) / Θ t 0) (hqb : -(Θ t 1) / Θ t 0 < b)
    (hκ_bd_t :
      let κ := 7 / (12 * (1 + b ^ 2) ^ 2)
      let δ := b + Θ t 1 / Θ t 0
      2 / (1 + (b - δ) ^ 2) - 4 * κ * (1 + (b - δ) * b - (b - δ) * δ / 2) ≤ 0 ∧
      -(4 / 3) / (1 + (b - δ) ^ 2) + 2 * κ * (1 + (b - δ) * b - (b - δ) * δ / 3) ≤
        -(1 / (12 * (1 + b ^ 2))))
    (hvw_big :
      let κ := 7 / (12 * (1 + b ^ 2) ^ 2)
      let Pab := 1 + (max |a| |b|) ^ 2
      12 * (1 + b ^ 2) * (2 * Lr / 3 + 2 * κ * Pab * Lr) ≤ Θ t 2 * Θ t 0)
    (hη : 0 ≤ f b - Θ t 3) :
    let κ := 7 / (12 * (1 + b ^ 2) ^ 2)
    ∃ d : ℝ, HasDerivAt (fun x => Real.log (R2 (Θ x)) - κ * (b + Θ x 1 / Θ x 0) ^ 2) d t ∧ d ≤ 0 := by
  intro κ
  set Pab := 1 + (max |a| |b|) ^ 2
  have hκ_pos : 0 < κ := by positivity
  have hwne : Θ t 0 ≠ 0 := ne_of_gt hw
  have hR2_pos : 0 < R2 (Θ t) := by unfold R2; positivity
  set q := -(Θ t 1) / Θ t 0
  set δ := b + Θ t 1 / Θ t 0
  have hδ_eq : b - q = δ := by dsimp only [δ, q]; ring
  have hq_eq : b - δ = q := by linarith only [hδ_eq]
  have hq_def : -(Θ t 1) / Θ t 0 = b - δ := hq_eq.symm
  have hδ_pos : 0 < δ := by linarith only [hqb, hδ_eq]
  have hdR2 : HasDerivAt (fun x => R2 (Θ x)) (-2 * Θ t 2 * grad a b f (Θ t) 2) t := by
    have d0 := (hderiv_t 0).fun_mul (hderiv_t 0)
    have d1 := (hderiv_t 1).fun_mul (hderiv_t 1)
    have dsum := d0.fun_add d1
    have hfun : (fun x => R2 (Θ x)) = (fun x => Θ x 0 * Θ x 0 + Θ x 1 * Θ x 1) := by
      ext x; unfold R2; ring
    rw [hfun]
    exact dsum.congr_deriv (by have hbal := grad_balanced a b hab.le hfc (Θ t); linarith)
  have hdlog := (Real.hasDerivAt_log (ne_of_gt hR2_pos)).comp t hdR2
  have hdδ : HasDerivAt (fun x => b + Θ x 1 / Θ x 0)
      (-(grad a b f (Θ t) 1 + q * grad a b f (Θ t) 0) / Θ t 0) t := by
    have hdiv := ((hderiv_t 1).fun_div (hderiv_t 0) hwne).const_add b
    exact hdiv.congr_deriv (by dsimp only [q]; field_simp; ring)
  have hdδ2 : HasDerivAt (fun x => κ * (b + Θ x 1 / Θ x 0) ^ 2)
      (κ * (-(2 * δ / Θ t 0) * (grad a b f (Θ t) 1 + q * grad a b f (Θ t) 0))) t := by
    have hsq := (hdδ.fun_mul hdδ).const_mul κ
    have hfun : (fun x => κ * (b + Θ x 1 / Θ x 0) ^ 2) =
        (fun x => κ * ((b + Θ x 1 / Θ x 0) * (b + Θ x 1 / Θ x 0))) := by ext x; ring
    rw [hfun]
    exact hsq.congr_deriv (by dsimp only [δ]; ring)
  have hdV := hdlog.fun_sub hdδ2
  refine ⟨_, hdV, ?_⟩
  obtain ⟨hg2, hg10, _⟩ := right_endpoint_grad_formulas hab hfc (Θ t) hw hqa hqb
  rw [hδ_eq] at hg2 hg10
  have hrf1 : |∫ s in q..b, (f s - f b) * (s - q)| ≤ Lr * δ ^ 3 / 6 := by
    rw [← hδ_eq]; exact rf_integral_linear_le hqa hqb hrf_bound
  have hrf2 : |∫ s in q..b, (f s - f b) * (1 + q * s)| ≤ Pab * Lr * δ ^ 2 / 2 := by
    rw [← hδ_eq]; exact rf_integral_weight_le hqa hqb hLr_nn hrf_bound
  have hR2_eq : R2 (Θ t) = (Θ t 0) ^ 2 * (1 + (b - δ) ^ 2) := by
    unfold R2; rw [hq_eq]; dsimp only [q]; field_simp
  have h1q2 : 0 < 1 + (b - δ) ^ 2 := by positivity
  set I1 := ∫ s in q..b, (f s - f b) * (s - q)
  set I2 := ∫ s in q..b, (f s - f b) * (1 + q * s)
  set cb := 2 / (1 + (b - δ) ^ 2) - 4 * κ * (1 + (b - δ) * b - (b - δ) * δ / 2)
  set cx := -(4 / 3) / (1 + (b - δ) ^ 2) + 2 * κ * (1 + (b - δ) * b - (b - δ) * δ / 3)
  have halg : (R2 (Θ t))⁻¹ * (-2 * Θ t 2 * grad a b f (Θ t) 2) -
      κ * (-(2 * δ / Θ t 0) * (grad a b f (Θ t) 1 + q * grad a b f (Θ t) 0)) =
      (Θ t 2 * δ ^ 2 / Θ t 0) *
        (cb * (f b - Θ t 3) + cx * (Θ t 2 * Θ t 0 * δ) +
          4 / (1 + (b - δ) ^ 2) * (I1 / δ ^ 2) - 4 * κ * (I2 / δ)) := by
    rw [hR2_eq, hg2, hg10, hq_def]
    have hδne : δ ≠ 0 := ne_of_gt hδ_pos
    have h1qne : 1 + (b - δ) ^ 2 ≠ 0 := ne_of_gt h1q2
    dsimp only [cb, cx]
    field_simp
    ring
  rw [halg]
  obtain ⟨hcb_le, hcx_le⟩ := hκ_bd_t
  have h1_le : 4 / (1 + (b - δ) ^ 2) * (I1 / δ ^ 2) ≤ 2 * Lr / 3 * δ := by
    have hI1_le : I1 / δ ^ 2 ≤ Lr * δ / 6 := by
      rw [div_le_iff₀ (pow_pos hδ_pos 2)]
      have hI1 : I1 ≤ Lr * δ ^ 3 / 6 := (abs_le.mp hrf1).2
      linarith only [hI1]
    have hfrac : 4 / (1 + (b - δ) ^ 2) ≤ 4 := by
      rw [div_le_iff₀ h1q2]; linarith only [sq_nonneg (b - δ)]
    calc 4 / (1 + (b - δ) ^ 2) * (I1 / δ ^ 2)
        ≤ 4 / (1 + (b - δ) ^ 2) * (Lr * δ / 6) := by gcongr
      _ ≤ 4 * (Lr * δ / 6) := by gcongr
      _ = 2 * Lr / 3 * δ := by ring
  have h2_le : -(4 * κ * (I2 / δ)) ≤ 2 * κ * Pab * Lr * δ := by
    have hI2_ge : -(Pab * Lr * δ / 2) ≤ I2 / δ := by
      rw [le_div_iff₀ hδ_pos]
      have hI2 : -(Pab * Lr * δ ^ 2 / 2) ≤ I2 := (abs_le.mp hrf2).1
      linarith only [hI2]
    have hneg : -(I2 / δ) ≤ Pab * Lr * δ / 2 := by linarith only [hI2_ge]
    calc -(4 * κ * (I2 / δ)) = 4 * κ * (-(I2 / δ)) := by ring
      _ ≤ 4 * κ * (Pab * Lr * δ / 2) := by gcongr
      _ = 2 * κ * Pab * Lr * δ := by ring
  have hcx_term : cx * (Θ t 2 * Θ t 0 * δ) ≤ -(2 * Lr / 3 + 2 * κ * Pab * Lr) * δ := by
    have h1 : cx * (Θ t 2 * Θ t 0 * δ) ≤ -(1 / (12 * (1 + b ^ 2))) * (Θ t 2 * Θ t 0 * δ) :=
      mul_le_mul_of_nonneg_right hcx_le (by positivity)
    have h2 : (2 * Lr / 3 + 2 * κ * Pab * Lr) * δ ≤ (1 / (12 * (1 + b ^ 2))) * (Θ t 2 * Θ t 0 * δ) := by
      have h1b : (0 : ℝ) < 12 * (1 + b ^ 2) := by positivity
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h1b]
      nlinarith only [hvw_big, hδ_pos]
    linarith only [h1, h2]
  have hcb_term : cb * (f b - Θ t 3) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcb_le hη
  have hbracket : cb * (f b - Θ t 3) + cx * (Θ t 2 * Θ t 0 * δ) +
      4 / (1 + (b - δ) ^ 2) * (I1 / δ ^ 2) - 4 * κ * (I2 / δ) ≤ 0 := by
    linarith only [hcb_term, hcx_term, h1_le, h2_le]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hbracket

lemma right_endpoint_eta_split {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    {u τ εR : ℝ} (hu : 0 ≤ u) (huτ : u < τ)
    (hpos : ∀ t ∈ Set.Icc u τ, 0 < R2 (Θ t))
    (hcond : ∀ t ∈ Set.Icc u τ, 0 < Θ t 0 ∧ 0 < Θ t 2 ∧
      a < -(Θ t 1) / Θ t 0 ∧ -(Θ t 1) / Θ t 0 < b ∧
      0 < b + Θ t 1 / Θ t 0 ∧ b + Θ t 1 / Θ t 0 ≤ εR)
    (hε_sign : f b < (∫ s in a..b, f s) / (b - a) →
      εR ≤ (2 * (b - a) * ((∫ s in a..b, f s) / (b - a) - f b)) ^ 2 /
        (24 * (2 * risk a b f (Θ 0) + 2 * (∫ s in a..b, (f s) ^ 2) + 1))) :
    let η := fun t => f b - Θ t 3
    ∃ tstar ∈ Set.Icc u τ,
      ((∀ t ∈ Set.Ioo u tstar, η t ≤ 0) ∧ (∀ t ∈ Set.Ioo tstar τ, 0 ≤ η t)) ∨
      ((∀ t ∈ Set.Ioo u tstar, 0 ≤ η t) ∧ (∀ t ∈ Set.Ioo tstar τ, η t ≤ 0)) := by
  intro η
  have hT : 0 ≤ τ := by linarith only [hu, huτ]
  have hderiv := traj_hasDerivAt_of_R2_pos hab.le hfc hInt hEq hu huτ hpos
  have hcont_Θ : ContinuousOn Θ (Set.Icc u τ) :=
    (traj_continuousOn hInt hEq hT).mono (fun t ht => ⟨le_trans hu ht.1, ht.2⟩)
  have hcont_η : ContinuousOn η (Set.Icc u τ) :=
    continuousOn_const.sub ((continuous_apply 3).continuousOn.comp hcont_Θ (mapsTo_univ _ _))
  set fbar := (∫ s in a..b, f s) / (b - a)
  set M0_sq := 2 * risk a b f (Θ 0) + 2 * ∫ s in a..b, (f s) ^ 2
  have hM0_nn : 0 ≤ M0_sq := by
    have hr0 : 0 ≤ risk a b f (Θ 0) := intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
    have hf0 : 0 ≤ ∫ s in a..b, (f s) ^ 2 := intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
    linarith only [hr0, hf0]
  let δ := fun t => b + Θ t 1 / Θ t 0
  have hderiv_η : ∀ t ∈ Set.Ioo u τ,
      HasDerivAt η (2 * (b - a) * (f b - fbar - η t) + Θ t 2 * Θ t 0 * (δ t) ^ 2) t := by
    intro t ht
    have htIcc : t ∈ Set.Icc u τ := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hw, _, hqa, hqb, _, _⟩ := hcond t htIcc
    obtain ⟨_, _, hg3⟩ := right_endpoint_grad_formulas hab hfc (Θ t) hw hqa hqb
    have hδ_eq : b - (-(Θ t 1) / Θ t 0) = δ t := by dsimp only [δ]; ring
    rw [hδ_eq] at hg3
    have hd := (hasDerivAt_const t (f b)).fun_sub (hderiv t ht 3)
    exact hd.congr_deriv (by
      rw [hg3]
      have hba_ne : b - a ≠ 0 := by linarith only [hab]
      dsimp only [η, fbar]; field_simp; ring)
  by_cases hfb : f b < fbar
  · have hcross : ∀ t ∈ Set.Ioo u τ, η t = 0 →
        2 * (b - a) * (f b - fbar - η t) + Θ t 2 * Θ t 0 * (δ t) ^ 2 < 0 := by
      intro t ht hη0
      have htIcc : t ∈ Set.Icc u τ := ⟨ht.1.le, ht.2.le⟩
      obtain ⟨hw, hv, hqa, hqb, hδ_pos, hδ_le⟩ := hcond t htIcc
      set q := -(Θ t 1) / Θ t 0
      have hδ_eq : b - q = δ t := by dsimp only [δ, q]; ring
      have hact : ∀ s ∈ Set.Ioo q b, 0 < Θ t 0 * s + Θ t 1 := fun s hs => by
        have : -Θ t 1 < Θ t 0 * s := (div_lt_iff₀' hw).mp hs.1; linarith only [this]
      have hvw3 := vw_active_bound hab.le hfc (Θ t) hqa.le hqb.le le_rfl hact
      have hdesc := energy_descent hab.le hfc hInt hEq (le_trans hu ht.1.le)
      rw [hδ_eq] at hvw3
      have hvw_sq : (Θ t 2 * Θ t 0 * (δ t) ^ 2) ^ 2 ≤ 12 * M0_sq * δ t := by
        have h1 : (Θ t 2 * Θ t 0) ^ 2 * (δ t) ^ 3 ≤ 12 * M0_sq := by
          dsimp only [M0_sq]; linarith only [hvw3, hdesc]
        calc (Θ t 2 * Θ t 0 * (δ t) ^ 2) ^ 2 = ((Θ t 2 * Θ t 0) ^ 2 * (δ t) ^ 3) * δ t := by ring
          _ ≤ (12 * M0_sq) * δ t := mul_le_mul_of_nonneg_right h1 hδ_pos.le
          _ = 12 * M0_sq * δ t := by ring
      have hε_bd : δ t ≤ (2 * (b - a) * (fbar - f b)) ^ 2 / (24 * (M0_sq + 1)) :=
        le_trans hδ_le (hε_sign hfb)
      have hgap_pos : 0 < 2 * (b - a) * (fbar - f b) := by
        have h1 : 0 < b - a := sub_pos.mpr hab
        have h2 : 0 < fbar - f b := sub_pos.mpr hfb
        positivity
      have hlt_sq : (Θ t 2 * Θ t 0 * (δ t) ^ 2) ^ 2 < (2 * (b - a) * (fbar - f b)) ^ 2 := by
        have hM1_pos : 0 < M0_sq + 1 := by linarith only [hM0_nn]
        have hstep1 : 12 * M0_sq * δ t ≤ 12 * (M0_sq + 1) * δ t := by nlinarith only [hδ_pos]
        have hstep2 : 12 * (M0_sq + 1) * δ t ≤
            12 * (M0_sq + 1) * ((2 * (b - a) * (fbar - f b)) ^ 2 / (24 * (M0_sq + 1))) :=
          mul_le_mul_of_nonneg_left hε_bd (by linarith only [hM1_pos])
        have hstep3 : 12 * (M0_sq + 1) * ((2 * (b - a) * (fbar - f b)) ^ 2 / (24 * (M0_sq + 1))) =
            (2 * (b - a) * (fbar - f b)) ^ 2 / 2 := by
          have hne : M0_sq + 1 ≠ 0 := ne_of_gt hM1_pos
          field_simp; ring
        have hgap_sq : 0 < (2 * (b - a) * (fbar - f b)) ^ 2 := sq_pos_of_pos hgap_pos
        linarith only [hvw_sq, hstep1, hstep2, hstep3, hgap_sq]
      have hlt_lin : Θ t 2 * Θ t 0 * (δ t) ^ 2 < 2 * (b - a) * (fbar - f b) := by
        have hpos_lhs : 0 ≤ Θ t 2 * Θ t 0 * (δ t) ^ 2 := by positivity
        nlinarith only [hlt_sq, hgap_pos, hpos_lhs]
      rw [hη0]; linarith only [hlt_lin]
    obtain ⟨tstar, htstar, h1, h2⟩ := eta_sign_split_down huτ hcont_η hderiv_η hcross
    exact ⟨tstar, htstar, Or.inr ⟨h1, h2⟩⟩
  · push Not at hfb
    have hcross : ∀ t ∈ Set.Ioo u τ, η t = 0 →
        0 < 2 * (b - a) * (f b - fbar - η t) + Θ t 2 * Θ t 0 * (δ t) ^ 2 := by
      intro t ht hη0
      have htIcc : t ∈ Set.Icc u τ := ⟨ht.1.le, ht.2.le⟩
      obtain ⟨hw, hv, _, _, hδ_pos, _⟩ := hcond t htIcc
      rw [hη0, sub_zero]
      have h1 : 0 ≤ 2 * (b - a) * (f b - fbar) := by
        have : 0 ≤ b - a := sub_nonneg.mpr hab.le
        have : 0 ≤ f b - fbar := sub_nonneg.mpr hfb
        positivity
      have h2 : 0 < Θ t 2 * Θ t 0 * (δ t) ^ 2 := by positivity
      linarith only [h1, h2]
    obtain ⟨tstar, htstar, h1, h2⟩ := eta_sign_split_up huτ hcont_η hderiv_η hcross
    exact ⟨tstar, htstar, Or.inl ⟨h1, h2⟩⟩

lemma right_endpoint_excursion_bound {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    {L : NNReal} (hL : LipschitzOnWith L f (Set.Icc a b))
    {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u)) :
    ∃ εR > 0, ∃ CR > 0, ∃ κR > 0,
      ∀ u τ : ℝ, 0 ≤ u → u < τ →
        (∀ t ∈ Set.Icc u τ, CR ≤ R2 (Θ t) ∧ 0 < Θ t 0 ∧ 0 < Θ t 2 ∧
          0 < activeLen a b (Θ t) ∧ activeLen a b (Θ t) ≤ εR) →
        R2 (Θ τ) ≤ Real.exp (κR * εR ^ 2) * R2 (Θ u) := by
  have hfc : ContinuousOn f (Set.Icc a b) := hL.continuousOn
  set C0 := (Θ 0 0) ^ 2 + (Θ 0 1) ^ 2 - (Θ 0 2) ^ 2
  set M0_sq := 2 * risk a b f (Θ 0) + 2 * ∫ s in a..b, (f s) ^ 2
  have hM0_nn : 0 ≤ M0_sq := by
    have hr0 : 0 ≤ risk a b f (Θ 0) := intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
    have hf0 : 0 ≤ ∫ s in a..b, (f s) ^ 2 := intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
    linarith only [hr0, hf0]
  set fbar := (∫ s in a..b, f s) / (b - a)
  set κ := 7 / (12 * (1 + b ^ 2) ^ 2)
  have hκ_pos : 0 < κ := by positivity
  obtain ⟨ε0, hε0, hκ_bd⟩ := right_endpoint_kappa_exists b
  set ε_sign := if f b < fbar then (2 * (b - a) * (fbar - f b)) ^ 2 / (24 * (M0_sq + 1)) else 1
  have hε_sign_pos : 0 < ε_sign := by
    dsimp only [ε_sign]
    split_ifs with hlt
    · have : 0 < 2 * (b - a) * (fbar - f b) := by
        have hba : 0 < b - a := sub_pos.mpr hab
        have hfb : 0 < fbar - f b := sub_pos.mpr hlt
        positivity
      positivity
    · exact zero_lt_one
  set εR := min (min ε0 ((b - a) / 2)) ε_sign
  have hεR_pos : 0 < εR := lt_min (lt_min hε0 (by linarith only [hab])) hε_sign_pos
  have hεR_le_ε0 : εR ≤ ε0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hεR_lt_ba : εR < b - a := by
    have : εR ≤ (b - a) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith only [this, hab]
  set Pab := 1 + (max |a| |b|) ^ 2
  have hPab_pos : 0 < Pab := by positivity
  set Lr : ℝ := (L : ℝ)
  have hLr_nn : 0 ≤ Lr := NNReal.coe_nonneg L
  set M_vw := max Lr (12 * (1 + b ^ 2) * (2 * Lr / 3 + 2 * κ * Pab * Lr)) + 1
  have hM_vw_pos : 0 < M_vw := by positivity
  set CR := max (4 * |C0| + 4) (4 * Real.sqrt Pab * M_vw + 4)
  have hCR_pos : 0 < CR := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4)
    (le_trans (by linarith only [abs_nonneg C0]) (le_max_left _ _))
  refine ⟨εR, hεR_pos, CR, hCR_pos, κ, hκ_pos, fun u τ hu huτ hcond => ?_⟩
  have hT : 0 ≤ τ := by linarith only [hu, huτ]
  have hpos : ∀ t ∈ Set.Icc u τ, 0 < R2 (Θ t) := fun t ht => lt_of_lt_of_le hCR_pos (hcond t ht).1
  have hderiv := traj_hasDerivAt_of_R2_pos hab.le hfc hInt hEq hu huτ hpos
  have hcont_Θ : ContinuousOn Θ (Set.Icc u τ) :=
    (traj_continuousOn hInt hEq hT).mono (fun t ht => ⟨le_trans hu ht.1, ht.2⟩)
  let δ := fun t => b + Θ t 1 / Θ t 0
  let η := fun t => f b - Θ t 3
  have hinfo : ∀ t ∈ Set.Icc u τ,
      let q := -(Θ t 1) / Θ t 0
      a < q ∧ q < b ∧ δ t = activeLen a b (Θ t) ∧ 0 < δ t ∧ δ t ≤ εR ∧ M_vw ≤ Θ t 2 * Θ t 0 := by
    intro t ht
    obtain ⟨hR2_ge, hw, hv, hact_pos, hact_le⟩ := hcond t ht
    set q := -(Θ t 1) / Θ t 0
    have hact_lt : activeLen a b (Θ t) < b - a := lt_of_le_of_lt hact_le hεR_lt_ba
    unfold activeLen at hact_pos hact_lt
    rw [if_pos hw] at hact_pos hact_lt
    have hqa : a < q := by
      by_contra h; push Not at h
      have hm : max a (min b q) = a := by rw [min_eq_right (le_trans h hab.le), max_eq_left h]
      linarith only [hact_lt, hm]
    have hqb : q < b := by
      by_contra h; push Not at h
      have hm : max a (min b q) = b := by rw [min_eq_left h, max_eq_right hab.le]
      linarith only [hact_pos, hm]
    have hm : max a (min b q) = q := by rw [min_eq_right hqb.le, max_eq_right hqa.le]
    have hδ_eq : δ t = activeLen a b (Θ t) := by
      unfold activeLen; rw [if_pos hw, hm]; dsimp only [δ, q]; ring
    have hδ_pos : 0 < δ t := hδ_eq ▸ (hcond t ht).2.2.2.1
    have hδ_le : δ t ≤ εR := hδ_eq ▸ (hcond t ht).2.2.2.2
    have hqB : |q| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) hqa.le,
             le_trans hqb.le (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
    have hb_le : |Θ t 1| ≤ max |a| |b| * Θ t 0 := by
      have : |Θ t 1| / Θ t 0 = |q| := by dsimp only [q]; rw [abs_div, abs_neg, abs_of_pos hw]
      exact (div_le_iff₀ hw).mp (this.trans_le hqB)
    have hR2_le : R2 (Θ t) ≤ Pab * (Θ t 0) ^ 2 := by
      have hsq : (Θ t 1) ^ 2 ≤ (max |a| |b|) ^ 2 * (Θ t 0) ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg (Θ t 1)) hb_le 2
        rw [sq_abs, mul_pow] at h1
        exact h1
      unfold R2; dsimp only [Pab]; linarith only [hsq]
    have hbal := balancedness hab.le hfc hInt hEq (le_trans hu ht.1)
    have hv_sq : R2 (Θ t) / 2 ≤ (Θ t 2) ^ 2 := by
      have h1 : 4 * |C0| + 4 ≤ R2 (Θ t) := le_trans (le_max_left _ _) hR2_ge
      have h2 : (Θ t 2) ^ 2 = R2 (Θ t) - C0 := by unfold R2; dsimp only [C0]; linarith only [hbal]
      linarith only [h1, h2, le_abs_self C0, abs_nonneg C0]
    have hvw_sq : (R2 (Θ t)) ^ 2 / (2 * Pab) ≤ (Θ t 2 * Θ t 0) ^ 2 := by
      have hw_sq : R2 (Θ t) / Pab ≤ (Θ t 0) ^ 2 := (div_le_iff₀ hPab_pos).mpr (by linarith only [hR2_le])
      have hR2_nn : 0 ≤ R2 (Θ t) := (hpos t ht).le
      calc (R2 (Θ t)) ^ 2 / (2 * Pab) = (R2 (Θ t) / 2) * (R2 (Θ t) / Pab) := by ring
        _ ≤ (Θ t 2) ^ 2 * (Θ t 0) ^ 2 := mul_le_mul hv_sq hw_sq (div_nonneg hR2_nn hPab_pos.le) (sq_nonneg _)
        _ = (Θ t 2 * Θ t 0) ^ 2 := by ring
    have hvw_ge : M_vw ≤ Θ t 2 * Θ t 0 := by
      have hR2_big : 4 * Real.sqrt Pab * M_vw ≤ R2 (Θ t) := by
        have h1 := le_trans (le_max_right _ _) hR2_ge; linarith only [h1]
      have hMsq : M_vw ^ 2 ≤ (R2 (Θ t)) ^ 2 / (2 * Pab) := by
        rw [le_div_iff₀ (by positivity : 0 < 2 * Pab)]
        have hsq1 : (4 * Real.sqrt Pab * M_vw) ^ 2 ≤ (R2 (Θ t)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hR2_big 2
        have hsimp : (4 * Real.sqrt Pab * M_vw) ^ 2 = 16 * Pab * M_vw ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hPab_pos.le]; ring
        rw [hsimp] at hsq1
        nlinarith only [hsq1, hPab_pos, sq_nonneg M_vw]
      have hcomb : M_vw ^ 2 ≤ (Θ t 2 * Θ t 0) ^ 2 := le_trans hMsq hvw_sq
      nlinarith only [hcomb, hM_vw_pos, mul_pos hv hw]
    exact ⟨hqa, hqb, hδ_eq, hδ_pos, hδ_le, hvw_ge⟩
  have hrf_bound : ∀ s ∈ Set.Icc a b, |f s - f b| ≤ Lr * (b - s) := by
    intro s hs
    have hlip := hL hs ⟨hab.le, le_rfl⟩
    rw [edist_dist, edist_dist] at hlip
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hlip
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal dist_nonneg] at hle
    simp only [Real.dist_eq, ENNReal.coe_toReal] at hle
    have hsb : |s - b| = b - s := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    rw [hsb] at hle
    exact hle
  have hcont_R2 : ContinuousOn (fun t => R2 (Θ t)) (Set.Icc u τ) := by
    unfold R2
    exact (((continuous_apply 0).continuousOn.comp hcont_Θ (mapsTo_univ _ _)).pow 2).add
      (((continuous_apply 1).continuousOn.comp hcont_Θ (mapsTo_univ _ _)).pow 2)
  have hcont_logR2 : ContinuousOn (fun t => Real.log (R2 (Θ t))) (Set.Icc u τ) :=
    hcont_R2.log fun t ht => ne_of_gt (hpos t ht)
  have hcont_δ : ContinuousOn δ (Set.Icc u τ) := by
    have h0 : ContinuousOn (fun t => Θ t 0) (Set.Icc u τ) :=
      (continuous_apply 0).continuousOn.comp hcont_Θ (mapsTo_univ _ _)
    have h1 : ContinuousOn (fun t => Θ t 1) (Set.Icc u τ) :=
      (continuous_apply 1).continuousOn.comp hcont_Θ (mapsTo_univ _ _)
    exact continuousOn_const.add (h1.div h0 fun t ht => ne_of_gt (hcond t ht).2.1)
  have hderiv_log_le : ∀ t ∈ Set.Ioo u τ, η t ≤ 0 →
      ∃ d : ℝ, HasDerivAt (fun x => Real.log (R2 (Θ x))) d t ∧ d ≤ 0 := by
    intro t ht hη
    have htIcc : t ∈ Set.Icc u τ := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hqa, hqb, _, _, _, hvw_ge⟩ := hinfo t htIcc
    have hvw_Lr : Lr ≤ Θ t 2 * Θ t 0 := by
      have h1 : Lr ≤ M_vw := le_trans (le_max_left _ _) (by dsimp only [M_vw]; linarith)
      exact le_trans h1 hvw_ge
    exact right_endpoint_deriv_log_le hab hfc hrf_bound (hderiv t ht)
      (hcond t htIcc).2.1 (hcond t htIcc).2.2.1 hqa hqb hvw_Lr hη
  have hderiv_lyap_le : ∀ t ∈ Set.Ioo u τ, 0 ≤ η t →
      ∃ d : ℝ, HasDerivAt (fun x => Real.log (R2 (Θ x)) - κ * (δ x) ^ 2) d t ∧ d ≤ 0 := by
    intro t ht hη
    have htIcc : t ∈ Set.Icc u τ := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hqa, hqb, _, hδ_pos, hδ_le, hvw_ge⟩ := hinfo t htIcc
    have hvw_big : 12 * (1 + b ^ 2) * (2 * Lr / 3 + 2 * κ * Pab * Lr) ≤ Θ t 2 * Θ t 0 := by
      have h1 : 12 * (1 + b ^ 2) * (2 * Lr / 3 + 2 * κ * Pab * Lr) ≤ M_vw := by
        have h2 := le_max_right Lr (12 * (1 + b ^ 2) * (2 * Lr / 3 + 2 * κ * Pab * Lr))
        dsimp only [M_vw]; linarith only [h2]
      exact le_trans h1 hvw_ge
    exact right_endpoint_deriv_lyap_le hab hLr_nn hfc hrf_bound (hderiv t ht)
      (hcond t htIcc).2.1 (hcond t htIcc).2.2.1 hqa hqb
      (hκ_bd (δ t) ⟨hδ_pos.le, le_trans hδ_le hεR_le_ε0⟩) hvw_big hη
  have hsplit := right_endpoint_eta_split hab hfc hInt hEq hu huτ hpos
    (fun t ht => by
      obtain ⟨hqa, hqb, _, hδ_pos, hδ_le, _⟩ := hinfo t ht
      exact ⟨(hcond t ht).2.1, (hcond t ht).2.2.1, hqa, hqb, hδ_pos, hδ_le⟩)
    (fun hfb => by
      have h1 : εR ≤ ε_sign := min_le_right _ _
      dsimp only [ε_sign] at h1; rw [if_pos hfb] at h1; exact h1)
  have hlog_neg_half : ∀ p q : ℝ, u ≤ p → p ≤ q → q ≤ τ →
      (∀ t ∈ Set.Ioo p q, η t ≤ 0) → Real.log (R2 (Θ q)) ≤ Real.log (R2 (Θ p)) := by
    intro p q hup hpq hqτ hη_neg
    rcases hpq.eq_or_lt with rfl | hpq_lt
    · exact le_rfl
    have hsub : Set.Icc p q ⊆ Set.Icc u τ := fun x hx => ⟨le_trans hup hx.1, le_trans hx.2 hqτ⟩
    have hanti : AntitoneOn (fun t => Real.log (R2 (Θ t))) (Set.Icc p q) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t => deriv (fun x => Real.log (R2 (Θ x))) t) (convex_Icc p q) (hcont_logR2.mono hsub)
      · intro t ht; rw [interior_Icc] at ht
        have ht_uτ : t ∈ Set.Ioo u τ := ⟨lt_of_le_of_lt hup ht.1, lt_of_lt_of_le ht.2 hqτ⟩
        obtain ⟨d, hd, _⟩ := hderiv_log_le t ht_uτ (hη_neg t ht)
        rw [hd.deriv]; exact hd.hasDerivWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have ht_uτ : t ∈ Set.Ioo u τ := ⟨lt_of_le_of_lt hup ht.1, lt_of_lt_of_le ht.2 hqτ⟩
        obtain ⟨d, hd, hd0⟩ := hderiv_log_le t ht_uτ (hη_neg t ht)
        rw [hd.deriv]; exact hd0
    exact hanti ⟨le_rfl, hpq_lt.le⟩ ⟨hpq_lt.le, le_rfl⟩ hpq_lt.le
  have hlog_pos_half : ∀ p q : ℝ, u ≤ p → p ≤ q → q ≤ τ →
      (∀ t ∈ Set.Ioo p q, 0 ≤ η t) → Real.log (R2 (Θ q)) ≤ Real.log (R2 (Θ p)) + κ * εR ^ 2 := by
    intro p q hup hpq hqτ hη_pos
    rcases hpq.eq_or_lt with rfl | hpq_lt
    · linarith only [mul_nonneg hκ_pos.le (sq_nonneg εR)]
    have hsub : Set.Icc p q ⊆ Set.Icc u τ := fun x hx => ⟨le_trans hup hx.1, le_trans hx.2 hqτ⟩
    have hcont_V : ContinuousOn (fun t => Real.log (R2 (Θ t)) - κ * (δ t) ^ 2) (Set.Icc p q) :=
      (hcont_logR2.mono hsub).sub (continuousOn_const.mul ((hcont_δ.mono hsub).pow 2))
    have hanti : AntitoneOn (fun t => Real.log (R2 (Θ t)) - κ * (δ t) ^ 2) (Set.Icc p q) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos
        (f' := fun t => deriv (fun x => Real.log (R2 (Θ x)) - κ * (δ x) ^ 2) t) (convex_Icc p q) hcont_V
      · intro t ht; rw [interior_Icc] at ht
        have ht_uτ : t ∈ Set.Ioo u τ := ⟨lt_of_le_of_lt hup ht.1, lt_of_lt_of_le ht.2 hqτ⟩
        obtain ⟨d, hd, _⟩ := hderiv_lyap_le t ht_uτ (hη_pos t ht)
        rw [hd.deriv]; exact hd.hasDerivWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have ht_uτ : t ∈ Set.Ioo u τ := ⟨lt_of_le_of_lt hup ht.1, lt_of_lt_of_le ht.2 hqτ⟩
        obtain ⟨d, hd, hd0⟩ := hderiv_lyap_le t ht_uτ (hη_pos t ht)
        rw [hd.deriv]; exact hd0
    have hle := hanti ⟨le_rfl, hpq_lt.le⟩ ⟨hpq_lt.le, le_rfl⟩ hpq_lt.le
    have hδq_le : (δ q) ^ 2 ≤ εR ^ 2 := by
      obtain ⟨_, _, _, hδq_pos, hδq_e, _⟩ := hinfo q ⟨le_trans hup hpq_lt.le, hqτ⟩
      exact pow_le_pow_left₀ hδq_pos.le hδq_e 2
    have hδp_nn : 0 ≤ κ * (δ p) ^ 2 := by positivity
    nlinarith only [hle, hδq_le, hδp_nn, hκ_pos]
  have hlog_total : Real.log (R2 (Θ τ)) ≤ Real.log (R2 (Θ u)) + κ * εR ^ 2 := by
    rcases hsplit with ⟨tstar, htstar, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have ha1 := hlog_neg_half u tstar le_rfl htstar.1 htstar.2 h1
      have ha2 := hlog_pos_half tstar τ htstar.1 htstar.2 le_rfl h2
      linarith only [ha1, ha2]
    · have ha1 := hlog_pos_half u tstar le_rfl htstar.1 htstar.2 h1
      have ha2 := hlog_neg_half tstar τ htstar.1 htstar.2 le_rfl h2
      linarith only [ha1, ha2]
  have hR2τ_pos : 0 < R2 (Θ τ) := hpos τ ⟨huτ.le, le_rfl⟩
  have hR2u_pos : 0 < R2 (Θ u) := hpos u ⟨le_rfl, huτ.le⟩
  rw [← Real.exp_log hR2τ_pos, ← Real.exp_log hR2u_pos, ← Real.exp_add, add_comm]
  exact Real.exp_le_exp.mpr hlog_total

/-! ### Section 7: Global Assembly and Main Theorem -/

lemma lipschitzOn_neg {a b : ℝ} {f : ℝ → ℝ} {L : NNReal}
    (hL : LipschitzOnWith L f (Set.Icc a b)) :
    LipschitzOnWith L (fun s => -(f s)) (Set.Icc a b) := by
  intro x hx y hy
  simpa [edist_neg_neg] using hL hx hy

lemma lipschitzOn_comp_neg {a b : ℝ} {f : ℝ → ℝ} {L : NNReal}
    (hL : LipschitzOnWith L f (Set.Icc a b)) :
    LipschitzOnWith L (fun s => f (-s)) (Set.Icc (-b) (-a)) := by
  intro x hx y hy
  have hx' : -x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : -y ∈ Set.Icc a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  simpa [edist_neg_neg] using hL hx' hy'

lemma activeLen_zero_R2_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    {u τ : ℝ} (hu_nn : 0 ≤ u) (huτ : u < τ)
    (hpos_Icc : ∀ t ∈ Set.Icc u τ, 0 < R2 (Θ t))
    (hall_zero : ∀ t ∈ Set.Icc u τ, activeLen a b (Θ t) = 0) :
    R2 (Θ τ) ≤ R2 (Θ u) := by
  have hτ : 0 ≤ τ := by linarith
  have hcont_Θ : ContinuousOn Θ (Set.Icc u τ) :=
    (traj_continuousOn hInt hEq hτ).mono (fun x hx => ⟨le_trans hu_nn hx.1, hx.2⟩)
  have hcont_R2 : ContinuousOn (fun t => R2 (Θ t)) (Set.Icc u τ) := by
    unfold R2
    exact (((continuous_apply 0).continuousOn.comp hcont_Θ (mapsTo_univ _ _)).pow 2).add
      (((continuous_apply 1).continuousOn.comp hcont_Θ (mapsTo_univ _ _)).pow 2)
  have hderiv := traj_hasDerivAt_of_R2_pos hab.le hfc hInt hEq hu_nn huτ hpos_Icc
  have hR2_deriv0 : ∀ t ∈ Set.Ioo u τ, HasDerivAt (fun x => R2 (Θ x)) 0 t := by
    intro t ht
    have h0_t := hall_zero t ⟨ht.1.le, ht.2.le⟩
    have hle_all : ∀ s ∈ Set.Ioo a b, Θ t 0 * s + Θ t 1 ≤ 0 := by
      unfold activeLen at h0_t
      split_ifs at h0_t with hw hwn hb1
      · intro s hs
        have hmax : max a (min b (-Θ t 1 / Θ t 0)) = b := by linarith
        have hbq : b ≤ -Θ t 1 / Θ t 0 := by
          have hmin : min b (-Θ t 1 / Θ t 0) = b := by
            rcases max_cases a (min b (-Θ t 1 / Θ t 0)) with ⟨h1, _⟩ | ⟨h1, _⟩
            · linarith
            · linarith
          exact min_eq_left_iff.mp hmin
        have : Θ t 0 * s ≤ -Θ t 1 := (le_div_iff₀' hw).mp (le_trans hs.2.le hbq)
        linarith
      · intro s hs
        have hmax : max a (min b (-Θ t 1 / Θ t 0)) = a := by linarith
        have hqa : -Θ t 1 / Θ t 0 ≤ a := by
          have hmin : min b (-Θ t 1 / Θ t 0) ≤ a := le_trans (le_max_right _ _) hmax.le
          rcases min_cases b (-Θ t 1 / Θ t 0) with ⟨h1, _⟩ | ⟨h1, _⟩
          · linarith
          · linarith
        have hnw : 0 < -Θ t 0 := by linarith
        have hrew : -Θ t 1 / Θ t 0 = Θ t 1 / (-Θ t 0) := by rw [← neg_div_neg_eq, neg_neg]
        have : Θ t 1 / (-Θ t 0) ≤ s := hrew ▸ le_trans hqa hs.1.le
        have : Θ t 1 ≤ (-Θ t 0) * s := (div_le_iff₀' hnw).mp this
        linarith
      · linarith
      · intro s _
        have hw0 : Θ t 0 = 0 := le_antisymm (not_lt.mp hw) (not_lt.mp hwn)
        rw [hw0, zero_mul, zero_add]; exact not_lt.mp hb1
    have hg2_zero : grad a b f (Θ t) 2 = 0 := by
      rw [grad_2]
      have hcon : ∫ s in a..b, (realization (Θ t) s - f s) * max (Θ t 0 * s + Θ t 1) 0 =
          ∫ _ in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        have hnb : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [hnb] with s hsb hs
        rw [uIoc_of_le hab.le] at hs
        rw [max_eq_right (hle_all s ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩), mul_zero]
      rw [hcon, intervalIntegral.integral_zero, mul_zero]
    have d0 := (hderiv t ht 0).fun_mul (hderiv t ht 0)
    have d1 := (hderiv t ht 1).fun_mul (hderiv t ht 1)
    have dsum := d0.fun_add d1
    have hfun : (fun x => R2 (Θ x)) = (fun x => Θ x 0 * Θ x 0 + Θ x 1 * Θ x 1) := by
      ext x; unfold R2; ring
    rw [hfun]
    exact dsum.congr_deriv (by
      have hbal := grad_balanced a b hab.le hfc (Θ t); rw [hg2_zero] at hbal; linarith)
  have hanti : AntitoneOn (fun x => R2 (Θ x)) (Set.Icc u τ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u τ) hcont_R2
      (fun t ht => by rw [interior_Icc] at ht; exact (hR2_deriv0 t ht).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  exact hanti ⟨le_rfl, huτ.le⟩ ⟨huτ.le, le_rfl⟩ huτ.le

lemma norm_bound_of_R2_bound {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) {Θ : ℝ → Fin 4 → ℝ}
    (hInt : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t)
    (hEq : ∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u))
    {R2_max : ℝ} (hR2_bound : ∀ t : ℝ, 0 ≤ t → R2 (Θ t) ≤ R2_max) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖Θ t‖ ≤ C := by
  have hba : 0 < b - a := by linarith
  set C0 := (Θ 0 0) ^ 2 + (Θ 0 1) ^ 2 - (Θ 0 2) ^ 2
  set M0_sq := 2 * risk a b f (Θ 0) + 2 * ∫ s in a..b, (f s) ^ 2
  have hM0_nn : 0 ≤ M0_sq := by
    have hr0 : 0 ≤ risk a b f (Θ 0) := intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
    have hf0 : 0 ≤ ∫ s in a..b, (f s) ^ 2 := intervalIntegral.integral_nonneg hab.le (fun _ _ => sq_nonneg _)
    linarith
  set M_wb := Real.sqrt R2_max
  set M_v := Real.sqrt (R2_max + |C0|)
  set M_relu := M_v * (M_wb * max |a| |b| + M_wb)
  set M_c := Real.sqrt (2 * M_relu ^ 2 + 2 * M0_sq / (b - a))
  set C_final := max (max M_wb M_v) M_c
  refine ⟨C_final, fun t ht => ?_⟩
  have hR2_t := hR2_bound t ht
  have hw_le : |Θ t 0| ≤ M_wb := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by unfold R2 at hR2_t; linarith [sq_nonneg (Θ t 1)])
  have hb_le : |Θ t 1| ≤ M_wb := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by unfold R2 at hR2_t; linarith [sq_nonneg (Θ t 0)])
  have hv_le : |Θ t 2| ≤ M_v := by
    have hbal := balancedness hab.le hfc hInt hEq ht
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have : (Θ t 2) ^ 2 = R2 (Θ t) - C0 := by unfold R2; dsimp only [C0]; linarith
    linarith [neg_abs_le C0]
  have hc_le : |Θ t 3| ≤ M_c := by
    have hdesc := energy_descent hab.le hfc hInt hEq ht
    have hint_N : IntervalIntegrable (fun s => (realization (Θ t) s) ^ 2) volume a b :=
      ((realization_continuous (Θ t)).pow 2).intervalIntegrable _ _
    have hint_r : IntervalIntegrable (fun s => (realization (Θ t) s - f s) ^ 2) volume a b :=
      (((realization_continuous (Θ t)).continuousOn.sub hfc).pow 2).intervalIntegrable_of_Icc hab.le
    have hint_f : IntervalIntegrable (fun s => (f s) ^ 2) volume a b :=
      (hfc.pow 2).intervalIntegrable_of_Icc hab.le
    have hN2_le : ∫ s in a..b, (realization (Θ t) s) ^ 2 ≤ M0_sq := by
      have h1 : ∫ s in a..b, (realization (Θ t) s) ^ 2 ≤
          2 * risk a b f (Θ t) + 2 * ∫ s in a..b, (f s) ^ 2 := by
        unfold risk
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (hint_r.const_mul 2) (hint_f.const_mul 2)]
        apply intervalIntegral.integral_mono_on hab.le hint_N ((hint_r.const_mul 2).add (hint_f.const_mul 2))
        intro s _; nlinarith [sq_nonneg (realization (Θ t) s - 2 * f s)]
      dsimp only [M0_sq]; linarith
    have hc2_pt : ∀ s ∈ Set.Icc a b, (Θ t 3) ^ 2 ≤ 2 * (realization (Θ t) s) ^ 2 + 2 * M_relu ^ 2 := by
      intro s hs
      have hsB : |s| ≤ max |a| |b| := by
        rw [abs_le]
        exact ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) hs.1,
               le_trans hs.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
      have hmax : |max (Θ t 0 * s + Θ t 1) 0| ≤ M_wb * max |a| |b| + M_wb := by
        rw [abs_of_nonneg (le_max_right _ _)]
        apply max_le _ (by positivity)
        calc Θ t 0 * s + Θ t 1 ≤ |Θ t 0| * |s| + |Θ t 1| := by
              rw [← abs_mul]; exact le_trans (le_abs_self _) (abs_add_le _ _)
          _ ≤ M_wb * max |a| |b| + M_wb := by gcongr
      have hterm : |Θ t 2 * max (Θ t 0 * s + Θ t 1) 0| ≤ M_relu := by
        rw [abs_mul]; exact mul_le_mul hv_le hmax (abs_nonneg _) (by positivity)
      have htsq : (Θ t 2 * max (Θ t 0 * s + Θ t 1) 0) ^ 2 ≤ M_relu ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hterm 2
      unfold realization
      nlinarith [sq_nonneg (Θ t 3 + 2 * (Θ t 2 * max (Θ t 0 * s + Θ t 1) 0))]
    have hc2_int : (b - a) * (Θ t 3) ^ 2 ≤ 2 * M0_sq + 2 * M_relu ^ 2 * (b - a) := by
      have iL : IntervalIntegrable (fun _ : ℝ => (Θ t 3) ^ 2) volume a b :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have iR : IntervalIntegrable (fun s => 2 * (realization (Θ t) s) ^ 2 + 2 * M_relu ^ 2) volume a b :=
        (hint_N.const_mul 2).add (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hmono := intervalIntegral.integral_mono_on hab.le iL iR hc2_pt
      rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hint_N.const_mul 2)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hmono
      simp only [smul_eq_mul] at hmono
      linarith
    have hc2_le : (Θ t 3) ^ 2 ≤ 2 * M_relu ^ 2 + 2 * M0_sq / (b - a) := by
      have : (Θ t 3) ^ 2 ≤ (2 * M0_sq + 2 * M_relu ^ 2 * (b - a)) / (b - a) :=
        (le_div_iff₀ hba).mpr (by linarith)
      have hrew : (2 * M0_sq + 2 * M_relu ^ 2 * (b - a)) / (b - a) = 2 * M_relu ^ 2 + 2 * M0_sq / (b - a) := by
        have hne : b - a ≠ 0 := ne_of_gt hba
        field_simp; ring
      linarith
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hc2_le
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact le_trans hw_le (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans hb_le (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans hv_le (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans hc_le (le_max_right _ _)

theorem global_boundedness_main :
    ∀ (a b : ℝ), a < b →
    ∀ (f : ℝ → ℝ), (∃ L : NNReal, LipschitzOnWith L f (Set.Icc a b)) →
    ∀ (Θ : ℝ → Fin 4 → ℝ),
      (∀ t : ℝ, 0 ≤ t → IntervalIntegrable (fun u => grad a b f (Θ u)) volume 0 t) →
      (∀ t : ℝ, 0 ≤ t → Θ t = Θ 0 - ∫ u in (0 : ℝ)..t, grad a b f (Θ u)) →
      ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖Θ t‖ ≤ C := by
  intro a b hab f ⟨L, hL⟩ Θ hInt hEq
  have hfc : ContinuousOn f (Set.Icc a b) := hL.continuousOn
  have hba : 0 < b - a := by linarith
  obtain ⟨D_full, hD_full, hfull⟩ := full_active_excursion_bound hab hfc hInt hEq
  obtain ⟨ε1, hε1, C1, hC1, κ1, hκ1, hR1⟩ := right_endpoint_excursion_bound hab hL hInt hEq
  obtain ⟨hIntV, hEqV⟩ := flipV_traj hInt hEq
  obtain ⟨ε2, hε2, C2, hC2, κ2, hκ2, hR2⟩ :=
    right_endpoint_excursion_bound hab (lipschitzOn_neg hL) hIntV hEqV
  obtain ⟨hIntX, hEqX⟩ := flipX_traj hInt hEq
  obtain ⟨ε3, hε3, C3, hC3, κ3, hκ3, hR3⟩ :=
    right_endpoint_excursion_bound (a := -b) (b := -a) (by linarith) (lipschitzOn_comp_neg hL) hIntX hEqX
  obtain ⟨hIntXV, hEqXV⟩ := flipV_traj hIntX hEqX
  obtain ⟨ε4, hε4, C4, hC4, κ4, hκ4, hR4⟩ :=
    right_endpoint_excursion_bound (a := -b) (b := -a) (by linarith)
      (lipschitzOn_neg (lipschitzOn_comp_neg hL)) hIntXV hEqXV
  set ε := min (min ε1 ε2) (min (min ε3 ε4) ((b - a) / 2))
  have hε_pos : 0 < ε := lt_min (lt_min hε1 hε2) (lt_min (lt_min hε3 hε4) (by linarith))
  have hε_le1 : ε ≤ ε1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_le2 : ε ≤ ε2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε_le3 : ε ≤ ε3 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε_le4 : ε ≤ ε4 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_lt_ba : ε < b - a := by
    have : ε ≤ (b - a) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  set C0 := (Θ 0 0) ^ 2 + (Θ 0 1) ^ 2 - (Θ 0 2) ^ 2
  set Pab := 1 + (max |a| |b|) ^ 2
  have hPab_pos : 0 < Pab := by positivity
  set M0_sq := 2 * risk a b f (Θ 0) + 2 * ∫ s in a..b, (f s) ^ 2
  set C_int := Real.sqrt (24 * Pab * M0_sq / ε ^ 3) + 1
  set C_ep := max (max C1 C2) (max C3 C4)
  set Cbase := max (max (R2 (Θ 0) + 1) (4 * |C0| + 4)) (max (C_int + 1) (C_ep + 1))
  have hCbase_pos : 0 < Cbase := lt_of_lt_of_le (by positivity : (0 : ℝ) < 4)
    (le_trans (by linarith [abs_nonneg C0]) (le_trans (le_max_right _ _) (le_max_left _ _)))
  set E_max := max (max (Real.exp (κ1 * ε1 ^ 2)) (Real.exp (κ2 * ε2 ^ 2)))
                   (max (Real.exp (κ3 * ε3 ^ 2)) (Real.exp (κ4 * ε4 ^ 2)))
  have hE_ge1 : 1 ≤ E_max := by
    have : 1 ≤ Real.exp (κ1 * ε1 ^ 2) := Real.one_le_exp (by positivity)
    exact le_trans this (le_trans (le_max_left _ _) (le_max_left _ _))
  set R2_max := max (E_max * Cbase) (2 * (Real.sqrt Cbase + D_full) ^ 2)
  have hR2_max_ge_base : Cbase ≤ R2_max :=
    le_trans (by nlinarith) (le_max_left _ _)
  have hR2_bound : ∀ τ : ℝ, 0 ≤ τ → R2 (Θ τ) ≤ R2_max := by
    intro τ hτ
    by_cases hle : R2 (Θ τ) ≤ Cbase
    · exact le_trans hle hR2_max_ge_base
    push Not at hle
    have hcont_Θ : ContinuousOn Θ (Set.Icc 0 τ) := traj_continuousOn hInt hEq hτ
    have hcont_R2 : ContinuousOn (fun t => R2 (Θ t)) (Set.Icc 0 τ) := by
      unfold R2
      exact (((continuous_apply 0).continuousOn.comp hcont_Θ (mapsTo_univ _ _)).pow 2).add
        (((continuous_apply 1).continuousOn.comp hcont_Θ (mapsTo_univ _ _)).pow 2)
    set S_low := {t ∈ Set.Icc 0 τ | R2 (Θ t) ≤ Cbase}
    have h0_in : (0 : ℝ) ∈ S_low := by
      refine ⟨⟨le_rfl, hτ⟩, ?_⟩
      have : R2 (Θ 0) + 1 ≤ Cbase := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have hSlow_ne : S_low.Nonempty := ⟨0, h0_in⟩
    have hSlow_bdd : BddAbove S_low := ⟨τ, fun t ht => ht.1.2⟩
    have hSlow_closed : IsClosed S_low :=
      hcont_R2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set u := sSup S_low
    have hu_in : u ∈ S_low := hSlow_closed.csSup_mem hSlow_ne hSlow_bdd
    have hu_nn : 0 ≤ u := hu_in.1.1
    have huτ : u < τ := lt_of_le_of_ne hu_in.1.2 (by intro h; rw [h] at hu_in; linarith [hu_in.2])
    have hgt_tail : ∀ t ∈ Set.Ioc u τ, Cbase < R2 (Θ t) := by
      intro t ht; by_contra h; push Not at h
      exact not_lt_of_ge (le_csSup hSlow_bdd ⟨⟨le_trans hu_nn ht.1.le, ht.2⟩, h⟩) ht.1
    have hge_Icc : ∀ t ∈ Set.Icc u τ, Cbase ≤ R2 (Θ t) := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | hlt
      · have hcm : ContinuousOn (fun x => R2 (Θ x)) (Set.Icc u τ) :=
          hcont_R2.mono (fun x hx => ⟨le_trans hu_nn hx.1, hx.2⟩)
        have hct : ContinuousWithinAt (fun x => R2 (Θ x)) (Set.Ioc u τ) u :=
          (hcm u ⟨le_rfl, huτ.le⟩).mono Ioc_subset_Icc_self
        have hne : (𝓝[Set.Ioc u τ] u).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT huτ]; exact nhdsGT_neBot u
        exact ge_of_tendsto hct (eventually_nhdsWithin_of_forall fun x hx => (hgt_tail x hx).le)
      · exact (hgt_tail t ⟨hlt, ht.2⟩).le
    have hR2_u : R2 (Θ u) = Cbase := le_antisymm hu_in.2 (hge_Icc u ⟨le_rfl, huτ.le⟩)
    have hpos_Icc : ∀ t ∈ Set.Icc u τ, 0 < R2 (Θ t) := fun t ht => lt_of_lt_of_le hCbase_pos (hge_Icc t ht)
    have hv_ge1 : ∀ t ∈ Set.Icc u τ, 1 ≤ |Θ t 2| := by
      intro t ht
      have hbal := balancedness hab.le hfc hInt hEq (le_trans hu_nn ht.1)
      have h4 : 4 * |C0| + 4 ≤ R2 (Θ t) :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hge_Icc t ht)
      have hv2 : 1 ≤ (Θ t 2) ^ 2 := by
        have : (Θ t 2) ^ 2 = R2 (Θ t) - C0 := by unfold R2; dsimp only [C0]; linarith
        linarith [le_abs_self C0, abs_nonneg C0]
      nlinarith [sq_abs (Θ t 2), abs_nonneg (Θ t 2)]
    have hno_int : ∀ t ∈ Set.Ioc u τ, ¬ (ε ≤ activeLen a b (Θ t) ∧ activeLen a b (Θ t) < b - a) := by
      intro t ht ⟨hge_ε, hlt_ba⟩
      obtain ⟨hwne, hqIoo, hvw_bd⟩ := activeLen_interior_vw_bound hab hε_pos hfc (Θ t) hge_ε hlt_ba
      have hdesc := energy_descent hab.le hfc hInt hEq (le_trans hu_nn ht.1.le)
      have hvw_sq_le : (Θ t 2 * Θ t 0) ^ 2 ≤ 12 * M0_sq / ε ^ 3 := by
        rw [le_div_iff₀ (pow_pos hε_pos 3)]; dsimp only [M0_sq]; linarith
      set q := -(Θ t 1) / Θ t 0
      have hqB : |q| ≤ max |a| |b| := by
        rw [abs_le]
        exact ⟨le_trans (by linarith [neg_abs_le a, le_max_left |a| |b|]) hqIoo.1.le,
               le_trans hqIoo.2.le (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
      have hb_le : |Θ t 1| ≤ max |a| |b| * |Θ t 0| := by
        have : |Θ t 1| / |Θ t 0| = |q| := by dsimp only [q]; rw [abs_div, abs_neg]
        exact (div_le_iff₀ (abs_pos.mpr hwne)).mp (this.trans_le hqB)
      have hR2_le : R2 (Θ t) ≤ Pab * (Θ t 0) ^ 2 := by
        have hsq : (Θ t 1) ^ 2 ≤ (max |a| |b|) ^ 2 * (Θ t 0) ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg (Θ t 1)) hb_le 2
          rw [sq_abs, mul_pow, sq_abs] at h1
          exact h1
        unfold R2; dsimp only [Pab]; linarith
      have hbal := balancedness hab.le hfc hInt hEq (le_trans hu_nn ht.1.le)
      have hv_sq : R2 (Θ t) / 2 ≤ (Θ t 2) ^ 2 := by
        have h4 : 4 * |C0| + 4 ≤ R2 (Θ t) :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hge_Icc t ⟨ht.1.le, ht.2⟩)
        have : (Θ t 2) ^ 2 = R2 (Θ t) - C0 := by unfold R2; dsimp only [C0]; linarith
        linarith [le_abs_self C0, abs_nonneg C0]
      have hR2_sq : (R2 (Θ t)) ^ 2 ≤ 24 * Pab * M0_sq / ε ^ 3 := by
        have hw_sq : R2 (Θ t) / Pab ≤ (Θ t 0) ^ 2 := (div_le_iff₀ hPab_pos).mpr (by linarith)
        have hR2_nn : 0 ≤ R2 (Θ t) := (hpos_Icc t ⟨ht.1.le, ht.2⟩).le
        have hmul : (R2 (Θ t)) ^ 2 / (2 * Pab) ≤ (Θ t 2 * Θ t 0) ^ 2 := by
          calc (R2 (Θ t)) ^ 2 / (2 * Pab) = (R2 (Θ t) / 2) * (R2 (Θ t) / Pab) := by ring
            _ ≤ (Θ t 2) ^ 2 * (Θ t 0) ^ 2 := mul_le_mul hv_sq hw_sq (div_nonneg hR2_nn hPab_pos.le) (sq_nonneg _)
            _ = (Θ t 2 * Θ t 0) ^ 2 := by ring
        have hcomb := le_trans hmul hvw_sq_le
        rw [div_le_iff₀ (by positivity : 0 < 2 * Pab)] at hcomb
        calc (R2 (Θ t)) ^ 2 ≤ 12 * M0_sq / ε ^ 3 * (2 * Pab) := hcomb
          _ = 24 * Pab * M0_sq / ε ^ 3 := by ring
      have hR2_le_Cint : R2 (Θ t) ≤ C_int := by
        have : R2 (Θ t) ≤ Real.sqrt (24 * Pab * M0_sq / ε ^ 3) := by
          rw [← Real.sqrt_sq (hpos_Icc t ⟨ht.1.le, ht.2⟩).le]
          exact Real.sqrt_le_sqrt hR2_sq
        dsimp only [C_int]; linarith
      have hgt_Cint : C_int < R2 (Θ t) := by
        have : C_int + 1 ≤ Cbase := le_trans (le_max_left _ _) (le_max_right _ _)
        linarith [hgt_tail t ht]
      linarith
    have hcont_act : ContinuousOn (fun t => activeLen a b (Θ t)) (Set.Icc u τ) :=
      (continuousOn_activeLen hab.le).comp (hcont_Θ.mono fun x hx => ⟨le_trans hu_nn hx.1, hx.2⟩) hpos_Icc
    have hact_range : ∀ t ∈ Set.Icc u τ, 0 ≤ activeLen a b (Θ t) ∧ activeLen a b (Θ t) ≤ b - a := by
      intro t ht; unfold activeLen; split_ifs with hw hwn hb1
      · have h1 : a ≤ max a (min b (-Θ t 1 / Θ t 0)) := le_max_left _ _
        have h2 : max a (min b (-Θ t 1 / Θ t 0)) ≤ b := max_le hab.le (min_le_left _ _)
        exact ⟨by linarith, by linarith⟩
      · have h1 : a ≤ max a (min b (-Θ t 1 / Θ t 0)) := le_max_left _ _
        have h2 : max a (min b (-Θ t 1 / Θ t 0)) ≤ b := max_le hab.le (min_le_left _ _)
        exact ⟨by linarith, by linarith⟩
      · exact ⟨hba.le, le_rfl⟩
      · exact ⟨le_rfl, hba.le⟩
    rcases (hact_range τ ⟨huτ.le, le_rfl⟩).2.eq_or_lt with hfull_τ | hlt_τ
    · have hall_full : ∀ t ∈ Set.Icc u τ, activeLen a b (Θ t) = b - a := by
        intro t ht
        rcases ht.1.eq_or_lt with rfl | hlt_u
        · have hcm : ContinuousWithinAt (fun x => activeLen a b (Θ x)) (Set.Ioc u τ) u :=
            (hcont_act u ⟨le_rfl, huτ.le⟩).mono Ioc_subset_Icc_self
          have hne : (𝓝[Set.Ioc u τ] u).NeBot := by
            rw [nhdsWithin_Ioc_eq_nhdsGT huτ]; exact nhdsGT_neBot u
          have hIoc : ∀ x ∈ Set.Ioc u τ, activeLen a b (Θ x) = b - a := by
            intro x hx; by_contra hne_x
            have hx_lt : activeLen a b (Θ x) < b - a :=
              lt_of_le_of_ne (hact_range x ⟨hx.1.le, hx.2⟩).2 hne_x
            have hx_lt_ε : activeLen a b (Θ x) < ε := by
              by_contra hge_ε; push Not at hge_ε; exact hno_int x hx ⟨hge_ε, hx_lt⟩
            have hsub : Set.Icc x τ ⊆ Set.Icc u τ := fun y hy => ⟨le_trans hx.1.le hy.1, hy.2⟩
            have hivt := intermediate_value_Icc hx.2 (hcont_act.mono hsub)
              ⟨hx_lt_ε.le, by rw [hfull_τ]; exact hε_lt_ba.le⟩
            obtain ⟨c, hc, hc_eq⟩ := hivt
            dsimp only at hc_eq
            exact hno_int c ⟨lt_of_lt_of_le hx.1 hc.1, hc.2⟩ ⟨hc_eq.ge, by rw [hc_eq]; exact hε_lt_ba⟩
          exact tendsto_nhds_unique hcm
            (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hIoc x hx).symm))
        · by_contra hne_t
          have ht_lt : activeLen a b (Θ t) < b - a :=
            lt_of_le_of_ne (hact_range t ht).2 hne_t
          have ht_lt_ε : activeLen a b (Θ t) < ε := by
            by_contra hge_ε; push Not at hge_ε; exact hno_int t ⟨hlt_u, ht.2⟩ ⟨hge_ε, ht_lt⟩
          have hsub : Set.Icc t τ ⊆ Set.Icc u τ := fun y hy => ⟨le_trans ht.1 hy.1, hy.2⟩
          have hivt := intermediate_value_Icc ht.2 (hcont_act.mono hsub)
            ⟨ht_lt_ε.le, by rw [hfull_τ]; exact hε_lt_ba.le⟩
          obtain ⟨c, hc, hc_eq⟩ := hivt
          dsimp only at hc_eq
          exact hno_int c ⟨lt_of_lt_of_le hlt_u hc.1, hc.2⟩ ⟨hc_eq.ge, by rw [hc_eq]; exact hε_lt_ba⟩
      obtain ⟨hd0, hd1⟩ := hfull u τ hu_nn huτ (fun t ht => ⟨hpos_Icc t ht, hv_ge1 t ht, hall_full t ht⟩)
      have hw_u : |Θ u 0| ≤ Real.sqrt Cbase := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [← hR2_u]; unfold R2; linarith [sq_nonneg (Θ u 1)])
      have hb_u : |Θ u 1| ≤ Real.sqrt Cbase := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by rw [← hR2_u]; unfold R2; linarith [sq_nonneg (Θ u 0)])
      have hw_τ : |Θ τ 0| ≤ Real.sqrt Cbase + D_full := by
        have := abs_add_le (Θ τ 0 - Θ u 0) (Θ u 0); simp only [sub_add_cancel] at this; linarith
      have hb_τ : |Θ τ 1| ≤ Real.sqrt Cbase + D_full := by
        have := abs_add_le (Θ τ 1 - Θ u 1) (Θ u 1); simp only [sub_add_cancel] at this; linarith
      have hsq0 : (Θ τ 0) ^ 2 ≤ (Real.sqrt Cbase + D_full) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw_τ 2
      have hsq1 : (Θ τ 1) ^ 2 ≤ (Real.sqrt Cbase + D_full) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb_τ 2
      have hR2_le : R2 (Θ τ) ≤ 2 * (Real.sqrt Cbase + D_full) ^ 2 := by unfold R2; linarith
      exact le_trans hR2_le (le_max_right _ _)
    · have hτ_lt_ε : activeLen a b (Θ τ) < ε := by
        by_contra hge_ε; push Not at hge_ε; exact hno_int τ ⟨huτ, le_rfl⟩ ⟨hge_ε, hlt_τ⟩
      have hall_le_ε : ∀ t ∈ Set.Icc u τ, activeLen a b (Θ t) ≤ ε := by
        intro t ht
        rcases ht.1.eq_or_lt with rfl | hlt_u
        · have hIoc : ∀ x ∈ Set.Ioc u τ, activeLen a b (Θ x) < ε := by
            intro x hx; by_contra hge_ε; push Not at hge_ε
            have hsub : Set.Icc x τ ⊆ Set.Icc u τ := fun y hy => ⟨le_trans hx.1.le hy.1, hy.2⟩
            have hivt := intermediate_value_Icc' hx.2 (hcont_act.mono hsub) ⟨hτ_lt_ε.le, hge_ε⟩
            obtain ⟨c, hc, hc_eq⟩ := hivt
            dsimp only at hc_eq
            exact hno_int c ⟨lt_of_lt_of_le hx.1 hc.1, hc.2⟩ ⟨hc_eq.ge, by rw [hc_eq]; exact hε_lt_ba⟩
          have hct : ContinuousWithinAt (fun x => activeLen a b (Θ x)) (Set.Ioc u τ) u :=
            (hcont_act u ⟨le_rfl, huτ.le⟩).mono Ioc_subset_Icc_self
          have hne : (𝓝[Set.Ioc u τ] u).NeBot := by
            rw [nhdsWithin_Ioc_eq_nhdsGT huτ]; exact nhdsGT_neBot u
          exact le_of_tendsto hct (eventually_nhdsWithin_of_forall fun x hx => (hIoc x hx).le)
        · by_contra hgt_ε; push Not at hgt_ε
          have hsub : Set.Icc t τ ⊆ Set.Icc u τ := fun y hy => ⟨le_trans ht.1 hy.1, hy.2⟩
          have hivt := intermediate_value_Icc' ht.2 (hcont_act.mono hsub) ⟨hτ_lt_ε.le, hgt_ε.le⟩
          obtain ⟨c, hc, hc_eq⟩ := hivt
          dsimp only at hc_eq
          exact hno_int c ⟨lt_of_lt_of_le hlt_u hc.1, hc.2⟩ ⟨hc_eq.ge, by rw [hc_eq]; exact hε_lt_ba⟩
      have hall_lt_ba : ∀ t ∈ Set.Icc u τ, activeLen a b (Θ t) < b - a :=
        fun t ht => lt_of_le_of_lt (hall_le_ε t ht) hε_lt_ba
      rcases (hact_range τ ⟨huτ.le, le_rfl⟩).1.eq_or_lt with hτ_zero | hτ_pos
      · have hall_zero : ∀ t ∈ Set.Icc u τ, activeLen a b (Θ t) = 0 := by
          intro t ht
          rcases (hact_range t ht).1.eq_or_lt with h0 | hpos_t
          · exact h0.symm
          · exfalso
            exact no_zero_crossing_activeLen hab hfc hInt hEq hu_nn huτ hpos_Icc hall_lt_ba
              ⟨⟨t, ht, hpos_t⟩, ⟨τ, ⟨huτ.le, le_rfl⟩, hτ_zero.symm⟩⟩
        have hle_u := activeLen_zero_R2_le hab hfc hInt hEq hu_nn huτ hpos_Icc hall_zero
        linarith
      · have hall_pos : ∀ t ∈ Set.Icc u τ, 0 < activeLen a b (Θ t) := by
          intro t ht
          rcases (hact_range t ht).1.eq_or_lt with h0 | hpos_t
          · exfalso
            exact no_zero_crossing_activeLen hab hfc hInt hEq hu_nn huτ hpos_Icc hall_lt_ba
              ⟨⟨τ, ⟨huτ.le, le_rfl⟩, hτ_pos⟩, ⟨t, ht, h0.symm⟩⟩
          · exact hpos_t
        have hw_ne0 : ∀ t ∈ Set.Icc u τ, Θ t 0 ≠ 0 := by
          intro t ht hw0
          have h1 := hall_pos t ht; have h2 := hall_lt_ba t ht
          unfold activeLen at h1 h2; rw [hw0] at h1 h2
          simp only [lt_self_iff_false, ↓reduceIte] at h1 h2
          split_ifs at h1 h2 <;> linarith
        have hv_ne0 : ∀ t ∈ Set.Icc u τ, Θ t 2 ≠ 0 := fun t ht hv0 => by
          have := hv_ge1 t ht; rw [hv0, abs_zero] at this; linarith
        have hcont_w : ContinuousOn (fun t => Θ t 0) (Set.Icc u τ) :=
          (continuous_apply 0).continuousOn.comp (hcont_Θ.mono fun x hx => ⟨le_trans hu_nn hx.1, hx.2⟩) (mapsTo_univ _ _)
        have hcont_v : ContinuousOn (fun t => Θ t 2) (Set.Icc u τ) :=
          (continuous_apply 2).continuousOn.comp (hcont_Θ.mono fun x hx => ⟨le_trans hu_nn hx.1, hx.2⟩) (mapsTo_univ _ _)
        have hsign_const : ∀ (g : ℝ → ℝ), ContinuousOn g (Set.Icc u τ) → (∀ t ∈ Set.Icc u τ, g t ≠ 0) →
            (∀ t ∈ Set.Icc u τ, 0 < g t) ∨ (∀ t ∈ Set.Icc u τ, g t < 0) := by
          intro g hg hne
          rcases lt_or_gt_of_ne (hne u ⟨le_rfl, huτ.le⟩) with hneg | hpos_u
          · right; intro t ht; by_contra h; push Not at h
            have hgt : 0 < g t := lt_of_le_of_ne h (Ne.symm (hne t ht))
            have hsub : Set.Icc u t ⊆ Set.Icc u τ := fun x hx => ⟨hx.1, le_trans hx.2 ht.2⟩
            obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc ht.1 (hg.mono hsub) ⟨hneg.le, hgt.le⟩
            exact hne c (hsub hc) hc0
          · left; intro t ht; by_contra h; push Not at h
            have hlt : g t < 0 := lt_of_le_of_ne h (hne t ht)
            have hsub : Set.Icc u t ⊆ Set.Icc u τ := fun x hx => ⟨hx.1, le_trans hx.2 ht.2⟩
            obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 (hg.mono hsub) ⟨hlt.le, hpos_u.le⟩
            exact hne c (hsub hc) hc0
        have hC_ge : ∀ t ∈ Set.Icc u τ, C1 ≤ R2 (Θ t) ∧ C2 ≤ R2 (Θ t) ∧ C3 ≤ R2 (Θ t) ∧ C4 ≤ R2 (Θ t) := by
          intro t ht
          have h1 : C_ep + 1 ≤ R2 (Θ t) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hge_Icc t ht)
          refine ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (by linarith),
                  le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (by linarith),
                  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith),
                  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)⟩
        rcases hsign_const _ hcont_w hw_ne0 with hw_pos | hw_neg <;>
        rcases hsign_const _ hcont_v hv_ne0 with hv_pos | hv_neg
        · have hbd := hR1 u τ hu_nn huτ (fun t ht =>
            ⟨(hC_ge t ht).1, hw_pos t ht, hv_pos t ht, hall_pos t ht, le_trans (hall_le_ε t ht) hε_le1⟩)
          rw [hR2_u] at hbd
          have hE : Real.exp (κ1 * ε1 ^ 2) ≤ E_max := le_trans (le_max_left _ _) (le_max_left _ _)
          exact le_trans hbd (le_trans (mul_le_mul_of_nonneg_right hE hCbase_pos.le) (le_max_left _ _))
        · have hbd := hR2 u τ hu_nn huτ (fun t ht => by
            rw [flipV_R2, flipV_activeLen]
            refine ⟨(hC_ge t ht).2.1, ?_, ?_, hall_pos t ht, le_trans (hall_le_ε t ht) hε_le2⟩
            · rw [flipV_0]; exact hw_pos t ht
            · rw [flipV_2]; linarith [hv_neg t ht])
          rw [flipV_R2, flipV_R2, hR2_u] at hbd
          have hE : Real.exp (κ2 * ε2 ^ 2) ≤ E_max := le_trans (le_max_right _ _) (le_max_left _ _)
          exact le_trans hbd (le_trans (mul_le_mul_of_nonneg_right hE hCbase_pos.le) (le_max_left _ _))
        · have hbd := hR3 u τ hu_nn huτ (fun t ht => by
            rw [flipX_R2, flipX_activeLen hab.le]
            refine ⟨(hC_ge t ht).2.2.1, ?_, ?_, hall_pos t ht, le_trans (hall_le_ε t ht) hε_le3⟩
            · rw [flipX_0]; linarith [hw_neg t ht]
            · rw [flipX_2]; exact hv_pos t ht)
          rw [flipX_R2, flipX_R2, hR2_u] at hbd
          have hE : Real.exp (κ3 * ε3 ^ 2) ≤ E_max := le_trans (le_max_left _ _) (le_max_right _ _)
          exact le_trans hbd (le_trans (mul_le_mul_of_nonneg_right hE hCbase_pos.le) (le_max_left _ _))
        · have hbd := hR4 u τ hu_nn huτ (fun t ht => by
            rw [flipV_R2, flipX_R2, flipV_activeLen, flipX_activeLen hab.le]
            refine ⟨(hC_ge t ht).2.2.2, ?_, ?_, hall_pos t ht, le_trans (hall_le_ε t ht) hε_le4⟩
            · rw [flipV_0, flipX_0]; linarith [hw_neg t ht]
            · rw [flipV_2, flipX_2]; linarith [hv_neg t ht])
          rw [flipV_R2, flipX_R2, flipV_R2, flipX_R2, hR2_u] at hbd
          have hE : Real.exp (κ4 * ε4 ^ 2) ≤ E_max := le_trans (le_max_right _ _) (le_max_right _ _)
          exact le_trans hbd (le_trans (mul_le_mul_of_nonneg_right hE hCbase_pos.le) (le_max_left _ _))
  exact norm_bound_of_R2_bound hab hfc hInt hEq hR2_bound

end OMAProof_arxiv_2207_06246

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_06246.main :=
  OMAProof_arxiv_2207_06246.global_boundedness_main
