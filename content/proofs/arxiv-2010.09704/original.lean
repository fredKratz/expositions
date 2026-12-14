import OMAStatements.S_arxiv_2010_09704

namespace OMA.HyperbolicCapacity

open OMA.S_arxiv_2010_09704 Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ComplexConjugate Convolution ContDiff ENNReal InnerProductSpace Laplacian NNReal

private def unitDisk : Set ℂ := Metric.ball 0 1

@[simp] private theorem mem_unitDisk {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 := by
  simp [unitDisk, Metric.mem_ball]

private theorem norm_realCast {x : ℝ} (hx : 0 ≤ x) : ‖(x : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]

private abbrev symmetricTriangle (r : ℝ) (c : ℂ) : Set ℂ :=
  hypTriangle ((-r : ℝ) : ℂ) (r : ℂ) c

private theorem hull_three_mem {a b c z : ℂ} :
    z ∈ convexHull ℝ ({a, b, c} : Set ℂ) ↔
      ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
        u • a + v • b + w • c = z := by
  constructor
  · apply convexHull_min
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · rintro x ⟨u, v, w, hu, hv, hw, h, rfl⟩ y ⟨u', v', w', hu', hv', hw', h', rfl⟩
        α β hα hβ hab
      refine ⟨α * u + β * u', α * v + β * v', α * w + β * w',
        by positivity, by positivity, by positivity, ?_, ?_⟩
      · linear_combination α * h + β * h' + hab
      · apply Complex.ext <;> simp <;> ring
  · rintro ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
    refine mem_convexHull_of_exists_fintype (![u, v, w] : Fin 3 → ℝ)
      (![a, b, c] : Fin 3 → ℂ) ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> assumption
    · simpa [Fin.sum_univ_three] using hsum
    · intro i
      fin_cases i <;> simp
    · simp [Fin.sum_univ_three]

private theorem norm_kleinToPoincare (z : ℂ) :
    ‖kleinToPoincare z‖ = ‖z‖ / (1 + Real.sqrt (1 - ‖z‖ ^ 2)) := by
  rw [kleinToPoincare, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  positivity

private theorem kleinHull_norm_le {a b c w : ℂ} {r : ℝ}
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r)
    (hw : w ∈ convexHull ℝ {a,b,c}) : ‖w‖ ≤ r := by
  have hh : w ∈ Metric.closedBall (0 : ℂ) r := convexHull_min (fun z hz => by
    rcases mem_insert_iff.mp hz with rfl | hz
    · simpa [Metric.mem_closedBall] using ha
    rcases mem_insert_iff.mp hz with rfl | hz
    · simpa [Metric.mem_closedBall] using hb
    rw [mem_singleton_iff.mp hz]
    simpa [Metric.mem_closedBall] using hc) (convex_closedBall _ _) hw
  simpa [Metric.mem_closedBall] using hh

private theorem hypTriangle_in_disk {a b c : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) :
    hypTriangle a b c ⊆ Metric.ball 0 1 := by
  rintro z ⟨w, hw, rfl⟩
  have hw' : w ∈ Metric.ball (0 : ℂ) 1 := by
    refine convexHull_min ?_ (convex_ball 0 1) hw
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simpa [Metric.mem_ball] using (by assumption : ‖x‖ < 1)
  have hw₁ : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw'
  rw [Metric.mem_ball, dist_zero_right, norm_kleinToPoincare, div_lt_iff₀ (by positivity)]
  simp only [one_mul]
  linarith [Real.sqrt_nonneg (1 - ‖w‖ ^ 2)]

private theorem hypTriangle_compact (a b c : ℂ) : IsCompact (hypTriangle a b c) := by
  have hcont : Continuous kleinToPoincare := by
    unfold kleinToPoincare
    apply continuous_id.div
    · exact Complex.continuous_ofReal.comp (by fun_prop)
    · intro z
      exact_mod_cast (show 1 + Real.sqrt (1 - ‖z‖ ^ 2) ≠ 0 by positivity)
  exact ((Set.toFinite ({a, b, c} : Set ℂ)).isCompact_convexHull ℝ).image hcont

private def mirror (x : ℂ) : ℂ := ⟨-x.re, x.im⟩

private theorem mirror_hull_subset_right {r : ℝ} {c z : ℂ}
    (hr : 0 < r) (hc : 0 ≤ c.re) (hz : 0 ≤ z.re)
    (hm : mirror z ∈ convexHull ℝ ({(-(r : ℂ)), (r : ℂ), c} : Set ℂ)) :
    z ∈ convexHull ℝ ({(-(r : ℂ)), (r : ℂ), c} : Set ℂ) := by
  obtain ⟨u, v, w, hu, hv, hw, hsum, heq⟩ := hull_three_mem.mp hm
  have hy := congrArg Complex.im heq
  have hx := congrArg Complex.re heq
  simp [mirror] at hx hy
  let d := z.re / r
  have hd : 0 ≤ d := div_nonneg hz hr.le
  have hdr : d * r = z.re := div_mul_cancel₀ _ hr.ne'
  have hwc : 0 ≤ w * c.re := mul_nonneg hw hc
  have hmove : d ≤ u := by
    apply (mul_le_mul_iff_left₀ hr).mp
    rw [hdr]
    nlinarith [mul_nonneg hv hr.le]
  refine hull_three_mem.mpr ⟨u - d, v + d, w, sub_nonneg.mpr hmove,
    add_nonneg hv hd, hw, by linarith, ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.neg_re, Complex.ofReal_re]
    nlinarith
  · simpa using hy

private theorem disk_plateau_function {n : ℕ∞} {E : Set ℂ} (hE : IsCompact E)
    (hD : E ⊆ Metric.ball 0 1) :
    ∃ u : ℂ → ℝ, ContDiff ℝ n u ∧ HasCompactSupport u ∧
      tsupport u ⊆ Metric.ball 0 1 ∧ ∀ z ∈ E, u =ᶠ[𝓝 z] (fun _ => 1) := by
  by_cases hne : E.Nonempty
  · obtain ⟨z, hz, hmax⟩ := hE.exists_isMaxOn hne continuous_norm.continuousOn
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hD hz
    let r := (1 + ‖z‖) / 2
    let R := (1 + r) / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hr' : r < 1 := by dsimp [r]; linarith
    have hf : r < R := by dsimp [R]; linarith
    have hR : R < 1 := by dsimp [R]; linarith
    let u : ContDiffBump (0 : ℂ) := ⟨r, R, hr, hf⟩
    refine ⟨u, u.contDiff, u.hasCompactSupport, ?_, ?_⟩
    · rw [u.tsupport_eq]
      exact Metric.closedBall_subset_ball hR
    · intro x hx
      apply u.eventuallyEq_one_of_mem_ball
      have hxr : ‖x‖ ≤ ‖z‖ := hmax hx
      simp only [Metric.mem_ball, dist_zero_right, u]
      dsimp [r]
      linarith only [hxr, hz']
  · refine ⟨0, contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
    · simp
    · intro z hz
      exact (hne ⟨z, hz⟩).elim

private theorem is_admissible_test {E : Set ℂ} (hE : IsCompact E)
    (hD : E ⊆ Metric.ball 0 1) :
    ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      tsupport u ⊆ Metric.ball 0 1 ∧ ∀ z ∈ E, 1 ≤ u z := by
  obtain ⟨u, hu, hC, hS, hP⟩ := disk_plateau_function (n := 1) hE hD
  exact ⟨u, hu, hC, hS, fun z hz => (hP _ hz).self_of_nhds.ge⟩

private theorem compact_support_in_disk {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [Zero F] {u : E → F} (h : tsupport u ⊆ Metric.ball 0 1) : HasCompactSupport u :=
  (isCompact_closedBall (0 : E) 1).of_isClosed_subset isClosed_closure
    (h.trans Metric.ball_subset_closedBall)

private theorem cap_le_trial {K : Set ℂ} {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hs : tsupport u ⊆ unitDisk) (hK : ∀ z ∈ K, 1 ≤ u z) :
    cap K ≤ ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  unfold cap
  refine csInf_le ?_ ⟨u, hu, compact_support_in_disk hs, hs, hK, rfl⟩
  use 0
  rintro _ ⟨v, _, _, _, _, rfl⟩
  exact integral_nonneg fun z => sq_nonneg _

private theorem cap_mono_compact {E F : Set ℂ} (hEF : E ⊆ F)
    (hF : IsCompact F) (hD : F ⊆ Metric.ball 0 1) : cap E ≤ cap F := by
  obtain ⟨v, hv, hv₁, hv₂, hv₃⟩ := is_admissible_test hF hD
  unfold cap
  refine le_csInf ?_ ?_
  · exact ⟨∫ z, ‖fderiv ℝ v z‖ ^ 2, v, hv, hv₁, hv₂, hv₃, rfl⟩
  · rintro _ ⟨u, hu, _, hu₂, hu₃, rfl⟩
    exact cap_le_trial hu hu₂ (fun z hz => hu₃ z (hEF hz))


private noncomputable def diskMove (a z : ℂ) : ℂ :=
  (z - a) / (1 - conj a * z)

private noncomputable def poincareToKlein (z : ℂ) : ℂ :=
  (2 : ℂ) * z / ((1 + ‖z‖ ^ 2 : ℝ) : ℂ)

private theorem klein_inverse_left {z : ℂ} (hz : ‖z‖ < 1) :
    poincareToKlein (kleinToPoincare z) = z := by
  let s := Real.sqrt (1 - ‖z‖ ^ 2)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
  have hs₁ : 1 + s ≠ 0 := by positivity
  have hnorm : ‖kleinToPoincare z‖ ^ 2 = (1 - s) / (1 + s) := by
    rw [norm_kleinToPoincare]
    change (‖z‖ / (1 + s)) ^ 2 = (1 - s) / (1 + s)
    field_simp [hs₁]
    nlinarith
  have hd : 1 + (1 - s) / (1 + s) = 2 / (1 + s) := by
    field_simp [hs₁]
    ring
  have hs₂ : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast hs₁
  unfold poincareToKlein
  rw [hnorm, hd]
  change (2 : ℂ) * (z / ((1 + s : ℝ) : ℂ)) / ((2 / (1 + s) : ℝ) : ℂ) = z
  push_cast
  field_simp [hs₂]

private theorem poincareToKlein_in_disk {z : ℂ} (hz : ‖z‖ < 1) :
    ‖poincareToKlein z‖ < 1 := by
  have hm : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [poincareToKlein, norm_div, norm_mul, hm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity), one_mul]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hz.ne)]

private theorem klein_inverse_right {z : ℂ} (hz : ‖z‖ < 1) :
    kleinToPoincare (poincareToKlein z) = z := by
  have hnorm : ‖poincareToKlein z‖ = 2 * ‖z‖ / (1 + ‖z‖ ^ 2) := by
    have hm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [poincareToKlein, norm_div, norm_mul, hm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hp : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hsq : 1 - ‖poincareToKlein z‖ ^ 2 = ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) ^ 2 := by
    rw [hnorm]
    field_simp [hp.ne']
    ring
  have hsum : 1 + (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) = 2 / (1 + ‖z‖ ^ 2) := by
    field_simp [hp.ne']
    ring
  have hq : 0 ≤ (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) :=
    div_nonneg (by nlinarith [norm_nonneg z]) hp.le
  rw [kleinToPoincare, hsq, Real.sqrt_sq hq, hsum]
  unfold poincareToKlein
  have hp' : (1 + (‖z‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hp.ne'
  rw [Complex.ofReal_div]
  push_cast
  field_simp [hp']

private theorem diskMove_denom_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - conj a * z ≠ 0 := by
  intro h
  have he : ‖a‖ * ‖z‖ = 1 := by
    simpa using congrArg norm (sub_eq_zero.mp h).symm
  have h₁ := mul_le_mul_of_nonneg_left hz.le (norm_nonneg a)
  linarith

private theorem diskMove_norm {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖diskMove a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 := by
  have hne := diskMove_denom_ne ha hz
  have hden : 0 < Complex.normSq (1 - conj a * z) := Complex.normSq_pos.mpr hne
  simp only [diskMove, ← Complex.normSq_eq_norm_sq, Complex.normSq_div]
  apply (eq_div_iff hden.ne').2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hden.ne']
  simp only [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_conj,
    Complex.normSq_one, one_mul]
  have he : ((z * conj a).re) = (conj (conj a * z)).re := by
    rw [Complex.conj_re, mul_comm]
  rw [he]
  ring

private theorem diskMove_in_disk {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskMove a z‖ < 1 := by
  have h : 0 < 1 - ‖diskMove a z‖ ^ 2 := by
    rw [diskMove_norm ha hz]
    apply div_pos (mul_pos _ _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (diskMove_denom_ne ha hz)))
    · nlinarith [norm_nonneg a]
    · nlinarith [norm_nonneg z]
  nlinarith [norm_nonneg (diskMove a z)]

private theorem diskMove_inverse {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    diskMove (-a) (diskMove a z) = z := by
  have h₁ := diskMove_denom_ne ha hz
  have h₂ := diskMove_denom_ne (by simpa using ha : ‖-a‖ < 1) (diskMove_in_disk ha hz)
  let d := 1 - conj a * z
  let q := (z - a) / d
  have hq : q * d = z - a := div_mul_cancel₀ _ h₁
  change (q - -a) / (1 - conj (-a) * q) = z
  apply (div_eq_iff h₂).2
  simp only [map_neg, sub_neg_eq_add, neg_mul, sub_neg_eq_add]
  apply mul_right_cancel₀ h₁
  calc
    (q + a) * d = z - a + a * d := by rw [add_mul, hq]
    _ = z * (d + conj a * (z - a)) := by dsimp [d]; ring
    _ = (z * (1 + conj a * q)) * d := by
      rw [mul_assoc, add_mul, one_mul, mul_assoc, hq]

private theorem diskMove_difference {a z w : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    diskMove a z - diskMove a w =
      (1 - (‖a‖ ^ 2 : ℝ)) * (z - w) / ((1 - conj a * z) * (1 - conj a * w)) := by
  have h₁ := diskMove_denom_ne ha hz
  have h₂ := diskMove_denom_ne ha hw
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  unfold diskMove
  apply (eq_div_iff (mul_ne_zero h₁ h₂)).2
  rw [sub_mul, ← mul_assoc, div_mul_cancel₀ _ h₁]
  rw [show (1 - conj a * z) * (1 - conj a * w) =
    (1 - conj a * w) * (1 - conj a * z) by ring,
    ← mul_assoc, div_mul_cancel₀ _ h₂]
  ring

private theorem hasDerivAt_diskMove {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (diskMove a) ((1 - (‖a‖ ^ 2 : ℝ)) / (1 - conj a * z) ^ 2) z := by
  have h₁ : HasDerivAt (fun x : ℂ => x - a) 1 z := (hasDerivAt_id z).sub_const a
  have h₂ : HasDerivAt (fun x : ℂ => 1 - conj a * x) (-conj a) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj a)).const_sub 1
  have hnum : (1 : ℂ) * (1 - conj a * z) - (z - a) * (-conj a) =
      1 - (‖a‖ ^ 2 : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    ring
  have h := h₁.div h₂ (diskMove_denom_ne ha hz)
  rw [hnum] at h
  exact h


private theorem det_complex_scale (a : ℂ) :
    (a • (1 : ℂ →L[ℝ] ℂ)).det = ‖a‖ ^ 2 := by
  change ((a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap).det = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]

private theorem norm_comp_complex_scale (L : ℂ →L[ℝ] ℝ) (a : ℂ) :
    ‖L.comp (a • (1 : ℂ →L[ℝ] ℂ))‖ = ‖L‖ * ‖a‖ := by
  let R : ℂ →L[ℝ] ℂ := a • 1
  let S : ℂ →L[ℝ] ℂ := a⁻¹ • 1
  have hR : ‖R‖ = ‖a‖ := by simp [R, norm_smul]
  change ‖L.comp R‖ = _
  apply le_antisymm
  · simpa only [hR] using L.opNorm_comp_le R
  · by_cases h : a = 0
    · simp [h]
    · have hS : ‖S‖ = ‖a‖⁻¹ := by simp [S, norm_smul]
      have he : (L.comp R).comp S = L := by
        ext x
        simp [R, S, h]
      have hi := (L.comp R).opNorm_comp_le S
      rw [he, hS, ← div_eq_mul_inv] at hi
      exact (le_div_iff₀ (norm_pos_iff.mpr h)).mp hi

private theorem diskMove_maps_bijective {a : ℂ} (ha : ‖a‖ < 1) :
    BijOn (diskMove a) (Metric.ball 0 1) (Metric.ball 0 1) := by
  have hn : ‖-a‖ < 1 := by simpa using ha
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simpa [Metric.mem_ball] using diskMove_in_disk ha (by simpa [Metric.mem_ball] using hz)
  · intro z hz w hw h
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw
    simpa only [diskMove_inverse ha hz', diskMove_inverse ha hw'] using
      congrArg (diskMove (-a)) h
  · intro z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    refine ⟨diskMove (-a) z, ?_, ?_⟩
    · simpa [Metric.mem_ball] using diskMove_in_disk hn hz'
    · simpa only [neg_neg] using diskMove_inverse hn hz'

private theorem diskMove_jac {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    (fderiv ℝ (diskMove a) z).det =
      ((1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2) ^ 2 := by
  rw [(hasDerivAt_diskMove ha hz).complexToReal_fderiv.fderiv, det_complex_scale]
  rw [norm_div, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by nlinarith [norm_nonneg a])]

private theorem hypArea_diskMove {a : ℂ} (ha : ‖a‖ < 1) {K : Set ℂ}
    (hK : MeasurableSet K) (hD : K ⊆ Metric.ball 0 1) :
    hypArea (diskMove a '' K) = hypArea K := by
  have h (z : ℂ) (hz : z ∈ K) : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hD hz
  unfold hypArea
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK (f' := fderiv ℝ (diskMove a))
    (fun z hz => (hasDerivAt_diskMove ha (h z hz)).complexToReal_fderiv.differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    ((diskMove_maps_bijective ha).injOn.mono hD)]
  apply setIntegral_congr_fun hK
  intro z hz
  change |(fderiv ℝ (diskMove a) z).det| * _ = _
  rw [diskMove_jac ha (h z hz), abs_of_nonneg (sq_nonneg _), diskMove_norm ha (h z hz)]
  have ha₀ : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
  have hz₀ : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z, h z hz]
  have hd : ‖1 - conj a * z‖ ≠ 0 := norm_ne_zero_iff.mpr (diskMove_denom_ne ha (h z hz))
  generalize ‖1 - conj a * z‖ = d at hd ⊢
  field_simp [ha₀, hz₀, hd]

private theorem delta_diskMove {a z w : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    delta (diskMove a z) (diskMove a w) = delta z w := by
  unfold delta
  rw [diskMove_difference ha hz hw, diskMove_norm ha hz, diskMove_norm ha hw,
    norm_div, norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [norm_nonneg a])]
  have ha₀ : 1 - ‖a‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg a]
  have hz₀ : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  have hw₀ : 1 - ‖w‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg w]
  have hdz : ‖1 - conj a * z‖ ≠ 0 := norm_ne_zero_iff.mpr (diskMove_denom_ne ha hz)
  have hdw : ‖1 - conj a * w‖ ≠ 0 := norm_ne_zero_iff.mpr (diskMove_denom_ne ha hw)
  generalize ‖1 - conj a * z‖ = bz at hdz ⊢
  generalize ‖1 - conj a * w‖ = bw at hdw ⊢
  field_simp [ha₀, hz₀, hw₀, hdz, hdw]

private def energyJacobian (f : ℂ → ℂ) (D : Set ℂ) : Prop :=
  ∀ z ∈ D, ∀ A : ℂ →L[ℝ] ℝ,
    ‖A.comp (fderiv ℝ f z)‖ ^ 2 = |(fderiv ℝ f z).det| * ‖A‖ ^ 2

private theorem analytic_energyJacobian {f : ℂ → ℂ} {D : Set ℂ}
    (h : ∀ z ∈ D, HasDerivAt f (deriv f z) z) : energyJacobian f D := by
  intro z hz A
  rw [(h z hz).complexToReal_fderiv.fderiv, norm_comp_complex_scale, det_complex_scale,
    abs_of_nonneg (sq_nonneg _), mul_pow, mul_comm]

private theorem conformal_trial {D E : Set ℂ} (hD : IsOpen D) {f g : ℂ → ℂ}
    (hbij : BijOn f D E) (hback : MapsTo g E D) (hinv : LeftInvOn g f D)
    (hf : ContDiffOn ℝ 1 f D) (hg : ContinuousOn g E)
    (hJac : energyJacobian f D) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 1 u) (hcs : HasCompactSupport u) (hs : tsupport u ⊆ E) :
    ∃ v : ℂ → ℝ, ContDiff ℝ 1 v ∧ HasCompactSupport v ∧ tsupport v ⊆ D ∧
      (∀ z ∈ D, v z = u (f z)) ∧
      (∫ z, ‖fderiv ℝ v z‖ ^ 2) = ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  classical
  let v : ℂ → ℝ := fun z => if z ∈ D then u (f z) else 0
  let K := g '' tsupport u
  have hK : IsCompact K := hcs.image_of_continuousOn (hg.mono hs)
  have hKD : K ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact hback (hs hz)
  have hvs : tsupport v ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro z hz
    have hzD : z ∈ D := by
      by_contra h
      exact hz (by simp [v, h])
    refine ⟨f z, subset_tsupport u ?_, hinv hzD⟩
    intro he
    exact hz (by simp [v, hzD, he])
  have hvin : tsupport v ⊆ D := hvs.trans hKD
  have hev (z : ℂ) (hz : z ∈ D) : v =ᶠ[𝓝 z] u ∘ f := by
    filter_upwards [hD.mem_nhds hz] with w hw
    simp [v, hw]
  have hv : ContDiff ℝ 1 v := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ D
    · have hm := (hf z hz).contDiffAt (hD.mem_nhds hz)
      exact (hu.contDiffAt.comp z hm).congr_of_eventuallyEq (hev z hz)
    · have h := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hvin h))
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h
  refine ⟨v, hv, hK.of_isClosed_subset isClosed_closure hvs, hvin,
    fun z hz => (hev z hz).self_of_nhds, ?_⟩
  have hzero {S : Set ℂ} (q : ℂ → ℝ) (hq : tsupport q ⊆ S) (z : ℂ) (hz : z ∉ S) :
      ‖fderiv ℝ q z‖ ^ 2 = 0 := by
    have hev' := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hq h))
    rw [hev'.fderiv_eq]
    simp
  have hder (z : ℂ) (hz : z ∈ D) :
      HasFDerivAt f (fderiv ℝ f z) z :=
    ((hf z hz).contDiffAt (hD.mem_nhds hz)).differentiableAt one_ne_zero |>.hasFDerivAt
  calc
    (∫ z, ‖fderiv ℝ v z‖ ^ 2) = ∫ z in D, ‖fderiv ℝ v z‖ ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (hzero v hvin)).symm
    _ = ∫ z in D, |(fderiv ℝ f z).det| •
        (‖fderiv ℝ u (f z)‖ ^ 2) := by
      apply setIntegral_congr_fun hD.measurableSet
      intro z hzD
      have hchain := ((hu.differentiable one_ne_zero _).hasFDerivAt.comp z
        (hder z hzD)).congr_of_eventuallyEq (hev z hzD)
      dsimp only
      rw [hchain.fderiv, hJac z hzD, smul_eq_mul]
    _ = ∫ z in f '' D, ‖fderiv ℝ u z‖ ^ 2 :=
      (integral_image_eq_integral_abs_det_fderiv_smul volume hD.measurableSet
        (fun z hz => (hder z hz).hasFDerivWithinAt) hbij.injOn (fun z => ‖fderiv ℝ u z‖ ^ 2)).symm
    _ = ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
      rw [hbij.image_eq]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (hzero u hs)

private theorem cap_conformal_inverse_le {f g : ℂ → ℂ}
    (hbij : BijOn f (Metric.ball 0 1) (Metric.ball 0 1))
    (hback : MapsTo g (Metric.ball 0 1) (Metric.ball 0 1))
    (hinv : LeftInvOn g f (Metric.ball 0 1))
    (hinv' : LeftInvOn f g (Metric.ball 0 1))
    (hf : ContDiffOn ℝ 1 f (Metric.ball 0 1))
    (hg : ContinuousOn g (Metric.ball 0 1))
    (hJac : energyJacobian f (Metric.ball 0 1)) {K : Set ℂ}
    (hK : IsCompact K) (hD : K ⊆ Metric.ball 0 1) :
    cap (g '' K) ≤ cap K := by
  obtain ⟨u, hu, hcs, hs, h₁⟩ := is_admissible_test hK hD
  unfold cap
  refine le_csInf ⟨∫ z, ‖fderiv ℝ u z‖ ^ 2, u, hu, hcs, hs, h₁, rfl⟩ ?_
  rintro _ ⟨a, ha, hacs, has, ha₁, rfl⟩
  obtain ⟨v, hv, hvcs, hvs, hvEq, htransport⟩ := conformal_trial Metric.isOpen_ball
    hbij hback hinv hf hg hJac ha hacs has
  rw [← htransport]
  apply cap_le_trial hv hvs
  rintro z ⟨x, hx, rfl⟩
  rw [hvEq _ (hback (hD hx)), hinv' (hD hx)]
  exact ha₁ x hx


private noncomputable def kleinDen (a z : ℂ) : ℝ :=
  1 + ‖a‖ ^ 2 - 2 * (conj a * z).re

private noncomputable def kleinNum (a z : ℂ) : ℂ := z + a ^ 2 * conj z - 2 * a

private noncomputable def kleinMove (a z : ℂ) : ℂ := kleinNum a z / (kleinDen a z : ℂ)

private theorem kleinDen_pos {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    0 < kleinDen a z := by
  have h := Complex.re_le_norm (conj a * z)
  rw [norm_mul, Complex.norm_conj] at h
  have h' := mul_le_mul_of_nonneg_left hz.le (norm_nonneg a)
  unfold kleinDen
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ha.ne)]

private theorem klein_move_commutes {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    poincareToKlein (diskMove a z) = kleinMove a (poincareToKlein z) := by
  let p := poincareToKlein z
  let w := diskMove a z
  let b : ℝ := 1 + ‖z‖ ^ 2
  let d : ℂ := 1 - conj a * z
  let m := Complex.normSq d
  let n := Complex.normSq (z - a)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd : d ≠ 0 := diskMove_denom_ne ha hz
  have hm : 0 < m := Complex.normSq_pos.mpr hd
  have hp : p * (b : ℂ) = 2 * z :=
    div_mul_cancel₀ _ hbC
  have hpC : conj p * (b : ℂ) = 2 * conj z := by
    simpa only [map_mul, Complex.conj_ofReal, map_ofNat] using congrArg (conj : ℂ → ℂ) hp
  have htrace : (conj a * p).re * b = 2 * (conj a * z).re := by
    have h := congrArg Complex.re (congrArg (fun q : ℂ => conj a * q) hp)
    rw [← mul_assoc, show conj a * (2 * z) = 2 * (conj a * z) by ring] at h
    simpa [Complex.mul_re] using h
  have hnorm : m + n = (1 + ‖a‖ ^ 2) * b - 4 * (conj a * z).re := by
    dsimp [m, n, d, b]
    simp only [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_conj,
      Complex.normSq_one, one_mul, Complex.conj_re]
    rw [mul_comm (conj a) z]
    ring
  have hden : kleinDen a p * b = m + n := by
    rw [hnorm, kleinDen, sub_mul, mul_assoc, htrace]
    ring
  have hnum : kleinNum a p * (b : ℂ) = 2 * (z - a) * conj d := by
    rw [kleinNum, sub_mul, add_mul, mul_assoc (a ^ 2), hp, hpC]
    simp only [d, b, map_sub, map_one, map_mul, starRingEnd_self_apply]
    rw [← Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]
    push_cast
    ring
  have hw : ‖w‖ ^ 2 = n / m := by
    simp only [w, diskMove, ← Complex.normSq_eq_norm_sq, Complex.normSq_div, n, m, d]
  have hwp : (1 + ‖w‖ ^ 2) * m = m + n := by
    rw [hw, add_mul, one_mul, div_mul_cancel₀ _ hm.ne']
  have hwpC : ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) * (m : ℂ) = (m + n : ℝ) := by exact_mod_cast hwp
  have hwq : w * (m : ℂ) = (z - a) * conj d := by
    rw [show (m : ℂ) = d * conj d from (Complex.mul_conj _).symm, ← mul_assoc]
    exact congrArg (fun x : ℂ => x * conj d) (div_mul_cancel₀ _ hd)
  have hD : (kleinDen a p : ℂ) ≠ 0 := by
    exact_mod_cast (kleinDen_pos ha (poincareToKlein_in_disk hz)).ne'
  have hW : ((1 + ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + ‖w‖ ^ 2 ≠ 0 by positivity)
  change poincareToKlein w = kleinNum a p / (kleinDen a p : ℂ)
  apply (eq_div_iff hD).2
  apply mul_right_cancel₀ hbC
  rw [mul_assoc, ← Complex.ofReal_mul, hden, hnum, poincareToKlein, ← hwpC,
    ← mul_assoc, div_mul_cancel₀ _ hW, mul_assoc, hwq, ← mul_assoc]

private theorem kleinToPoincare_in_disk {z : ℂ} (hz : ‖z‖ < 1) :
    ‖kleinToPoincare z‖ < 1 := by
  rw [norm_kleinToPoincare, div_lt_iff₀ (by positivity), one_mul]
  linarith [Real.sqrt_nonneg (1 - ‖z‖ ^ 2)]

private theorem kleinToPoincare_injOn_disk :
    InjOn kleinToPoincare unitDisk := by
  intro z hz w hw h
  have h' := congrArg poincareToKlein h
  simpa only [klein_inverse_left (mem_unitDisk.mp hz),
    klein_inverse_left (mem_unitDisk.mp hw)] using h'

private theorem kleinMove_in_disk {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖kleinMove a z‖ < 1 := by
  have hw := klein_move_commutes ha (kleinToPoincare_in_disk hz)
  rw [klein_inverse_left hz] at hw
  rw [← hw]
  exact poincareToKlein_in_disk (diskMove_in_disk ha (kleinToPoincare_in_disk hz))

private theorem kleinMove_poincare {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    kleinToPoincare (kleinMove a z) = diskMove a (kleinToPoincare z) := by
  have hw := klein_move_commutes ha (kleinToPoincare_in_disk hz)
  rw [klein_inverse_left hz] at hw
  rw [← hw]
  exact klein_inverse_right (diskMove_in_disk ha (kleinToPoincare_in_disk hz))

private theorem kleinMove_inverse {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    kleinMove (-a) (kleinMove a z) = z := by
  have hn : ‖-a‖ < 1 := by simpa using ha
  have hzn := kleinMove_in_disk ha hz
  have hh := kleinMove_poincare hn hzn
  rw [kleinMove_poincare ha hz, diskMove_inverse ha (kleinToPoincare_in_disk hz)] at hh
  have hi := congrArg poincareToKlein hh
  simpa only [klein_inverse_left hz, klein_inverse_left (kleinMove_in_disk hn hzn)] using hi

private theorem kleinHull_in_disk {p q s x : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hs : ‖s‖ < 1)
    (hx : x ∈ convexHull ℝ ({p, q, s} : Set ℂ)) : ‖x‖ < 1 := by
  have hsub : ({p, q, s} : Set ℂ) ⊆ Metric.ball 0 1 := by
    intro z hz
    rcases (show z = p ∨ z = q ∨ z = s by simpa using hz) with rfl | rfl | rfl
    · simpa [Metric.mem_ball] using hp
    · simpa [Metric.mem_ball] using hq
    · simpa [Metric.mem_ball] using hs
  simpa [Metric.mem_ball] using convexHull_min hsub (convex_ball 0 1) hx

private theorem kleinDen_combo (a p q s : ℂ) {u v w : ℝ} (h : u + v + w = 1) :
    kleinDen a (u • p + v • q + w • s) =
      u * kleinDen a p + v * kleinDen a q + w * kleinDen a s := by
  simp [kleinDen, Complex.mul_re, Complex.mul_im]
  linear_combination -(1 + ‖a‖ ^ 2) * h

private theorem kleinNum_combo (a p q s : ℂ) {u v w : ℝ} (h : u + v + w = 1) :
    kleinNum a (u • p + v • q + w • s) =
      u • kleinNum a p + v • kleinNum a q + w • kleinNum a s := by
  have hc : (u : ℂ) + v + w = 1 := by exact_mod_cast h
  simp only [kleinNum, Complex.real_smul, map_add, map_mul, Complex.conj_ofReal]
  linear_combination (2 * a) * hc

private theorem kleinMove_mem_hull {a p q s x : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ < 1)
    (hq : ‖q‖ < 1) (hs : ‖s‖ < 1) (hx : x ∈ convexHull ℝ ({p, q, s} : Set ℂ)) :
    kleinMove a x ∈ convexHull ℝ ({kleinMove a p, kleinMove a q, kleinMove a s} : Set ℂ) := by
  have hxn := kleinHull_in_disk hp hq hs hx
  have hdx := kleinDen_pos ha hxn
  obtain ⟨u, v, w, hu, hv, hw, hsum, he⟩ := hull_three_mem.mp hx
  have hd : u * kleinDen a p + v * kleinDen a q + w * kleinDen a s = kleinDen a x :=
    (kleinDen_combo a p q s hsum).symm.trans (congrArg (kleinDen a) he)
  have hn : u • kleinNum a p + v • kleinNum a q + w • kleinNum a s = kleinNum a x :=
    (kleinNum_combo a p q s hsum).symm.trans (congrArg (kleinNum a) he)
  refine hull_three_mem.mpr ⟨u * kleinDen a p / kleinDen a x,
    v * kleinDen a q / kleinDen a x, w * kleinDen a s / kleinDen a x,
    div_nonneg (mul_nonneg hu (kleinDen_pos ha hp).le) hdx.le,
    div_nonneg (mul_nonneg hv (kleinDen_pos ha hq).le) hdx.le,
    div_nonneg (mul_nonneg hw (kleinDen_pos ha hs).le) hdx.le, ?_, ?_⟩
  · rw [← add_div, ← add_div, hd, div_self hdx.ne']
  · have hcancel (t : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
        (t * kleinDen a z / kleinDen a x) • kleinMove a z =
          (t • kleinNum a z) / (kleinDen a x : ℂ) := by
      have h₁ : (kleinDen a x : ℂ) ≠ 0 := by exact_mod_cast hdx.ne'
      have h₂ : (kleinDen a z : ℂ) ≠ 0 := by exact_mod_cast (kleinDen_pos ha hz).ne'
      simp only [kleinMove, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul]
      field_simp [h₁, h₂]
    rw [hcancel u hp, hcancel v hq, hcancel w hs, ← add_div, ← add_div, hn, kleinMove]

private theorem kleinMove_image_hull {a p q s : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ < 1)
    (hq : ‖q‖ < 1) (hs : ‖s‖ < 1) :
    kleinMove a '' convexHull ℝ ({p, q, s} : Set ℂ) =
      convexHull ℝ ({kleinMove a p, kleinMove a q, kleinMove a s} : Set ℂ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact kleinMove_mem_hull ha hp hq hs hx
  · intro x hx
    have ha' : ‖-a‖ < 1 := by simpa using ha
    have hp' := kleinMove_in_disk ha hp
    have hq' := kleinMove_in_disk ha hq
    have hs' := kleinMove_in_disk ha hs
    refine ⟨kleinMove (-a) x, ?_, ?_⟩
    · have hh := kleinMove_mem_hull ha' hp' hq' hs' hx
      rwa [kleinMove_inverse ha hp, kleinMove_inverse ha hq, kleinMove_inverse ha hs] at hh
    · simpa only [neg_neg] using kleinMove_inverse ha' (kleinHull_in_disk hp' hq' hs' hx)

private theorem diskMove_image_hypTriangle {a p q s : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ < 1)
    (hq : ‖q‖ < 1) (hs : ‖s‖ < 1) :
    diskMove a '' hypTriangle p q s =
      hypTriangle (kleinMove a p) (kleinMove a q) (kleinMove a s) := by
  simp only [hypTriangle, ← kleinMove_image_hull ha hp hq hs, Set.image_image]
  apply Set.EqOn.image_eq
  intro z hz
  exact (kleinMove_poincare ha (kleinHull_in_disk hp hq hs hz)).symm


private theorem rotate_in_disk {a z : ℂ} (ha : ‖a‖ = 1) :
    a * z ∈ Metric.ball (0 : ℂ) 1 ↔ z ∈ Metric.ball (0 : ℂ) 1 := by
  simp [Metric.mem_ball, norm_mul, ha]

private theorem hasDerivAt_rotate (a z : ℂ) : HasDerivAt (fun w => a * w) a z := by
  simpa using (hasDerivAt_id z).const_mul a

private theorem area_rotate {a : ℂ} (ha : ‖a‖ = 1) {K : Set ℂ} (hK : MeasurableSet K) :
    hypArea ((fun z => a * z) '' K) = hypArea K := by
  have ha₀ : a ≠ 0 := by intro h; simp [h] at ha
  unfold hypArea
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK
    (fun z _ => (hasDerivAt_rotate a z).complexToReal_fderiv.hasFDerivWithinAt)
    (fun z _ w _ h => mul_left_cancel₀ ha₀ h)]
  simp [det_complex_scale, norm_mul, ha]

private theorem delta_rotate {a : ℂ} (ha : ‖a‖ = 1) (z w : ℂ) :
    delta (a * z) (a * w) = delta z w := by
  simp [delta, ← mul_sub, norm_mul, ha]

private theorem kleinToPoincare_rotate {a : ℂ} (ha : ‖a‖ = 1) (z : ℂ) :
    kleinToPoincare (a * z) = a * kleinToPoincare z := by
  simp [kleinToPoincare, norm_mul, ha, mul_div_assoc]

private theorem rotate_kleinHull (a p q s : ℂ) :
    (fun z => a * z) '' convexHull ℝ ({p, q, s} : Set ℂ) =
      convexHull ℝ ({a * p, a * q, a * s} : Set ℂ) := by
  let L : ℂ →ₗ[ℝ] ℂ := (a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap
  have hL (z : ℂ) : L z = a * z := rfl
  rw [show (fun z => a * z) = L from (funext hL).symm, L.image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton, hL]

private theorem rotate_hypTriangle {a : ℂ} (ha : ‖a‖ = 1) (p q s : ℂ) :
    (fun z => a * z) '' hypTriangle p q s = hypTriangle (a * p) (a * q) (a * s) := by
  simp only [hypTriangle, ← rotate_kleinHull a p q s, Set.image_image]
  apply Set.EqOn.image_eq
  intro z _
  exact (kleinToPoincare_rotate ha z).symm


private theorem analyticAt_diskMove {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (diskMove a) z := by
  unfold diskMove
  apply AnalyticAt.div
  · fun_prop
  · fun_prop
  · exact diskMove_denom_ne ha hz

private structure DiskAut where
  forward : ℂ → ℂ
  backward : ℂ → ℂ
  forward_disk : MapsTo forward unitDisk unitDisk
  backward_disk : MapsTo backward unitDisk unitDisk
  left_inv : LeftInvOn backward forward unitDisk
  right_inv : LeftInvOn forward backward unitDisk
  forward_analytic : AnalyticOnNhd ℂ forward unitDisk
  backward_analytic : AnalyticOnNhd ℂ backward unitDisk

private def DiskAut.symm (f : DiskAut) : DiskAut where
  forward := f.backward
  backward := f.forward
  forward_disk := f.backward_disk
  backward_disk := f.forward_disk
  left_inv := f.right_inv
  right_inv := f.left_inv
  forward_analytic := f.backward_analytic
  backward_analytic := f.forward_analytic

private def DiskAut.comp (f g : DiskAut) : DiskAut where
  forward := f.forward ∘ g.forward
  backward := g.backward ∘ f.backward
  forward_disk := f.forward_disk.comp g.forward_disk
  backward_disk := g.backward_disk.comp f.backward_disk
  left_inv z hz := by
    change g.backward (f.backward (f.forward (g.forward z))) = z
    rw [f.left_inv (g.forward_disk hz), g.left_inv hz]
  right_inv z hz := by
    change f.forward (g.forward (g.backward (f.backward z))) = z
    rw [g.right_inv (f.backward_disk hz), f.right_inv hz]
  forward_analytic z hz := (f.forward_analytic _ (g.forward_disk hz)).comp (g.forward_analytic _ hz)
  backward_analytic z hz := (g.backward_analytic _ (f.backward_disk hz)).comp (f.backward_analytic _ hz)

private theorem DiskAut.bij (f : DiskAut) : BijOn f.forward unitDisk unitDisk := by
  refine ⟨f.forward_disk, ?_, ?_⟩
  · intro x hx y hy h
    simpa only [f.left_inv hx, f.left_inv hy] using congrArg f.backward h
  · intro y hy
    exact ⟨f.backward y, f.backward_disk hy, f.right_inv hy⟩

private theorem DiskAut.contDiffOn (f : DiskAut) : ContDiffOn ℝ 1 f.forward unitDisk :=
  fun x hx => ((f.forward_analytic x hx).contDiffAt.restrict_scalars ℝ).contDiffWithinAt

private noncomputable def DiskAut.translate (a : ℂ) (ha : ‖a‖ < 1) : DiskAut where
  forward := diskMove a
  backward := diskMove (-a)
  forward_disk := (diskMove_maps_bijective ha).mapsTo
  backward_disk := (diskMove_maps_bijective (by simpa using ha)).mapsTo
  left_inv z hz := diskMove_inverse ha (mem_unitDisk.mp hz)
  right_inv z hz := by
    simpa only [neg_neg] using diskMove_inverse (a := -a) (by simpa using ha)
      (mem_unitDisk.mp hz)
  forward_analytic z hz := analyticAt_diskMove ha (mem_unitDisk.mp hz)
  backward_analytic z hz := analyticAt_diskMove (by simpa using ha)
    (mem_unitDisk.mp hz)

private noncomputable def DiskAut.rotate (a : ℂ) (ha : ‖a‖ = 1) : DiskAut where
  forward := fun z => a * z
  backward := fun z => a⁻¹ * z
  forward_disk z hz := (rotate_in_disk ha).mpr hz
  backward_disk z hz := (rotate_in_disk (a := a⁻¹) (by simp [ha])).mpr hz
  left_inv z _ := by
    have h : a ≠ 0 := by intro hh; simp [hh] at ha
    simp [← mul_assoc, h]
  right_inv z _ := by
    have h : a ≠ 0 := by intro hh; simp [hh] at ha
    simp [← mul_assoc, h]
  forward_analytic z _ := by fun_prop
  backward_analytic z _ := by fun_prop

private theorem DiskAut.image_backward (f : DiskAut) {K : Set ℂ} (hK : K ⊆ unitDisk) :
    f.backward '' (f.forward '' K) = K := by
  rw [image_image]
  have he : EqOn (fun z => f.backward (f.forward z)) id K := fun z hz => f.left_inv (hK hz)
  rw [he.image_eq, image_id]

private theorem DiskAut.cap_eq (f : DiskAut) {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ unitDisk) :
    cap (f.forward '' K) = cap K := by
  have hF {D : Set ℂ} {g : DiskAut} (hD : IsCompact D) (hK : D ⊆ unitDisk) :
      cap (g.backward '' D) ≤ cap D :=
    cap_conformal_inverse_le g.bij g.backward_disk g.left_inv g.right_inv
      g.contDiffOn g.symm.contDiffOn.continuousOn
      (analytic_energyJacobian fun z hz => (g.forward_analytic z hz).differentiableAt.hasDerivAt) hD hK
  refine le_antisymm (hF (g := f.symm) hK hD) ?_
  have h := hF (g := f) (hK.image_of_continuousOn (f.contDiffOn.continuousOn.mono hD))
    (image_subset_iff.2 (f.forward_disk.comp hD))
  rwa [f.image_backward hD] at h

private theorem cap_diskMove {a : ℂ} (ha : ‖a‖ < 1) {K : Set ℂ}
    (hK : IsCompact K) (hD : K ⊆ Metric.ball 0 1) : cap (diskMove a '' K) = cap K :=
  (DiskAut.translate a ha).cap_eq hK hD

private theorem cap_rotate {a : ℂ} (ha : ‖a‖ = 1) {K : Set ℂ}
    (hK : IsCompact K) (hD : K ⊆ Metric.ball 0 1) : cap ((fun z => a * z) '' K) = cap K :=
  (DiskAut.rotate a ha).cap_eq hK hD


private noncomputable abbrev GradientSpace := Lp ℂ 2 (volume : Measure ℂ)

private theorem gradientSpace_sq_integrable (g : GradientSpace) :
    Integrable (fun z => ‖g z‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) g g

private structure Plateau (K : Set ℂ) (u : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 u
  inside : tsupport u ⊆ Metric.ball 0 1
  onK : ∀ z ∈ K, u =ᶠ[𝓝 z] fun _ => 1

private theorem plateau_exists {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ Metric.ball 0 1) :
    ∃ u, Plateau K u := by
  obtain ⟨u, hu, _, hS, hP⟩ := disk_plateau_function (n := 1) hK hD
  exact ⟨u, hu, hS, hP⟩

private theorem tsupport_add_smul_inside {f g : ℂ → ℝ} {W : Set ℂ}
    (hf : tsupport f ⊆ W) (hg : tsupport g ⊆ W) (a b : ℝ) :
    tsupport (fun x => a * f x + b * g x) ⊆ W := by
  suffices h : tsupport (fun x => a * f x + b * g x) ⊆ tsupport f ∪ tsupport g from
    h.trans (union_subset hf hg)
  apply closure_minimal ?_ (isClosed_closure.union isClosed_closure)
  intro x hx
  by_contra hn
  have hfx : x ∉ tsupport f := fun h => hn (Or.inl h)
  have hgx : x ∉ tsupport g := fun h => hn (Or.inr h)
  have hfz : f x = 0 := notMem_tsupport_iff_eventuallyEq.mp hfx |>.self_of_nhds
  have hgz : g x = 0 := notMem_tsupport_iff_eventuallyEq.mp hgx |>.self_of_nhds
  exact hx (by simp [hfz, hgz])

private theorem plateau_combo {K : Set ℂ} {f g : ℂ → ℝ}
    (hf : Plateau K f) (hg : Plateau K g) {a b : ℝ} (h : a + b = 1) :
    Plateau K fun x => a * f x + b * g x where
  smooth := (contDiff_const.mul hf.smooth).add (contDiff_const.mul hg.smooth)
  inside := tsupport_add_smul_inside hf.inside hg.inside a b
  onK := by
    intro x hx
    filter_upwards [hf.onK x hx, hg.onK x hx] with z hz hz'
    simp [hz, hz', h]

private theorem plateau_add_test {K : Set ℂ} {f g : ℂ → ℝ} (hf : Plateau K f)
    (hg : ContDiff ℝ 1 g) (hs : tsupport g ⊆ Metric.ball 0 1 \ K) (c : ℝ) :
    Plateau K fun x => f x + c * g x where
  smooth := hf.smooth.add (contDiff_const.mul hg)
  inside := by
    simpa only [one_mul] using tsupport_add_smul_inside hf.inside (hs.trans sdiff_subset) 1 c
  onK := by
    intro x hx
    have hns : x ∉ tsupport g := fun hx' => (hs hx').2 hx
    filter_upwards [hf.onK x hx, notMem_tsupport_iff_eventuallyEq.mp hns] with z h₁ h₂
    simp [h₁, h₂]

private theorem gradient_norm_eq (u : ℂ → ℝ) (z : ℂ) :
    ‖gradient u z‖ = ‖fderiv ℝ u z‖ := by
  rw [← toDual_gradient]
  exact ((toDual ℝ ℂ).norm_map _).symm

private theorem gradient_memLp {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) : MemLp (gradient u) 2 volume := by
  have hd : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hc : Continuous (gradient u) := (toDual ℝ ℂ).symm.continuous.comp hd
  have hsub : Function.support (gradient u) ⊆ tsupport (fderiv ℝ u) := by
    intro z hz
    apply subset_tsupport
    intro h
    apply hz
    apply norm_eq_zero.mp
    rw [gradient_norm_eq, h, norm_zero]
  exact hc.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hs.fderiv ℝ) hsub)

private noncomputable def gradientLp (u : ℂ → ℝ) (hd : ContDiff ℝ 1 u)
    (hs : HasCompactSupport u) : GradientSpace :=
  (gradient_memLp hd hs).toLp _

private theorem gradientLp_norm_sq (u : ℂ → ℝ) (hd : ContDiff ℝ 1 u) (hs : HasCompactSupport u) :
    ‖gradientLp u hd hs‖ ^ 2 = ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(gradient_memLp hd hs).coeFn_toLp] with z hz
  rw [show gradientLp u hd hs z = gradient u z from hz, real_inner_self_eq_norm_sq, gradient_norm_eq]

private theorem gradient_combo {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (a b : ℝ) (z : ℂ) :
    gradient (fun x => a * f x + b * g x) z = a • gradient f z + b • gradient g z := by
  apply (toDual ℝ ℂ).injective
  simp only [map_add, map_smulₛₗ, toDual_gradient]
  exact ((hf z).hasFDerivAt.const_smul a |>.add ((hg z).hasFDerivAt.const_smul b)).fderiv

private theorem gradientLp_combo {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) (a b : ℝ)
    (hcomb : ContDiff ℝ 1 (fun x => a * f x + b * g x))
    (hcombs : HasCompactSupport (fun x => a * f x + b * g x)) :
    gradientLp (fun x => a * f x + b * g x) hcomb hcombs =
      a • gradientLp f hf hfs + b • gradientLp g hg hgs := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (a • gradientLp f hf hfs) (b • gradientLp g hg hgs),
    Lp.coeFn_smul a (gradientLp f hf hfs), Lp.coeFn_smul b (gradientLp g hg hgs),
    (gradient_memLp hf hfs).coeFn_toLp, (gradient_memLp hg hgs).coeFn_toLp,
    (gradient_memLp hcomb hcombs).coeFn_toLp] with z hab ha hb hfv hgv hcv
  rw [Pi.add_apply, ha, hb, Pi.smul_apply, Pi.smul_apply] at hab
  exact (show gradientLp (fun x => a * f x + b * g x) hcomb hcombs z = _ from hcv).trans
    ((gradient_combo (hf.differentiable one_ne_zero) (hg.differentiable one_ne_zero) a b z).trans
      (by simpa [gradientLp, hfv, hgv] using hab.symm))

private def plateauGradients (K : Set ℂ) : Set GradientSpace :=
  {v | ∃ (u : ℂ → ℝ) (hu : Plateau K u),
    gradientLp u hu.smooth (compact_support_in_disk hu.inside) = v}

private theorem convex_plateauGradients (K : Set ℂ) : Convex ℝ (plateauGradients K) := by
  rintro v ⟨f, hf, rfl⟩ w ⟨g, hg, rfl⟩ a b _ _ h
  have hcomb := plateau_combo hf hg h
  refine ⟨_, hcomb, ?_⟩
  apply gradientLp_combo

set_option maxHeartbeats 800000 in
private theorem exists_min_gradient {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ Metric.ball 0 1) :
    ∃ v ∈ closure (plateauGradients K), ∀ w ∈ closure (plateauGradients K), ‖v‖ ≤ ‖w‖ := by
  obtain ⟨u, hu⟩ := plateau_exists hK hD
  have hne : (plateauGradients K).Nonempty :=
    ⟨_, u, hu, rfl⟩
  let S := closure (plateauGradients K)
  have hne' : S.Nonempty := hne.mono subset_closure
  have hcomplete : IsComplete S := isClosed_closure.isComplete
  have hconvex : Convex ℝ S := (convex_plateauGradients K).closure
  obtain ⟨v, hv, heq⟩ := exists_norm_eq_iInf_of_complete_convex hne' hcomplete hconvex
    (0 : GradientSpace)
  refine ⟨v, hv, fun w hw => ?_⟩
  simp only [zero_sub, norm_neg] at heq
  rw [heq]
  have hb : BddBelow (Set.range (fun t : S => ‖(t : GradientSpace)‖)) := by
    use 0
    rintro _ ⟨t, rfl⟩
    exact norm_nonneg _
  exact ciInf_le hb (⟨w, hw⟩ : S)


private noncomputable def clipWeight (r t : ℝ) : ℝ :=
  Real.smoothTransition (t / r) * Real.smoothTransition ((1 - t) / r)

private theorem clipWeight_continuous (r : ℝ) : Continuous (clipWeight r) := by
  unfold clipWeight
  fun_prop

private theorem clipWeight_bounds (r t : ℝ) : 0 ≤ clipWeight r t ∧ clipWeight r t ≤ 1 := by
  have h₁ := Real.smoothTransition.nonneg (t / r)
  have h₂ := Real.smoothTransition.nonneg ((1 - t) / r)
  refine ⟨mul_nonneg h₁ h₂, ?_⟩
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) h₂).trans
    (by simpa using Real.smoothTransition.le_one ((1 - t) / r))

private theorem clipWeight_eq_one {r t : ℝ} (hr : 0 < r) (h₁ : r ≤ t) (h₂ : t ≤ 1 - r) :
    clipWeight r t = 1 := by
  rw [clipWeight, Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).mpr (by linarith)), mul_one]

private theorem clipWeight_eq_zero_left {r t : ℝ} (hr : 0 < r) (ht : t ≤ 0) :
    clipWeight r t = 0 := by
  rw [clipWeight, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hr.le),
    zero_mul]

private theorem clipWeight_eq_zero_right {r t : ℝ} (hr : 0 < r) (ht : 1 ≤ t) :
    clipWeight r t = 0 := by
  have h : (1 - t) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
  rw [clipWeight, Real.smoothTransition.zero_of_nonpos h, mul_zero]

private noncomputable def clipMass (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, clipWeight r t

private theorem clipMass_lower {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    1 - 2 * r ≤ clipMass r := by
  have hcont := clipWeight_continuous r
  have hmid : (∫ x in r..(1 - r), clipWeight r x) = 1 - 2 * r := by
    have hi : r ≤ 1 - r := by linarith
    have h := intervalIntegral.integral_congr (μ := volume) (a := r) (b := 1 - r)
      (f := clipWeight r) (g := fun _ => 1) (fun x hx => by
        rw [uIcc_of_le hi] at hx
        exact clipWeight_eq_one hr hx.1 hx.2)
    rw [h, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hl : 0 ≤ ∫ x in (0 : ℝ)..r, clipWeight r x :=
    intervalIntegral.integral_nonneg hr.le fun x _ => (clipWeight_bounds r x).1
  have hh : 0 ≤ ∫ x in (1 - r)..(1 : ℝ), clipWeight r x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ => (clipWeight_bounds r x).1
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hcont.intervalIntegrable 0 r)
    (hcont.intervalIntegrable r (1 - r))
  have ht := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hcont.intervalIntegrable 0 (1 - r))
    (hcont.intervalIntegrable (1 - r) 1)
  unfold clipMass
  linarith

private noncomputable def clip (r t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..t, clipWeight r x) / clipMass r

private theorem clip_eq_zero {r t : ℝ} (hr : 0 < r) (ht : t ≤ 0) : clip r t = 0 := by
  have h := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := t)
    (f := clipWeight r) (g := fun _ => 0) (fun x hx => by
      rw [uIcc_of_ge ht] at hx
      exact clipWeight_eq_zero_left hr hx.2)
  rw [clip, h]
  simp

private theorem clip_eq_one {r t : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (ht : 1 ≤ t) :
    clip r t = 1 := by
  have hcont := clipWeight_continuous r
  have hz : (∫ x in (1 : ℝ)..t, clipWeight r x) = 0 := by
    have h := intervalIntegral.integral_congr (μ := volume) (a := (1 : ℝ)) (b := t)
      (f := clipWeight r) (g := fun _ => 0) (fun x hx => by
        rw [uIcc_of_le ht] at hx
        exact clipWeight_eq_zero_right hr hx.1)
    rw [h]
    simp
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 t)
  rw [hz, add_zero] at hadd
  have hm := clipMass_lower hr hr'
  have hpos : clipMass r ≠ 0 := by linarith
  rw [clip, ← hadd]
  exact div_self hpos

private theorem hasDerivAt_clip (r t : ℝ) :
    HasDerivAt (clip r) (clipWeight r t / clipMass r) t := by
  have hcont := clipWeight_continuous r
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).div_const _

private theorem clip_contDiff (r : ℝ) : ContDiff ℝ 1 (clip r) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_clip r t).differentiableAt, ?_⟩
  rw [funext fun t => (hasDerivAt_clip r t).deriv]
  exact (clipWeight_continuous r).div_const _

private theorem clip_deriv_bound {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (t : ℝ) :
    ‖deriv (clip r) t‖ ≤ (1 - 2 * r)⁻¹ := by
  have hp : 0 < 1 - 2 * r := by linarith
  have hm := clipMass_lower hr hr'
  rw [(hasDerivAt_clip r t).deriv, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (clipWeight_bounds r t).1 (hp.le.trans hm)), inv_eq_one_div]
  exact div_le_div_of_nonneg_right (clipWeight_bounds r t).2 (hp.le.trans hm) |>.trans
    (one_div_le_one_div_of_le hp hm)

private theorem clip_range {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (t : ℝ) :
    clip r t ∈ Icc 0 1 := by
  have hm := clipMass_lower hr hr'
  have hm' : 0 ≤ clipMass r := by linarith
  have hmon : Monotone (clip r) := monotone_of_deriv_nonneg
    ((clip_contDiff r).differentiable one_ne_zero) (fun x => by
      rw [(hasDerivAt_clip r x).deriv]
      exact div_nonneg (clipWeight_bounds r x).1 hm')
  refine ⟨?_, ?_⟩
  · simpa only [clip_eq_zero hr (min_le_right t 0)] using hmon (min_le_left t 0)
  · simpa only [clip_eq_one hr hr' (le_max_right t 1)] using hmon (le_max_left t 1)

private theorem clip_comp_plateau {K : Set ℂ} {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hs : tsupport u ⊆ Metric.ball 0 1) (hK : ∀ x ∈ K, 1 ≤ u x)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    Plateau K (fun x => clip r ((1 + r) * u x)) := by
  refine ⟨(clip_contDiff r).comp (contDiff_const.mul hu), ?_, ?_⟩
  · apply subset_trans _ hs
    apply closure_mono
    intro x hx
    by_contra h
    have hzero : u x = 0 := not_not.mp h
    exact hx (by simpa [hzero] using clip_eq_zero hr (show (0 : ℝ) ≤ 0 from le_rfl))
  · intro x hx
    have hx' : 1 < (1 + r) * u x := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr (hK x hx))]
    have hev : ∀ᶠ y in 𝓝 x, 1 < (1 + r) * u y := by
      have hc : Continuous (fun z => (1 + r) * u z) := continuous_const.mul hu.continuous
      exact hc.continuousAt (Ioi_mem_nhds hx')
    filter_upwards [hev] with y hy
    exact clip_eq_one hr hr' hy.le

private theorem clip_comp_fderiv_bound {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 2) (x : ℂ) :
    ‖fderiv ℝ (fun z => clip r ((1 + r) * u z)) x‖ ≤
      ((1 + r) / (1 - 2 * r)) * ‖fderiv ℝ u x‖ := by
  let y := (1 + r) * u x
  have hi := ((hu.differentiable one_ne_zero x).hasFDerivAt.const_smul (1 + r))
  have ho := ((clip_contDiff r).differentiable one_ne_zero y).hasFDerivAt
  change ‖fderiv ℝ ((clip r) ∘ ((1 + r) • u)) x‖ ≤ _
  rw [(ho.comp x hi).fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [← norm_deriv_eq_norm_fderiv, norm_smul, Real.norm_eq_abs (1 + r),
    abs_of_nonneg (by linarith : 0 ≤ 1 + r), div_eq_mul_inv]
  calc
    ‖deriv (clip r) y‖ * ((1 + r) * ‖fderiv ℝ u x‖) ≤
        (1 - 2 * r)⁻¹ * ((1 + r) * ‖fderiv ℝ u x‖) :=
      mul_le_mul_of_nonneg_right (clip_deriv_bound hr hr' y) (by positivity)
    _ = _ := by ring

private theorem clip_comp_energy_bound {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    (∫ z, ‖fderiv ℝ (fun x => clip r ((1 + r) * u x)) z‖ ^ 2) ≤
      ((1 + r) / (1 - 2 * r)) ^ 2 * (∫ z, ‖fderiv ℝ u z‖ ^ 2) := by
  have hcont : ContDiff ℝ 1 fun x => clip r ((1 + r) * u x) :=
    (clip_contDiff r).comp (contDiff_const.mul hu)
  have hsup : HasCompactSupport (fun x => clip r ((1 + r) * u x)) := by
    apply HasCompactSupport.of_support_subset_isCompact hs
    intro x hx
    apply subset_tsupport
    intro hn
    exact hx (by simpa [hn] using clip_eq_zero hr (show (0 : ℝ) ≤ 0 from le_rfl))
  have hint {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfs : HasCompactSupport f) :
      Integrable (fun z => ‖fderiv ℝ f z‖ ^ 2) := by
    simpa only [gradient_norm_eq] using
      (memLp_two_iff_integrable_sq_norm (gradient_memLp hf hfs).1).1 (gradient_memLp hf hfs)
  rw [← integral_const_mul]
  apply integral_mono (hint hcont hsup) ((hint hu hs).const_mul _)
  intro x
  dsimp only
  rw [← mul_pow]
  have hp : 0 < 1 - 2 * r := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (clip_comp_fderiv_bound hu hr hr' x)

private theorem min_gradient_sq_eq_cap {K : Set ℂ} {v : GradientSpace} (hK : IsCompact K)
    (hD : K ⊆ Metric.ball 0 1) (hv : v ∈ closure (plateauGradients K))
    (hmin : ∀ w ∈ closure (plateauGradients K), ‖v‖ ≤ ‖w‖) :
    ‖v‖ ^ 2 = cap K := by
  apply le_antisymm
  · unfold cap
    refine le_csInf ?_ ?_
    · obtain ⟨u, hu⟩ := plateau_exists hK hD
      exact ⟨∫ z, ‖fderiv ℝ u z‖ ^ 2, u, hu.smooth,
        compact_support_in_disk hu.inside, hu.inside,
        fun z hz => (hu.onK z hz).self_of_nhds.ge, rfl⟩
    · rintro _ ⟨u, hu, hs, hD', h₁, rfl⟩
      have hi : Tendsto (fun r : ℝ => ((1 + r) / (1 - 2 * r)) ^ 2 *
          (∫ z, ‖fderiv ℝ u z‖ ^ 2)) (𝓝[Set.Ioi 0] (0 : ℝ))
          (𝓝 (∫ z, ‖fderiv ℝ u z‖ ^ 2)) := by
        have hc : ContinuousAt (fun r : ℝ => ((1 + r) / (1 - 2 * r)) ^ 2 *
            (∫ z, ‖fderiv ℝ u z‖ ^ 2)) 0 := by fun_prop (disch := norm_num)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hi
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
        with r hr hr'
      have hf := clip_comp_plateau hu hD' h₁ hr hr'
      let f := fun z => clip r ((1 + r) * u z)
      let w := gradientLp f hf.smooth (compact_support_in_disk hf.inside)
      have hw : w ∈ plateauGradients K := ⟨f, hf, rfl⟩
      calc
        ‖v‖ ^ 2 ≤ ‖w‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
          (hmin w (subset_closure hw))
        _ = ∫ z, ‖fderiv ℝ f z‖ ^ 2 := gradientLp_norm_sq _ _ _
        _ ≤ _ := clip_comp_energy_bound hu hs hr hr'
  · have hclosed : IsClosed {w : GradientSpace | cap K ≤ ‖w‖ ^ 2} :=
      isClosed_le continuous_const (continuous_norm.pow 2)
    apply closure_minimal ?_ hclosed hv
    rintro w ⟨u, hu, rfl⟩
    rw [Set.mem_ofPred_eq, gradientLp_norm_sq]
    exact cap_le_trial hu.smooth hu.inside (fun z hz => (hu.onK z hz).self_of_nhds.ge)


private theorem interval_sq_le {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) :
    (∫ t in a..b, f t) ^ 2 ≤ (b - a) * (∫ t in a..b, f t ^ 2) := by
  by_cases h : a = b
  · subst b
    simp
  have hp : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab h)
  let m := (∫ t in a..b, f t) / (b - a)
  have hm : (b - a) * m = ∫ t in a..b, f t := by
    rw [mul_comm, div_mul_cancel₀ _ hp.ne']
  have hnn : 0 ≤ ∫ t in a..b, (f t - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have heq (t : ℝ) : (f t - m) ^ 2 = (f t ^ 2 - (2 * m) * f t) + m ^ 2 := by ring
  simp_rw [heq] at hnn
  have h1 : IntervalIntegrable (fun t => f t ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t => (2 * m) * f t) volume a b :=
    (continuous_const.mul hf).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1.sub h2) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, ← hm] at hnn
  have hl : (b - a) * m ^ 2 ≤ ∫ t in a..b, f t ^ 2 := by nlinarith
  rw [← hm, mul_pow]
  have h := mul_le_mul_of_nonneg_left hl hp.le
  nlinarith

private theorem line_energy {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x d : ℂ) {l : ℝ} (hl : 0 ≤ l) :
    (u (x + (l : ℂ) * d) - u x) ^ 2 ≤
      (l * ‖d‖ ^ 2) * (∫ t in (0 : ℝ)..l, ‖fderiv ℝ u (x + (t : ℂ) * d)‖ ^ 2) := by
  let F : ℝ → ℝ := fun t => (fderiv ℝ u (x + (t : ℂ) * d)) d
  have hC : Continuous (fun t : ℝ => x + (t : ℂ) * d) := by fun_prop
  have hD := hu.continuous_fderiv one_ne_zero
  have hF : Continuous F := (hD.comp hC).clm_apply continuous_const
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ => u (x + (s : ℂ) * d)) (F t) t := by
    have hi : HasDerivAt (fun s : ℝ => x + (s : ℂ) * d) d t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const d).const_add x
    exact (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hi
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hder t) (hF.intervalIntegrable (μ := volume) 0 l)
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hft
  have hsq := interval_sq_le hl hF
  simp only [sub_zero, hft] at hsq
  refine hsq.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl
  have hQ : Continuous (fun t : ℝ => ‖fderiv ℝ u (x + (t : ℂ) * d)‖ ^ 2) := (hD.comp hC).norm.pow 2
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hl ((hF.pow 2).intervalIntegrable _ _)
    ((continuous_const.mul hQ).intervalIntegrable _ _)
  intro t _
  change F t ^ 2 ≤ ‖d‖ ^ 2 * ‖fderiv ℝ u (x + (t : ℂ) * d)‖ ^ 2
  rw [← sq_abs (F t), ← mul_pow, mul_comm ‖d‖]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2
    (by simpa [F, Real.norm_eq_abs] using (fderiv ℝ u (x + (t : ℂ) * d)).le_opNorm d)

private theorem translated_trial_energy {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    {D E : Set ℂ} (hD : MeasurableSet D) (hE : MeasurableSet E)
    {d : ℂ} {l : ℝ} (hl : 0 ≤ l) (hd : ‖d‖ = 1)
    (hzero : ∀ z ∈ D, u (z + (l : ℂ) * d) = 0)
    (hmove : ∀ t ∈ Ioc 0 l, ∀ z ∈ D, z + (t : ℂ) * d ∈ E) :
    (∫ z in D, u z ^ 2) ≤ l ^ 2 * ∫ z in E, ‖fderiv ℝ u z‖ ^ 2 := by
  let τ := (volume : Measure ℝ).restrict (Ioc 0 l)
  let μ := (volume : Measure ℂ).restrict D
  let Q : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)
  let H : ℂ → ℝ → ℝ≥0∞ := fun z t => Q (z + (t : ℂ) * d)
  have hQc := (hu.continuous_fderiv one_ne_zero).norm.pow 2
  have hQm : Measurable Q := ENNReal.measurable_ofReal.comp hQc.measurable
  have hH : AEMeasurable (Function.uncurry H) (μ.prod τ) :=
    (hQm.comp (show Measurable (fun p : ℂ × ℝ => p.1 + (p.2 : ℂ) * d) by fun_prop)).aemeasurable
  have hline (z : ℂ) (hz : z ∈ D) :
      ENNReal.ofReal (u z ^ 2) ≤ ENNReal.ofReal l * ∫⁻ t, H z t ∂τ := by
    have h := line_energy hu z d hl
    rw [hzero z hz, zero_sub, neg_sq, hd, one_pow, mul_one, intervalIntegral.integral_of_le hl] at h
    have hint : Integrable (fun t : ℝ => ‖fderiv ℝ u (z + (t : ℂ) * d)‖ ^ 2) τ :=
      ((hQc.comp (show Continuous (fun t : ℝ => z + (t : ℂ) * d) by fun_prop)).intervalIntegrable
        (μ := volume) 0 l).1
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (by
      rw [ENNReal.ofReal_mul hl, ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ => sq_nonneg _)])
  have hlin : (∫⁻ z, ENNReal.ofReal (u z ^ 2) ∂μ) ≤
      (∫⁻ z, ENNReal.ofReal l * (∫⁻ t, H z t ∂τ) ∂μ) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hD] with z hz
    exact hline z hz
  have hHm : AEMeasurable (fun z => ∫⁻ t, H z t ∂τ) μ := hH.lintegral_prod_right
  rw [lintegral_const_mul'' _ hHm, lintegral_lintegral_swap hH] at hlin
  have hb : (∫⁻ t, ∫⁻ z, H z t ∂μ ∂τ) ≤
      (∫⁻ z in E, Q z) * ENNReal.ofReal l := by
    calc
      _ ≤ ∫⁻ t, (∫⁻ z in E, Q z) ∂τ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        let Q' := E.indicator Q
        let v := (t : ℂ) * d
        calc
          _ = ∫⁻ z in D, Q' (z + v) :=
            setLIntegral_congr_fun hD fun z hz => (indicator_of_mem (hmove t ht z hz) Q).symm
          _ ≤ ∫⁻ z, Q' (z + v) := setLIntegral_le_lintegral _ _
          _ = ∫⁻ z, Q' z := (measurePreserving_add_right (volume : Measure ℂ) v).lintegral_comp (hQm.indicator hE)
          _ = _ := lintegral_indicator hE Q
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero]
  have hI := (hu.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc).integrable_sq
  have hJ : Integrable (fun z => ‖fderiv ℝ u z‖ ^ 2) := by
    have h := gradient_memLp hu hc
    simpa only [gradient_norm_eq] using (memLp_two_iff_integrable_sq_norm h.1).mp h
  have hA := ofReal_integral_eq_lintegral_ofReal (hI.integrableOn (s := D))
    (Eventually.of_forall fun z => sq_nonneg (u z))
  have hB := ofReal_integral_eq_lintegral_ofReal (hJ.integrableOn (s := E))
    (Eventually.of_forall fun z => sq_nonneg ‖fderiv ℝ u z‖)
  have h := hlin.trans (mul_le_mul_right hb (ENNReal.ofReal l))
  change (∫⁻ z in D, ENNReal.ofReal (u z ^ 2)) ≤
    ENNReal.ofReal l * ((∫⁻ z in E, Q z) * ENNReal.ofReal l) at h
  rw [← hA, show (∫⁻ z in E, Q z) = _ from hB.symm] at h
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_mul (sq_nonneg _), pow_two, ENNReal.ofReal_mul hl]
  convert h using 1 <;> ac_rfl

private theorem poincare_disk_grad {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hs : tsupport u ⊆ Metric.ball 0 1) :
    (∫ z, u z ^ 2) ≤ 4 * (∫ z, ‖fderiv ℝ u z‖ ^ 2) := by
  have hzero (z : ℂ) (hz : z ∉ Metric.ball (0 : ℂ) 1) : u z = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hs h))).self_of_nhds
  have hend (z : ℂ) (hz : z ∈ Metric.ball 0 1) : u (z + (2 : ℂ)) = 0 := by
    apply hzero
    simp only [Metric.mem_ball, dist_zero_right, not_lt]
    have h := norm_add_le (z + (2 : ℂ)) (-z)
    rw [show z + (2 : ℂ) + -z = 2 by ring, norm_neg,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at h
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    linarith
  have h := translated_trial_energy hu (compact_support_in_disk hs) Metric.isOpen_ball.measurableSet
    MeasurableSet.univ (l := 2) (d := 1) (by norm_num) (by simp)
    (fun z hz => by simpa using hend z hz) (fun _ _ _ _ => mem_univ _)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z => u z ^ 2)
    (fun z hz => by simp [hzero z hz]), setIntegral_univ] at h
  norm_num at h ⊢
  exact h


private noncomputable abbrev FunctionSpace := Lp ℝ 2 (volume : Measure ℂ)

private noncomputable def functionLp (u : ℂ → ℝ) (hu : Continuous u) (hs : HasCompactSupport u) :
    FunctionSpace :=
  (hu.memLp_of_hasCompactSupport hs).toLp u

private theorem functionLp_norm_sq (u : ℂ → ℝ) (hu : Continuous u) (hs : HasCompactSupport u) :
    ‖functionLp u hu hs‖ ^ 2 = ∫ z, u z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  have he : functionLp u hu hs =ᵐ[(volume : Measure ℂ)] u :=
    MemLp.coeFn_toLp _
  filter_upwards [he] with z hz
  rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem functionLp_sub {f g : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g)
    (hs : HasCompactSupport (f - g)) :
    functionLp (f - g) (hf.sub hg) hs = functionLp f hf hfs - functionLp g hg hgs := by
  apply Lp.ext
  have h₁ : functionLp f hf hfs =ᵐ[(volume : Measure ℂ)] f := MemLp.coeFn_toLp _
  have h₂ : functionLp g hg hgs =ᵐ[(volume : Measure ℂ)] g := MemLp.coeFn_toLp _
  have h₃ : functionLp (f - g) (hf.sub hg) hs =ᵐ[(volume : Measure ℂ)] f - g :=
    MemLp.coeFn_toLp _
  filter_upwards [h₁, h₂, h₃, Lp.coeFn_sub (functionLp f hf hfs) (functionLp g hg hgs)]
    with z ha hb hc hd
  simpa [ha, hb, hc, Pi.sub_apply] using hd.symm

private theorem functionLp_dist_le_grad {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : tsupport f ⊆ Metric.ball 0 1) (hgs : tsupport g ⊆ Metric.ball 0 1) :
    dist (functionLp f hf.continuous (compact_support_in_disk hfs))
      (functionLp g hg.continuous (compact_support_in_disk hgs)) ≤
      2 * dist (gradientLp f hf (compact_support_in_disk hfs))
        (gradientLp g hg (compact_support_in_disk hgs)) := by
  have hsub : tsupport (f - g) ⊆ Metric.ball 0 1 := by
    change tsupport (fun x => f x - g x) ⊆ Metric.ball 0 1
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using
      tsupport_add_smul_inside hfs hgs 1 (-1)
  have hd := hf.sub hg
  have hs := compact_support_in_disk hsub
  have hcomb : gradientLp (f - g) hd hs =
      gradientLp f hf (compact_support_in_disk hfs) -
        gradientLp g hg (compact_support_in_disk hgs) := by
    have he : (f - g) = fun x => 1 * f x + (-1) * g x := by ext x; simp [sub_eq_add_neg]
    have hc : ContDiff ℝ 1 (fun x => 1 * f x + (-1) * g x) := he ▸ hd
    have hcs : HasCompactSupport (fun x => 1 * f x + (-1) * g x) := he ▸ hs
    have hm := gradientLp_combo hf hg (compact_support_in_disk hfs)
      (compact_support_in_disk hgs) 1 (-1) hc hcs
    simpa only [← he, one_smul, neg_one_smul, sub_eq_add_neg] using hm
  simp only [dist_eq_norm]
  rw [← functionLp_sub hf.continuous hg.continuous (compact_support_in_disk hfs)
    (compact_support_in_disk hgs) hs, ← hcomb]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, functionLp_norm_sq, gradientLp_norm_sq]
  norm_num
  exact poincare_disk_grad hd hsub

private theorem exists_function_limit {K : Set ℂ} {v : GradientSpace}
    {f : ℕ → ℂ → ℝ} (hf : ∀ n, Plateau K (f n))
    (hlim : Tendsto (fun n => gradientLp (f n) (hf n).smooth
      (compact_support_in_disk (hf n).inside)) atTop (𝓝 v)) :
    ∃ u : FunctionSpace, Tendsto (fun n => functionLp (f n) (hf n).smooth.continuous
      (compact_support_in_disk (hf n).inside)) atTop (𝓝 u) := by
  let g : ℕ → FunctionSpace := fun n => functionLp (f n) (hf n).smooth.continuous
    (compact_support_in_disk (hf n).inside)
  have hg : CauchySeq g := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := functionLp_dist_le_grad (hf m).smooth (hf n).smooth (hf m).inside (hf n).inside
    exact h.trans_lt (by linarith [hN m hm n hn])
  exact cauchySeq_tendsto_of_complete hg

set_option maxHeartbeats 800000 in
private theorem min_gradient_inner {K : Set ℂ} {v : GradientSpace}
    (hv : v ∈ closure (plateauGradients K))
    (hmin : ∀ w ∈ closure (plateauGradients K), ‖v‖ ≤ ‖w‖) {w : GradientSpace}
    (hw : w ∈ closure (plateauGradients K)) : 0 ≤ ⟪v, w - v⟫_ℝ := by
  let S := closure (plateauGradients K)
  let : Nonempty S := ⟨⟨v, hv⟩⟩
  have hb : BddBelow (Set.range (fun p : S => ‖(0 : GradientSpace) - p‖)) := by
    use 0
    rintro _ ⟨p, rfl⟩
    exact norm_nonneg _
  have hinf : ‖(0 : GradientSpace) - v‖ = iInf (fun p : S => ‖(0 : GradientSpace) - p‖) := by
    apply le_antisymm
    · apply le_ciInf
      intro p
      simpa using hmin p p.property
    · exact ciInf_le hb ⟨v, hv⟩
  have hh := (norm_eq_iInf_iff_real_inner_le_zero
    (u := (0 : GradientSpace)) (convex_plateauGradients K).closure hv).mp hinf w hw
  simpa only [zero_sub, inner_neg_left, neg_nonpos] using hh

private theorem exists_bounded_plateau_limits {K : Set ℂ} {v : GradientSpace}
    (hv : v ∈ closure (plateauGradients K))
    (hmin : ∀ w ∈ closure (plateauGradients K), ‖v‖ ≤ ‖w‖) :
    ∃ (u : FunctionSpace) (f : ℕ → ℂ → ℝ) (hf : ∀ n, Plateau K (f n)),
      (∀ n z, f n z ∈ Icc 0 1) ∧
      Tendsto (fun n => functionLp (f n) (hf n).smooth.continuous
        (compact_support_in_disk (hf n).inside)) atTop (𝓝 u) ∧
      Tendsto (fun n => gradientLp (f n) (hf n).smooth
        (compact_support_in_disk (hf n).inside)) atTop (𝓝 v) := by
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp hv
  choose f hf hfw using hw
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 4)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr' (n : ℕ) : r n < 1 / 2 := by
    dsimp [r]
    rw [div_lt_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrt : Tendsto r atTop (𝓝 0) := by
    have hs : Tendsto (fun n : ℕ => n + 3) atTop atTop := by
      apply tendsto_atTop.mpr
      intro k
      filter_upwards [eventually_ge_atTop k] with n hn
      omega
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs
    convert h using 1
    funext n
    dsimp [r, Function.comp_def]
    push_cast
    ring
  let g : ℕ → ℂ → ℝ := fun n z => clip (r n) ((1 + r n) * f n z)
  have hg (n : ℕ) : Plateau K (g n) := clip_comp_plateau (hf n).smooth (hf n).inside
    (fun z hz => (hf n).onK z hz |>.self_of_nhds.ge) (hr n) (hr' n)
  let q : ℕ → GradientSpace := fun n =>
    gradientLp (g n) (hg n).smooth (compact_support_in_disk (hg n).inside)
  let b : ℕ → ℝ := fun n => ((1 + r n) / (1 - 2 * r n)) ^ 2 * ‖w n‖ ^ 2
  have hb : Tendsto b atTop (𝓝 (‖v‖ ^ 2)) := by
    have hc : ContinuousAt (fun x : ℝ => ((1 + x) / (1 - 2 * x)) ^ 2) 0 := by
      fun_prop (disch := norm_num)
    simpa [b] using (hc.tendsto.comp hrt).mul (hlim.norm.pow 2)
  have hq (n : ℕ) : ‖q n‖ ^ 2 ≤ b n := by
    change ‖q n‖ ^ 2 ≤ ((1 + r n) / (1 - 2 * r n)) ^ 2 * ‖w n‖ ^ 2
    rw [show ‖q n‖ ^ 2 = _ from gradientLp_norm_sq _ _ _, ← hfw n, gradientLp_norm_sq]
    exact clip_comp_energy_bound (hf n).smooth (compact_support_in_disk (hf n).inside)
      (hr n) (hr' n)
  have hdist (n : ℕ) : ‖q n - v‖ ^ 2 ≤ b n - ‖v‖ ^ 2 := by
    have h := min_gradient_inner hv hmin
      (show q n ∈ closure (plateauGradients K) from subset_closure ⟨g n, hg n, rfl⟩)
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (q n) v] at h
    linarith only [norm_sub_sq_real (q n) v, hq n, h]
  have hs : Tendsto (fun n => ‖q n - v‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hdist (by
      have hh : Tendsto (fun n => b n - ‖v‖ ^ 2) atTop
          (𝓝 ((‖v‖ ^ 2 : ℝ) - ‖v‖ ^ 2)) := hb.sub tendsto_const_nhds
      rw [sub_self] at hh
      exact hh)
  have hgn : Tendsto q atTop (𝓝 v) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hs)
    have he : Real.sqrt ∘ (fun n => ‖q n - v‖ ^ 2) = fun n => ‖q n - v‖ :=
      funext fun n => Real.sqrt_sq (norm_nonneg (q n - v))
    simpa only [he, Real.sqrt_zero] using h
  obtain ⟨u, hu⟩ := exists_function_limit hg hgn
  exact ⟨u, g, hg, fun n z => clip_range (hr n) (hr' n) _, hu, hgn⟩

private theorem closure_plateauGradients_translate {K : Set ℂ} {w : GradientSpace}
    (hw : w ∈ closure (plateauGradients K)) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hσ : tsupport ψ ⊆ Metric.ball 0 1 \ K) (c : ℝ) :
    w + c • gradientLp ψ hψ (compact_support_in_disk (hσ.trans sdiff_subset)) ∈
      closure (plateauGradients K) := by
  let v := gradientLp ψ hψ (compact_support_in_disk (hσ.trans sdiff_subset))
  let F : GradientSpace → GradientSpace := fun x => x + c • v
  have hF : Continuous F := continuous_id.add continuous_const
  have hs : F '' plateauGradients K ⊆ plateauGradients K := by
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    have hcomb := plateau_add_test hf hψ hσ c
    refine ⟨_, hcomb, ?_⟩
    have hd : ContDiff ℝ 1 fun x => 1 * f x + c * ψ x := by simpa using hcomb.smooth
    have hs' : tsupport (fun x => 1 * f x + c * ψ x) ⊆ Metric.ball 0 1 := by
      simpa using hcomb.inside
    simpa [F, v, one_mul] using gradientLp_combo hf.smooth hψ
      (compact_support_in_disk hf.inside) (compact_support_in_disk (hσ.trans sdiff_subset))
      1 c hd (compact_support_in_disk hs')
  exact closure_mono hs (image_closure_subset_closure_image hF (mem_image_of_mem F hw))

set_option maxHeartbeats 800000 in
private theorem min_gradient_orthogonal {K : Set ℂ} {v : GradientSpace}
    (hv : v ∈ closure (plateauGradients K))
    (hmin : ∀ w ∈ closure (plateauGradients K), ‖v‖ ≤ ‖w‖)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hσ : tsupport ψ ⊆ Metric.ball 0 1 \ K) :
    ∫ z, ⟪v z, gradient ψ z⟫_ℝ = 0 := by
  let q := gradientLp ψ hψ (compact_support_in_disk (hσ.trans sdiff_subset))
  have h₁ := min_gradient_inner hv hmin (closure_plateauGradients_translate hv hψ hσ 1)
  have h₂ := min_gradient_inner hv hmin (closure_plateauGradients_translate hv hψ hσ (-1))
  change 0 ≤ ⟪v, v + (1 : ℝ) • q - v⟫_ℝ at h₁
  change 0 ≤ ⟪v, v + (-1 : ℝ) • q - v⟫_ℝ at h₂
  rw [one_smul, add_sub_cancel_left] at h₁
  rw [neg_one_smul, add_sub_cancel_left, inner_neg_right] at h₂
  have he : ⟪v, q⟫_ℝ = 0 := le_antisymm (neg_nonneg.mp h₂) h₁
  rw [L2.inner_def] at he
  rw [← he]
  apply integral_congr_ae
  have hq : q =ᵐ[(volume : Measure ℂ)] gradient ψ := MemLp.coeFn_toLp _
  filter_upwards [hq] with z hz
  rw [hz]


private noncomputable def directional (f : ℂ → ℝ) (a : ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ f z) a

private theorem continuous_directional {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (a : ℂ) :
    Continuous (directional f a) := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem contDiff_directional {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (a : ℂ) :
    ContDiff ℝ 1 (directional f a) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  exact hd.clm_apply contDiff_const

private theorem compactSupport_directional {f : ℂ → ℝ} (hs : HasCompactSupport f) (a : ℂ) :
    HasCompactSupport (directional f a) := hs.fderiv_apply ℝ a

private theorem weak_deriv_at_limit {K : Set ℂ} {u : FunctionSpace} {v : GradientSpace}
    {f : ℕ → ℂ → ℝ} (hf : ∀ n, Plateau K (f n))
    (hu : Tendsto (fun n => functionLp (f n) (hf n).smooth.continuous
      (compact_support_in_disk (hf n).inside)) atTop (𝓝 u))
    (hv : Tendsto (fun n => gradientLp (f n) (hf n).smooth
      (compact_support_in_disk (hf n).inside)) atTop (𝓝 v))
    (a : ℂ) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hσ : HasCompactSupport ψ) :
    ∫ z, ⟪v z, a⟫_ℝ * ψ z = -(∫ z, u z * directional ψ a z) := by
  have hp : MemLp (fun z => ψ z • a) 2 (volume : Measure ℂ) := by
    have hs : HasCompactSupport (fun z => ψ z • a) := by
      apply HasCompactSupport.of_support_subset_isCompact hσ
      intro z hz
      apply subset_tsupport
      intro he
      exact hz (by simp [he])
    exact (hψ.continuous.smul continuous_const).memLp_of_hasCompactSupport hs
  let p := hp.toLp _
  let q := functionLp (directional ψ a) (continuous_directional hψ a)
    (compactSupport_directional hσ a)
  have hq : q =ᵐ[(volume : Measure ℂ)] directional ψ a :=
    MemLp.coeFn_toLp _
  have hp' : p =ᵐ[(volume : Measure ℂ)] fun z => ψ z • a :=
    MemLp.coeFn_toLp _
  have ip (g : GradientSpace) : ⟪g, p⟫_ℝ = ∫ z, ⟪g z, a⟫_ℝ * ψ z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp'] with z hz
    rw [hz, real_inner_smul_right, mul_comm]
  have iq (g : FunctionSpace) : ⟪g, q⟫_ℝ = ∫ z, g z * directional ψ a z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hq] with z hz
    rw [hz, Real.inner_apply]
  rw [← ip, ← iq]
  let U : ℕ → FunctionSpace := fun n =>
    functionLp (f n) (hf n).smooth.continuous (compact_support_in_disk (hf n).inside)
  let G : ℕ → GradientSpace := fun n =>
    gradientLp (f n) (hf n).smooth (compact_support_in_disk (hf n).inside)
  have hseq : (fun n => ⟪G n, p⟫_ℝ) = fun n => -⟪U n, q⟫_ℝ := by
    funext n
    rw [ip, iq]
    have hd := (hf n).smooth
    have hs := compact_support_in_disk (hf n).inside
    have hU : U n =ᵐ[(volume : Measure ℂ)] f n := MemLp.coeFn_toLp _
    have hG : G n =ᵐ[(volume : Measure ℂ)] gradient (f n) := MemLp.coeFn_toLp _
    have heG : (∫ z, ⟪G n z, a⟫_ℝ * ψ z) = ∫ z, directional (f n) a z * ψ z := by
      apply integral_congr_ae
      filter_upwards [hG] with z hz
      rw [hz, inner_gradient_left]
      rfl
    have heU : (∫ z, U n z * directional ψ a z) = ∫ z, f n z * directional ψ a z := by
      apply integral_congr_ae
      filter_upwards [hU] with z hz
      rw [hz]
    rw [heG, heU]
    have hpart := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := ψ) (g := f n) (v := a)
      (((continuous_directional hψ a).mul hd.continuous).integrable_of_hasCompactSupport
        ((compactSupport_directional hσ a).mul_right))
      ((hψ.continuous.mul (continuous_directional hd a)).integrable_of_hasCompactSupport hσ.mul_right)
      ((hψ.continuous.mul hd.continuous).integrable_of_hasCompactSupport hσ.mul_right)
      (fun z _ => hψ.differentiable one_ne_zero z)
      (fun z _ => hd.differentiable one_ne_zero z)
    simpa [directional, mul_comm] using hpart
  have hleft : Tendsto (fun n => ⟪G n, p⟫_ℝ) atTop (𝓝 ⟪v, p⟫_ℝ) :=
    hv.inner tendsto_const_nhds
  have hright : Tendsto (fun n => -⟪U n, q⟫_ℝ) atTop (𝓝 (-⟪u, q⟫_ℝ)) :=
    (hu.inner tendsto_const_nhds).neg
  rw [hseq] at hleft
  exact tendsto_nhds_unique hleft hright

private theorem directional_iterated {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (a b x : ℂ) :
    directional (directional f b) a x = iteratedFDeriv ℝ 2 f x ![a, b] := by
  have hd : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  have hde := ((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x
    (hd.differentiable one_ne_zero x).hasFDerivAt)
  change HasFDerivAt (fun z => (fderiv ℝ f z) b) _ x at hde
  unfold directional
  rw [hde.fderiv, iteratedFDeriv_two_apply]
  simp

private theorem laplacian_directional {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℂ) :
    (Δ f) x = directional (directional f 1) 1 x +
      directional (directional f Complex.I) Complex.I x := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane, directional_iterated hf, directional_iterated hf]

private theorem inner_directional_sum (f : ℂ → ℝ) (x v : ℂ) :
    ⟪v, gradient f x⟫_ℝ =
      ⟪v, (1 : ℂ)⟫_ℝ * directional f 1 x + ⟪v, Complex.I⟫_ℝ * directional f Complex.I x := by
  rw [real_inner_comm (gradient f x) v, inner_gradient_left, directional, directional]
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp
  have hr : ⟪v, (1 : ℂ)⟫_ℝ = v.re := by simp
  have hi : ⟪v, Complex.I⟫_ℝ = v.im := by simp [Complex.mul_re]
  rw [hr, hi]
  calc
    fderiv ℝ f x v = fderiv ℝ f x (v.re • (1 : ℂ) + v.im • Complex.I) := congrArg _ hv.symm
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private theorem integrable_l2_mul_test (u : FunctionSpace) {f : ℂ → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun z => u z * f z) := by
  let v := functionLp f hf hs
  have hv : v =ᵐ[(volume : Measure ℂ)] f := MemLp.coeFn_toLp _
  apply (L2.integrable_inner (𝕜 := ℝ) u v).congr
  filter_upwards [hv] with x hx
  rw [hx, Real.inner_apply]

private theorem integrable_l2_inner_test (v : GradientSpace) (a : ℂ) {f : ℂ → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun z => ⟪v z, a⟫_ℝ * f z) := by
  have hL : MemLp (fun z => ⟪v z, a⟫_ℝ) 2 volume := (Lp.memLp v).inner_const a
  have hv : hL.toLp _ =ᵐ[(volume : Measure ℂ)] fun z => ⟪v z, a⟫_ℝ := MemLp.coeFn_toLp _
  apply (integrable_l2_mul_test (hL.toLp _) hf hs).congr
  filter_upwards [hv] with x hx
  rw [hx]

private theorem weak_laplacian_at_limit {K : Set ℂ} {u : FunctionSpace} {v : GradientSpace}
    {f : ℕ → ℂ → ℝ} (hf : ∀ n, Plateau K (f n))
    (hu : Tendsto (fun n => functionLp (f n) (hf n).smooth.continuous
      (compact_support_in_disk (hf n).inside)) atTop (𝓝 u))
    (hv : Tendsto (fun n => gradientLp (f n) (hf n).smooth
      (compact_support_in_disk (hf n).inside)) atTop (𝓝 v))
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hs : HasCompactSupport ψ) :
    ∫ z, u z * (Δ ψ) z = -(∫ z, ⟪v z, gradient ψ z⟫_ℝ) := by
  have h2 (a : ℂ) := contDiff_directional hψ a
  have hc (a : ℂ) := compactSupport_directional hs a
  have hrs (a : ℂ) := weak_deriv_at_limit hf hu hv a (h2 a) (hc a)
  have hi (a : ℂ) := integrable_l2_mul_test u (continuous_directional (h2 a) a)
    (compactSupport_directional (hc a) a)
  have he (a : ℂ) := integrable_l2_inner_test v a (h2 a).continuous (hc a)
  simp_rw [inner_directional_sum, laplacian_directional hψ, mul_add]
  rw [integral_add (hi 1) (hi Complex.I), integral_add (he 1) (he Complex.I), hrs 1, hrs Complex.I]
  ring

private theorem weak_harmonic_at_limit {K : Set ℂ} {u : FunctionSpace} {v : GradientSpace}
    {f : ℕ → ℂ → ℝ} (hf : ∀ n, Plateau K (f n))
    (hu : Tendsto (fun n => functionLp (f n) (hf n).smooth.continuous
      (compact_support_in_disk (hf n).inside)) atTop (𝓝 u))
    (hv : Tendsto (fun n => gradientLp (f n) (hf n).smooth
      (compact_support_in_disk (hf n).inside)) atTop (𝓝 v))
    (hm : v ∈ closure (plateauGradients K))
    (hmin : ∀ w ∈ closure (plateauGradients K), ‖v‖ ≤ ‖w‖)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hσ : tsupport ψ ⊆ Metric.ball 0 1 \ K) :
    ∫ z, u z * (Δ ψ) z = 0 := by
  rw [weak_laplacian_at_limit hf hu hv hψ (compact_support_in_disk (hσ.trans sdiff_subset)),
    min_gradient_orthogonal hm hmin (hψ.of_le (by norm_num)) hσ, neg_zero]


private noncomputable def radialWeight (r : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (1 - Complex.normSq z / r ^ 2)

private theorem radialWeight_smooth (r : ℝ) : ContDiff ℝ 2 (radialWeight r) := by
  unfold radialWeight
  apply Real.smoothTransition.contDiff.comp
  simp only [Complex.normSq_apply]
  have hr : ContDiff ℝ 2 Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ 2 Complex.im := Complex.imCLM.contDiff
  exact contDiff_const.sub (((hr.mul hr).add (hi.mul hi)).div_const _)

private theorem radialWeight_nonneg (r : ℝ) (z : ℂ) : 0 ≤ radialWeight r z :=
  Real.smoothTransition.nonneg _

private theorem radialWeight_le_one (r : ℝ) (z : ℂ) : radialWeight r z ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem radialWeight_support {r : ℝ} (hr : 0 < r) :
    Function.support (radialWeight r) ⊆ Metric.ball 0 r := by
  intro z hz
  simp only [Metric.mem_ball, dist_zero_right]
  by_contra hn
  apply hz
  apply Real.smoothTransition.zero_of_nonpos
  rw [Complex.normSq_eq_norm_sq, sub_nonpos, le_div_iff₀ (sq_pos_of_ne_zero hr.ne'), one_mul]
  exact (sq_le_sq₀ hr.le (norm_nonneg _)).2 (le_of_not_gt hn)

private theorem radialWeight_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (radialWeight r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r)
    ((radialWeight_support hr).trans Metric.ball_subset_closedBall)

private noncomputable def radialMass (r : ℝ) : ℝ := ∫ z, radialWeight r z

private theorem radialMass_lower {r : ℝ} (hr : 0 < r) :
    0 < Real.smoothTransition (3 / 4) * (Real.pi * (r / 2) ^ 2) ∧
    Real.smoothTransition (3 / 4) * (Real.pi * (r / 2) ^ 2) ≤ radialMass r := by
  let B := Metric.closedBall (0 : ℂ) (r / 2)
  have hc : 0 < Real.smoothTransition (3 / 4) :=
    Real.smoothTransition.pos_of_pos (by norm_num)
  have hB : (volume : Measure ℂ).real B = Real.pi * (r / 2) ^ 2 := by
    rw [Measure.real, Complex.volume_closedBall]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 2),
      mul_comm]
  refine ⟨by positivity, ?_⟩
  have hint : Integrable (radialWeight r) :=
    (radialWeight_smooth r).continuous.integrable_of_hasCompactSupport (radialWeight_compact hr)
  have hbound (z : ℂ) (hz : z ∈ B) : Real.smoothTransition (3 / 4) ≤ radialWeight r z := by
    have hz' : ‖z‖ ≤ r / 2 := by simpa [B, Metric.mem_closedBall] using hz
    apply Real.smoothTransition.monotone
    rw [Complex.normSq_eq_norm_sq]
    have hsq := (sq_le_sq₀ (norm_nonneg z) (by positivity : 0 ≤ r / 2)).2 hz'
    have hd := (div_le_iff₀ (sq_pos_of_ne_zero hr.ne')).mpr
      (show ‖z‖ ^ 2 ≤ (1 / 4) * r ^ 2 by nlinarith)
    linarith
  calc
    Real.smoothTransition (3 / 4) * (Real.pi * (r / 2) ^ 2) =
      ∫ _ : ℂ in B, Real.smoothTransition (3 / 4) := by
      rw [setIntegral_const, smul_eq_mul, hB, mul_comm]
    _ ≤ ∫ z in B, radialWeight r z :=
      setIntegral_mono_on (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
        hint.integrableOn measurableSet_closedBall hbound
    _ ≤ radialMass r :=
      setIntegral_le_integral hint (Eventually.of_forall (radialWeight_nonneg r))

private theorem radialMass_pos {r : ℝ} (hr : 0 < r) : 0 < radialMass r :=
  (radialMass_lower hr).1.trans_le (radialMass_lower hr).2

private noncomputable def radialKernel (r : ℝ) (z : ℂ) : ℝ :=
  radialWeight r z / radialMass r

private theorem radialKernel_smooth (r : ℝ) : ContDiff ℝ 2 (radialKernel r) :=
  (radialWeight_smooth r).div_const _

private theorem radialKernel_compact {r : ℝ} (hr : 0 < r) : HasCompactSupport (radialKernel r) :=
  HasCompactSupport.of_support_subset_isCompact (radialWeight_compact hr)
    (fun z hz => subset_tsupport (radialWeight r) (fun h => hz (by simp [radialKernel, h])))

private theorem radialKernel_support {r : ℝ} (hr : 0 < r) :
    Function.support (radialKernel r) ⊆ Metric.ball 0 r :=
  fun z hz => radialWeight_support hr (fun h => hz (by simp [radialKernel, h]))

private theorem radialKernel_integral {r : ℝ} (hr : 0 < r) :
    (∫ z, radialKernel r z) = 1 := by
  unfold radialKernel
  rw [integral_div, ← radialMass, div_self (radialMass_pos hr).ne']

private theorem radialKernel_integral_sub {r : ℝ} (hr : 0 < r) (x : ℂ) :
    (∫ z, radialKernel r (x - z)) = 1 := by
  rw [integral_sub_left_eq_self]
  exact radialKernel_integral hr

private theorem radialKernel_approx {u : ℂ → ℝ} (hu : LocallyIntegrable u (volume : Measure ℂ)) :
    ∀ᵐ x ∂(volume : Measure ℂ),
      Tendsto (fun r => ∫ z, radialKernel r (x - z) * u z)
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (u x)) := by
  let V := Besicovitch.vitaliFamily (volume : Measure ℂ)
  filter_upwards [V.ae_tendsto_average_norm_sub hu] with x hx
  have hlim := hx.comp (Besicovitch.tendsto_filterAt (volume : Measure ℂ) x)
  let C := 4 / Real.smoothTransition (3 / 4)
  apply tendsto_integral_smul_of_tendsto_average_norm_sub (g := fun r z => radialKernel r (x - z))
    C hlim (Eventually.of_forall fun r => hu.integrableOn_isCompact (isCompact_closedBall x r))
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with r hr
    exact (radialKernel_integral_sub hr x).symm
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with r hr z hz
    have hz' : ‖x - z‖ < r := by simpa [Metric.mem_ball] using radialKernel_support hr hz
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hz'.le
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with r hr z
    have hr' : 0 < r := hr
    have hM := radialMass_lower hr
    have hc : 0 < Real.smoothTransition (3 / 4) :=
      Real.smoothTransition.pos_of_pos (by norm_num)
    have hvol : (volume : Measure ℂ).real (Metric.closedBall x r) = Real.pi * r ^ 2 := by
      rw [Measure.real, Complex.volume_closedBall]
      simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
        mul_comm]
    rw [radialKernel, abs_of_nonneg (div_nonneg (radialWeight_nonneg r _) (radialMass_pos hr).le), hvol]
    calc
      radialWeight r (x - z) / radialMass r ≤ 1 / radialMass r :=
        div_le_div_of_nonneg_right (radialWeight_le_one r _) (radialMass_pos hr).le
      _ ≤ 1 / (Real.smoothTransition (3 / 4) * (Real.pi * (r / 2) ^ 2)) :=
        one_div_le_one_div_of_le hM.1 hM.2
      _ = C / (Real.pi * r ^ 2) := by
        dsimp [C]
        field_simp [hc.ne', Real.pi_ne_zero, hr'.ne']
        ring


private noncomputable def scalarConvolution (u v : ℂ → ℝ) : ℂ → ℝ :=
  u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] v

private theorem scalarConvolution_apply (u v : ℂ → ℝ) (x : ℂ) :
    scalarConvolution u v x = ∫ z, u z * v (x - z) := rfl

private theorem directional_convolution_right {u v : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    (hv : ContDiff ℝ 1 v) (hs : HasCompactSupport v) (a x : ℂ) :
    directional (scalarConvolution u v) a x = scalarConvolution u (directional v a) x := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hh := hs.hasFDerivAt_convolution_right L hu hv x
  change (fderiv ℝ (u ⋆[L, volume] v) x) a = _
  rw [hh.fderiv]
  exact convolution_precompR_apply L hu (hs.fderiv ℝ) (hv.continuous_fderiv one_ne_zero) x a

private theorem convolution_contDiff_two {u v : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    (hv : ContDiff ℝ 2 v) (hs : HasCompactSupport v) :
    ContDiff ℝ 2 (scalarConvolution u v) :=
  hs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hu hv

private theorem laplacian_convolution_right {u v : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    (hv : ContDiff ℝ 2 v) (hs : HasCompactSupport v) (x : ℂ) :
    (Δ (scalarConvolution u v)) x = scalarConvolution u (Δ v) x := by
  have hv₁ : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hV (a : ℂ) : directional (scalarConvolution u v) a = scalarConvolution u (directional v a) :=
    funext (directional_convolution_right hu hv₁ hs a)
  have hW (a : ℂ) : directional (scalarConvolution u (directional v a)) a x =
      scalarConvolution u (directional (directional v a) a) x :=
    directional_convolution_right hu (contDiff_directional hv a) (compactSupport_directional hs a) a x
  rw [laplacian_directional (convolution_contDiff_two hu hv hs), hV 1, hV Complex.I, hW 1, hW Complex.I]
  simp only [scalarConvolution_apply, laplacian_directional hv, mul_add]
  have hi (a : ℂ) : Integrable (fun z => u z * directional (directional v a) a (x - z)) :=
    (compactSupport_directional (compactSupport_directional hs a) a).convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ) hu (continuous_directional (contDiff_directional hv a) a) x
  rw [integral_add (hi 1) (hi Complex.I)]

private theorem directional_sub_arg {v : ℂ → ℝ} (hv : Differentiable ℝ v) (a x z : ℂ) :
    directional (fun t => v (x - t)) a z = -directional v a (x - z) := by
  have hh := (hv (x - z)).hasFDerivAt.comp z
    ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
  change HasFDerivAt (fun t => v (x - t)) _ z at hh
  unfold directional
  rw [hh.fderiv]
  simp

private theorem laplacian_sub_arg {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) (x z : ℂ) :
    (Δ (fun t => v (x - t))) z = (Δ v) (x - z) := by
  have hw : ContDiff ℝ 2 (fun t => v (x - t)) := hv.comp (contDiff_const.sub contDiff_id)
  have hd := hv.differentiable (by norm_num)
  have he (a : ℂ) : directional (fun t => v (x - t)) a =
      fun t => -directional v a (x - t) :=
    funext (directional_sub_arg hd a x)
  rw [laplacian_directional hw, laplacian_directional hv, he 1, he Complex.I]
  have ha (a : ℂ) : directional (fun t => -directional v a (x - t)) a z =
      directional (directional v a) a (x - z) := by
    have hd' := ((contDiff_directional hv a).differentiable one_ne_zero)
    have hh := directional_sub_arg hd' a x z
    rw [directional, show (fun t => -directional v a (x - t)) =
        -(fun t => directional v a (x - t)) from rfl]
    have hc : DifferentiableAt ℝ (fun t => directional v a (x - t)) z :=
      ((hd' _).hasFDerivAt.comp z ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))).differentiableAt
    rw [hc.hasFDerivAt.neg.fderiv]
    change -directional (fun t => directional v a (x - t)) a z = _
    rw [hh, neg_neg]
  rw [ha 1, ha Complex.I]

private def WeaklyHarmonic (u : ℂ → ℝ) (D : Set ℂ) : Prop :=
  ∀ ψ : ℂ → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
    ∫ z, u z * (Δ ψ) z = 0

private theorem radial_convolution_harmonic {u : ℂ → ℝ} {D : Set ℂ}
    (hu : LocallyIntegrable u volume) (hD : WeaklyHarmonic u D) {r : ℝ} (hr : 0 < r)
    {x : ℂ} (hx : ∀ᶠ y in 𝓝 x, Metric.closedBall y r ⊆ D) :
    HarmonicAt (scalarConvolution u (radialKernel r)) x := by
  have hk := radialKernel_smooth r
  have hs := radialKernel_compact hr
  refine ⟨(convolution_contDiff_two hu hk hs).contDiffAt, ?_⟩
  filter_upwards [hx] with y hy
  rw [laplacian_convolution_right hu hk hs, scalarConvolution_apply]
  let v : ℂ → ℝ := fun z => radialKernel r (y - z)
  have hvs : tsupport v ⊆ Metric.closedBall y r := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    have h := radialKernel_support hr (show y - z ∈ Function.support (radialKernel r) from hz)
    rw [Metric.mem_ball, dist_zero_right] at h
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using h.le
  have hc : HasCompactSupport v := (isCompact_closedBall y r).of_isClosed_subset isClosed_closure hvs
  have hv : ContDiff ℝ 2 v := hk.comp (contDiff_const.sub contDiff_id)
  have hh := hD v hv hc (hvs.trans hy)
  simp_rw [v, laplacian_sub_arg hk] at hh
  exact hh


private theorem scalarConvolution_comm (u v : ℂ → ℝ) :
    scalarConvolution u v = scalarConvolution v u := by
  change u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] v =
    v ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u
  have h : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm _ _
  conv_lhs => rw [← convolution_flip, h]

private theorem scalarConvolution_assoc {u v w : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    (hv : Continuous v) (hw : Continuous w) (hvs : HasCompactSupport v) (hws : HasCompactSupport w) :
    scalarConvolution (scalarConvolution u v) w = scalarConvolution u (scalarConvolution v w) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hvn : HasCompactSupport (fun z => ‖v z‖) := hvs.comp_left norm_zero
  have hwn : HasCompactSupport (fun z => ‖w z‖) := hws.comp_left norm_zero
  have hcv : LocallyIntegrable (fun z => ‖v z‖) volume := hv.norm.locallyIntegrable
  have hcw := hwn.continuous_convolution_right L hcv hw.norm
  have hcs := hvn.convolution L (μ := volume) hwn
  have hun : LocallyIntegrable (fun z => ‖u z‖) volume :=
    locallyIntegrableOn_univ.mp (hu.locallyIntegrableOn univ).norm
  funext x
  unfold scalarConvolution
  exact convolution_assoc L L L L mul_assoc hu.aestronglyMeasurable hv.aestronglyMeasurable
    hw.aestronglyMeasurable
    (Eventually.of_forall (hvs.convolutionExists_right L hu hv))
    (Eventually.of_forall (hwn.convolutionExists_right L hcv hw.norm))
    (hcs.convolutionExists_right L hun hcw x)

private theorem radialKernel_polar (r : ℝ) (p : ℝ × ℝ) :
    radialKernel r (Complex.polarCoord.symm p) = radialKernel r (p.1 : ℂ) := by
  simp only [radialKernel, radialWeight, Complex.normSq_eq_norm_sq, Complex.norm_polarCoord_symm,
    Complex.norm_real, Real.norm_eq_abs]

private theorem polar_sub_eq_circleMap (x : ℂ) (p : ℝ × ℝ) :
    x - Complex.polarCoord.symm p = circleMap x (-p.1) p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  simp only [Complex.ofReal_cos, Complex.ofReal_sin]
  push_cast
  ring

private theorem harmonic_circle_integral {u : ℂ → ℝ} {x : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hu : HarmonicOnNhd u (Metric.closedBall x r)) :
    (∫ θ in Ioo (-Real.pi) Real.pi, u (circleMap x (-r) θ)) = (2 * Real.pi) * u x := by
  have h : HarmonicOnNhd u (Metric.closedBall x |(-r)|) := by simpa [abs_of_nonneg hr] using hu
  have ht := h.circleAverage_eq
  rw [Real.circleAverage_eq_integral_add (-Real.pi),
    intervalIntegral.integral_comp_add_right (fun θ => u (circleMap x (-r) θ)) (-Real.pi),
    zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring, smul_eq_mul, ← div_eq_inv_mul] at ht
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  exact (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp ht |>.trans (mul_comm _ _)

private theorem radial_convolution_reproduces {u : ℂ → ℝ} (hu : Continuous u) {x : ℂ} {r : ℝ}
    (hr : 0 < r) (hh : HarmonicOnNhd u (Metric.closedBall x r)) :
    scalarConvolution u (radialKernel r) x = u x := by
  let k := radialKernel r
  have hk : Continuous k := (radialKernel_smooth r).continuous
  have ks : HasCompactSupport k := radialKernel_compact hr
  let F : ℂ → ℝ := fun z => k z * (u (x - z) - u x)
  let P : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi
  let B : Set (ℝ × ℝ) := Icc 0 r ×ˢ Icc (-Real.pi) Real.pi
  let A : ℝ × ℝ → ℝ := fun p => p.1 * F (Complex.polarCoord.symm p)
  have hAc : Continuous A := by
    have hp : Continuous (fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ)) := by
      simp_rw [Complex.polarCoord_symm_apply]
      fun_prop
    exact continuous_fst.mul ((hk.comp hp).mul
      ((hu.comp (continuous_const.sub hp)).sub continuous_const))
  have hz (p : ℝ × ℝ) (hp : p ∈ P) (h : p ∉ B) : A p = 0 := by
    have hp' : 0 < p.1 := hp.1
    have hb : ¬ p.1 ≤ r := fun hpr => h ⟨⟨hp'.le, hpr⟩, hp.2.1.le, hp.2.2.le⟩
    have hz' : k (Complex.polarCoord.symm p) = 0 := by
      by_contra hn
      have hl := radialKernel_support hr hn
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp'] at hl
      exact hb hl.le
    change p.1 * (k (Complex.polarCoord.symm p) * _) = 0
    rw [hz', zero_mul, mul_zero]
  have hiB : IntegrableOn A B := hAc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hPm : MeasurableSet P := measurableSet_Ioi.prod measurableSet_Ioo
  have hBm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hiP : IntegrableOn A P := by
    have he : P.indicator A = (P ∩ B).indicator A := by
      funext p
      by_cases hp : p ∈ P <;> by_cases hb : p ∈ B <;> simp [hp, hb, hz]
    rw [← integrable_indicator_iff hPm, he, integrable_indicator_iff (hPm.inter hBm)]
    exact hiB.mono_set inter_subset_right
  have hi : (∫ z, F z) = 0 := by
    rw [← Complex.integral_comp_polarCoord_symm F]
    change (∫ p in P, A p) = 0
    rw [Measure.volume_eq_prod, setIntegral_prod A
      (show IntegrableOn A P ((volume : Measure ℝ).prod (volume : Measure ℝ)) by
        simpa only [Measure.volume_eq_prod] using hiP)]
    have he : (fun t : ℝ => ∫ θ in Ioo (-Real.pi) Real.pi, A (t, θ)) =ᵐ[
        (volume : Measure ℝ).restrict (Ioi 0)] (fun _ => 0) := by
      change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0),
        (∫ θ in Ioo (-Real.pi) Real.pi, A (t, θ)) = 0
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Eventually.of_forall fun t ht => by
        have htp : 0 < t := ht
        simp only [A, F, k, radialKernel_polar, polar_sub_eq_circleMap]
        rw [integral_const_mul, integral_const_mul]
        by_cases ht' : t ≤ r
        · have hH : HarmonicOnNhd u (Metric.closedBall x t) :=
            hh.mono (Metric.closedBall_subset_closedBall ht')
          have hp : IntegrableOn (fun θ => u (circleMap x (-t) θ)) (Ioo (-Real.pi) Real.pi) :=
            (hu.comp (continuous_circleMap _ _)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
          rw [integral_sub hp (integrableOn_const (measure_Ioo_lt_top (μ := volume)).ne),
            harmonic_circle_integral htp.le hH, setIntegral_const, smul_eq_mul,
            Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
          ring
        · have htz : k (t : ℂ) = 0 := by
            by_contra ht0
            have htB := radialKernel_support hr ht0
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp] at htB
            exact ht' htB.le
          rw [show radialKernel r (t : ℂ) = 0 from htz]
          simp
    trans (∫ _ : ℝ in Ioi 0, (0 : ℝ))
    · exact integral_congr_ae he
    · simp
  have hInt₁ : Integrable (fun z => k z * u (x - z)) :=
    (hk.mul (hu.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ks.mul_right
  have hInt₂ : Integrable (fun z => k z * u x) :=
    (hk.mul continuous_const).integrable_of_hasCompactSupport ks.mul_right
  change (∫ z, k z * (u (x - z) - u x)) = 0 at hi
  simp_rw [mul_sub] at hi
  rw [integral_sub hInt₁ hInt₂,
    integral_mul_const, show (∫ z, k z) = 1 from radialKernel_integral hr, one_mul] at hi
  rw [scalarConvolution_comm u k, scalarConvolution_apply]
  exact sub_eq_zero.mp hi

private theorem radial_convolutions_eq {u : ℂ → ℝ} {D : Set ℂ} {x : ℂ} {r s : ℝ}
    (hu : LocallyIntegrable u volume) (hw : WeaklyHarmonic u D) (hr : 0 < r) (hs : 0 < s)
    (hball : Metric.closedBall x (2 * (r + s)) ⊆ D) :
    scalarConvolution u (radialKernel r) x = scalarConvolution u (radialKernel s) x := by
  have hkr := radialKernel_smooth r
  have hks := radialKernel_smooth s
  have hcr := radialKernel_compact hr
  have hcs := radialKernel_compact hs
  have hlocal (a b : ℝ) (hab : a + b = r + s) (ha : 0 < a) (hb : 0 < b) :
      HarmonicOnNhd (scalarConvolution u (radialKernel a)) (Metric.closedBall x b) := by
    intro y hy
    apply radial_convolution_harmonic hu hw ha
    filter_upwards [Metric.ball_mem_nhds y (show 0 < r + s by positivity)] with z hz v hv
    apply hball
    rw [Metric.mem_closedBall] at hy hv ⊢
    rw [Metric.mem_ball] at hz
    have h₁ := dist_triangle v z x
    have h₂ := dist_triangle z y x
    linarith
  calc
    scalarConvolution u (radialKernel r) x =
      scalarConvolution (scalarConvolution u (radialKernel r)) (radialKernel s) x :=
        (radial_convolution_reproduces (convolution_contDiff_two hu hkr hcr).continuous hs
          (hlocal r s rfl hr hs)).symm
    _ = scalarConvolution (scalarConvolution u (radialKernel s)) (radialKernel r) x := by
      rw [scalarConvolution_assoc hu hkr.continuous hks.continuous hcr hcs,
        scalarConvolution_assoc hu hks.continuous hkr.continuous hcs hcr,
        scalarConvolution_comm (radialKernel r) (radialKernel s)]
    _ = scalarConvolution u (radialKernel s) x :=
      radial_convolution_reproduces (convolution_contDiff_two hu hks hcs).continuous hr
        (hlocal s r (add_comm s r) hs hr)

private theorem exists_harmonic_representative {u : ℂ → ℝ} {D : Set ℂ}
    (hu : LocallyIntegrable u volume) (hD : IsOpen D) (hw : WeaklyHarmonic u D) :
    ∃ U : ℂ → ℝ, HarmonicOnNhd U D ∧ U =ᵐ[(volume : Measure ℂ)] u := by
  classical
  let f : ℂ → ℝ → ℝ := fun x r => scalarConvolution u (radialKernel r) x
  let l := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
  have hloc (x : ℂ) (hx : x ∈ D) : ∃ r > 0,
      Metric.closedBall x (5 * r) ⊆ D ∧
      Metric.ball x r ⊆ D ∧ ∀ y ∈ Metric.ball x r, Tendsto (f y) l (𝓝 (f y r)) := by
    obtain ⟨δ, hd, hδ⟩ := Metric.isOpen_iff.mp hD x hx
    let r := δ / 6
    have hr : 0 < r := by dsimp [r]; positivity
    have hsmall : Metric.ball x r ⊆ D := (Metric.ball_subset_ball (by dsimp [r]; linarith)).trans hδ
    have hbig : Metric.closedBall x (5 * r) ⊆ D :=
      (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hδ
    refine ⟨r, hr, hbig, hsmall, ?_⟩
    intro y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with s hs hs'
    have hsr : s < r := hs'
    have hball : Metric.closedBall y (2 * (r + s)) ⊆ D := by
      intro z hz
      apply hδ
      rw [Metric.mem_ball] at hy ⊢
      rw [Metric.mem_closedBall] at hz
      have ht := dist_triangle z y x
      dsimp [r] at *
      linarith
    exact radial_convolutions_eq hu hw hr hs hball
  have hl (x : ℂ) (hx : x ∈ D) : ∃ t, Tendsto (f x) l (𝓝 t) := by
    obtain ⟨r, hr, _, _, h⟩ := hloc x hx
    exact ⟨f x r, h x (Metric.mem_ball_self hr)⟩
  let U : ℂ → ℝ := fun x => if hx : x ∈ D then Classical.choose (hl x hx) else u x
  have hU (x : ℂ) (hx : x ∈ D) : Tendsto (f x) l (𝓝 (U x)) := by
    simpa only [U, dif_pos hx] using Classical.choose_spec (hl x hx)
  refine ⟨U, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, hbig, hsub, hconv⟩ := hloc x hx
    have hder : HarmonicAt (scalarConvolution u (radialKernel r)) x := by
      apply radial_convolution_harmonic hu hw hr
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy z hz
      apply hbig
      rw [Metric.mem_ball] at hy
      rw [Metric.mem_closedBall] at hz ⊢
      linarith [dist_triangle z y x]
    apply (harmonicAt_congr_nhds ?_).mpr hder
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact tendsto_nhds_unique (hU y (hsub hy)) (hconv y hy)
  · filter_upwards [radialKernel_approx hu] with x hx
    by_cases h : x ∈ D
    · have hx' : Tendsto (f x) l (𝓝 (u x)) := by
        simpa only [f, l, scalarConvolution_apply, mul_comm] using hx
      exact tendsto_nhds_unique (hU x h) hx'
    · simp [U, h]


private theorem harmonic_local_min_constant {u : ℂ → ℝ} {x : ℂ}
    (hu : HarmonicAt u x) (hm : IsLocalMin u x) : u =ᶠ[𝓝 x] fun _ => u x := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_ball.eventually_iff.mp hu.eventually
  obtain ⟨F, hF, heq⟩ := (show HarmonicOnNhd u (Metric.ball x r) from h).exists_analyticOnNhd_ball_re_eq
  let G : ℂ → ℂ := fun z => Complex.exp (-F z)
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ G z := by
    filter_upwards [Metric.ball_mem_nhds x hr] with z hz
    exact (Complex.hasDerivAt_exp _).differentiableAt.comp z ((hF z hz).differentiableAt.neg)
  have hmax : IsLocalMax (norm ∘ G) x := by
    filter_upwards [hm, Metric.ball_mem_nhds x hr] with z hz hz'
    change ‖G z‖ ≤ ‖G x‖
    simp only [G, Complex.norm_exp, Complex.neg_re, heq hz', heq hx, Real.exp_le_exp]
    exact neg_le_neg hz
  filter_upwards [Complex.norm_eventually_eq_of_isLocalMax hd hmax, Metric.ball_mem_nhds x hr]
    with z hz hz'
  simp only [G, Complex.norm_exp, Complex.neg_re, heq hz', heq hx] at hz
  have h₁ := Real.exp_le_exp.mp hz.le
  have h₂ := Real.exp_le_exp.mp hz.ge
  linarith

private theorem harmonic_nonneg_from_frontier {u : ℂ → ℝ} {D : Set ℂ} (hD : IsOpen D)
    (hc : IsCompact (closure D)) (hp : closure D ≠ univ)
    (hu : ContinuousOn u (closure D)) (hh : HarmonicOnNhd u D)
    (hb : ∀ z ∈ frontier D, 0 ≤ u z) :
    ∀ z ∈ closure D, 0 ≤ u z := by
  intro z hz
  by_contra hneg
  obtain ⟨x, hx, hm⟩ := hc.exists_isMinOn ⟨z, hz⟩ hu
  have hxm : u x ≤ u z := hm hz
  have hxneg : u x < 0 := by linarith
  let M : Set ℂ := closure D ∩ u ⁻¹' {u x}
  have hMx : x ∈ M := ⟨hx, rfl⟩
  have hsub : M ⊆ D := by
    rintro y ⟨hy, hval⟩
    by_contra hn
    have hyf : y ∈ frontier D := ⟨hy, by simpa only [hD.interior_eq] using hn⟩
    have hyx : u y = u x := hval
    linarith [hb y hyf]
  have hMo : IsOpen M := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hyd : y ∈ D := hsub hy
    have hyv : u y = u x := hy.2
    have hmin : IsLocalMin u y :=
      IsMinOn.isLocalMin (fun w hw => hyv.symm ▸ hm hw)
        (mem_of_superset (hD.mem_nhds hyd) subset_closure)
    filter_upwards [harmonic_local_min_constant (hh y hyd) hmin, hD.mem_nhds hyd] with w hw hd
    exact ⟨subset_closure hd, hw.trans hyv⟩
  have hMc : IsClosed M := hu.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hU := isPreconnected_univ.subset_isClopen ⟨hMc, hMo⟩ ⟨x, mem_univ _, hMx⟩
  have he : closure D = univ := eq_univ_iff_forall.mpr fun w => (hU (mem_univ w)).1
  exact hp he

private theorem harmonic_strict_positive {u : ℂ → ℝ} {D : Set ℂ} (hD : IsOpen D)
    (hp : IsPreconnected D) (hh : HarmonicOnNhd u D)
    (hn : ∀ z ∈ D, 0 ≤ u z) (he : ∃ z ∈ D, 0 < u z) :
    ∀ z ∈ D, 0 < u z := by
  let A : Set ℂ := D ∩ u ⁻¹' {0}
  let B : Set ℂ := D ∩ u ⁻¹' Ioi 0
  have ha : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx, h0⟩
    have hx0 : u x = 0 := h0
    have hm : IsLocalMin u x := by
      filter_upwards [hD.mem_nhds hx] with y hy
      exact hx0 ▸ hn y hy
    filter_upwards [hD.mem_nhds hx, harmonic_local_min_constant (hh x hx) hm] with y hy h
    exact ⟨hy, h.trans hx0⟩
  have hb : IsOpen B := hh.contDiffOn.continuousOn.isOpen_inter_preimage hD isOpen_Ioi
  have hs : D ⊆ A ∪ B := by
    intro z hz
    rcases eq_or_lt_of_le (hn z hz) with h | h
    · exact Or.inl ⟨hz, h.symm⟩
    · exact Or.inr ⟨hz, h⟩
  have hd : D ∩ (A ∩ B) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    rintro z ⟨_, hz, hz'⟩
    have h₀ : u z = 0 := hz.2
    have h₁ : 0 < u z := hz'.2
    linarith
  obtain hA | hB := (isPreconnected_iff_subset_of_disjoint.mp hp) A B ha hb hs hd
  · obtain ⟨x, hx, h⟩ := he
    have h₀ : u x = 0 := (hA hx).2
    linarith
  · exact fun z hz => (hB hz).2

private theorem harmonic_comp_analytic {u : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hu : HarmonicAt u (f z)) (hf : AnalyticAt ℂ f z) : HarmonicAt (u ∘ f) z := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_ball.eventually_iff.mp hu.eventually
  obtain ⟨F, hF, hEq⟩ := (show HarmonicOnNhd u (Metric.ball (f z) r) from h).exists_analyticOnNhd_ball_re_eq
  have ha := ((hF _ (Metric.mem_ball_self hr)).comp hf).harmonicAt_re
  apply (harmonicAt_congr_nhds ?_).mp ha
  filter_upwards [hf.continuousAt (Metric.ball_mem_nhds (f z) hr)] with w hw
  exact hEq hw

private noncomputable def hopfBarrier (r : ℝ) (z : ℂ) : ℝ :=
  (((r : ℂ) ^ 2 * z - z ^ 3)).im

private theorem hopfBarrier_formula (r : ℝ) (z : ℂ) :
    hopfBarrier r z = z.im * (r ^ 2 - 3 * z.re ^ 2 + z.im ^ 2) := by
  simp [hopfBarrier, pow_succ, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private theorem hopfBarrier_harmonic (r : ℝ) (z : ℂ) : HarmonicAt (hopfBarrier r) z := by
  have h : AnalyticAt ℂ (fun w : ℂ => (r : ℂ) ^ 2 * w - w ^ 3) z := by fun_prop
  exact h.harmonicAt_im


private def exterior (K : Set ℂ) : Set ℂ := Metric.ball 0 1 \ K

private structure DirichletLimit (K : Set ℂ) where
  value : FunctionSpace
  grad : GradientSpace
  trial : ℕ → ℂ → ℝ
  plateau : ∀ n, Plateau K (trial n)
  range_trial : ∀ n z, trial n z ∈ Icc 0 1
  value_limit : Tendsto (fun n => functionLp (trial n) (plateau n).smooth.continuous
    (compact_support_in_disk (plateau n).inside)) atTop (𝓝 value)
  grad_limit : Tendsto (fun n => gradientLp (trial n) (plateau n).smooth
    (compact_support_in_disk (plateau n).inside)) atTop (𝓝 grad)
  grad_mem : grad ∈ closure (plateauGradients K)
  grad_min : ∀ v ∈ closure (plateauGradients K), ‖grad‖ ≤ ‖v‖
  energy : ‖grad‖ ^ 2 = cap K

private noncomputable abbrev DirichletLimit.trialValue {K : Set ℂ} (p : DirichletLimit K) (n : ℕ) :=
  functionLp (p.trial n) (p.plateau n).smooth.continuous (compact_support_in_disk (p.plateau n).inside)

private noncomputable abbrev DirichletLimit.trialGradient {K : Set ℂ} (p : DirichletLimit K) (n : ℕ) :=
  gradientLp (p.trial n) (p.plateau n).smooth (compact_support_in_disk (p.plateau n).inside)

private def DirichletLimit.relabel {K L : Set ℂ} (p : DirichletLimit K) (e : K = L) : DirichletLimit L :=
  e ▸ p

private theorem DirichletLimit.relabel_value {K L : Set ℂ} (p : DirichletLimit K) (e : K = L) :
    (p.relabel e).value = p.value := by cases e; rfl

private theorem DirichletLimit.relabel_grad {K L : Set ℂ} (p : DirichletLimit K) (e : K = L) :
    (p.relabel e).grad = p.grad := by cases e; rfl

private theorem dirichletLimit_exists {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ Metric.ball 0 1) :
    Nonempty (DirichletLimit K) := by
  obtain ⟨v, hv, hm⟩ := exists_min_gradient hK hD
  obtain ⟨u, f, hf, hr, hu, hl⟩ := exists_bounded_plateau_limits hv hm
  exact ⟨⟨u, v, f, hf, hr, hu, hl, hv, hm, min_gradient_sq_eq_cap hK hD hv hm⟩⟩

private theorem DirichletLimit.weakly_harmonic {K : Set ℂ} (p : DirichletLimit K) :
    WeaklyHarmonic p.value (exterior K) := by
  intro ψ hψ _ hσ
  exact weak_harmonic_at_limit p.plateau p.value_limit p.grad_limit p.grad_mem p.grad_min hψ hσ

private theorem DirichletLimit.harmonic_representative {K : Set ℂ} (p : DirichletLimit K)
    (hK : IsClosed K) :
    ∃ U : ℂ → ℝ, HarmonicOnNhd U (exterior K) ∧ U =ᵐ[(volume : Measure ℂ)] p.value :=
  exists_harmonic_representative ((Lp.memLp p.value).locallyIntegrable (by norm_num)) 
    (Metric.isOpen_ball.sdiff hK) p.weakly_harmonic

private theorem tendsto_ae_subseq_of_Tendsto_lp_two {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → ℂ → E} {g : ℕ → Lp E 2 (volume : Measure ℂ)} {h : Lp E 2 (volume : Measure ℂ)}
    (hf : ∀ n, g n =ᵐ[(volume : Measure ℂ)] f n) (hg : Tendsto g atTop (𝓝 h)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ z ∂(volume : Measure ℂ),
      Tendsto (fun n => f (s n) z) atTop (𝓝 (h z)) := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hh := tendstoInMeasure_of_tendsto_Lp hg
  exact (hh.congr hf EventuallyEq.rfl).exists_seq_tendsto_ae

private theorem DirichletLimit.value_ae {K : Set ℂ} (p : DirichletLimit K) :
    ∀ᵐ z ∂(volume : Measure ℂ), p.value z ∈ Icc 0 1 ∧
      (z ∈ K → p.value z = 1) ∧ (z ∉ Metric.ball 0 1 → p.value z = 0) := by
  obtain ⟨s, _, hs⟩ := tendsto_ae_subseq_of_Tendsto_lp_two
    (fun n => show p.trialValue n =ᵐ[(volume : Measure ℂ)] p.trial n from MemLp.coeFn_toLp _) p.value_limit
  filter_upwards [hs] with z hz
  refine ⟨isClosed_Icc.mem_of_tendsto hz (Eventually.of_forall fun n => p.range_trial (s n) z), ?_, ?_⟩
  · intro hk
    have he : (fun n => p.trial (s n) z) = fun _ => 1 :=
      funext fun n => ((p.plateau (s n)).onK z hk).self_of_nhds
    rw [he] at hz
    exact tendsto_nhds_unique hz tendsto_const_nhds
  · intro hzD
    have he : (fun n => p.trial (s n) z) = fun _ => 0 := by
      funext n
      exact (notMem_tsupport_iff_eventuallyEq.mp (fun h =>
        hzD ((p.plateau (s n)).inside h))).self_of_nhds
    rw [he] at hz
    exact tendsto_nhds_unique hz tendsto_const_nhds

private theorem DirichletLimit.grad_ae {K : Set ℂ} (p : DirichletLimit K) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∉ exterior K → p.grad z = 0 := by
  obtain ⟨s, _, hs⟩ := tendsto_ae_subseq_of_Tendsto_lp_two
    (fun n => show p.trialGradient n =ᵐ[(volume : Measure ℂ)] gradient (p.trial n) from MemLp.coeFn_toLp _) p.grad_limit
  filter_upwards [hs] with z hz hzK
  have he (n : ℕ) : gradient (p.trial (s n)) z = 0 := by
    by_cases h : z ∈ Metric.ball (0 : ℂ) 1
    · have hk : z ∈ K := by
        by_contra h'
        exact hzK ⟨h, h'⟩
      rw [((p.plateau (s n)).onK z hk).gradient_eq, gradient_fun_const]
    · have hns : z ∉ tsupport (p.trial (s n)) := fun h' => h ((p.plateau (s n)).inside h')
      rw [(notMem_tsupport_iff_eventuallyEq.mp hns).gradient_eq]
      exact gradient_fun_const z (0 : ℝ)
  have he' : (fun n => gradient (p.trial (s n)) z) = fun _ => 0 := funext he
  rw [he'] at hz
  exact tendsto_nhds_unique hz tendsto_const_nhds


private theorem eqOn_of_continuousOn_of_ae_eq {f g : ℂ → ℝ} {D : Set ℂ} (hD : IsOpen D)
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (he : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ D → f z = g z) : EqOn f g D := by
  intro x hx
  by_contra hn
  have hO : IsOpen {z ∈ D | (f - g) z ∈ ({0} : Set ℝ)ᶜ} :=
    (hf.sub hg).isOpen_inter_preimage hD isClosed_singleton.isOpen_compl
  have ht : x ∈ {z ∈ D | (f - g) z ∈ ({0} : Set ℝ)ᶜ} :=
    ⟨hx, by simpa [Pi.sub_apply, sub_eq_zero] using hn⟩
  have hp := hO.measure_pos (volume : Measure ℂ) ⟨x, ht⟩
  have hzero := ae_iff.mp he
  have hs : {z ∈ D | (f - g) z ∈ ({0} : Set ℝ)ᶜ} ⊆
      {z | ¬(z ∈ D → f z = g z)} := by
    rintro z ⟨hz, hnz⟩ hh
    exact hnz (by simp [Pi.sub_apply, hh hz])
  exact hp.ne' (measure_mono_null hs hzero)

private theorem continuous_mul_supported {f g : ℂ → ℝ} {D : Set ℂ} (hD : IsOpen D)
    (hf : Continuous f) (hg : ContinuousOn g D) (hs : tsupport f ⊆ D) :
    Continuous (fun z => f z * g z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport f
  · exact hf.continuousAt.mul ((hg z (hs hz)).continuousAt (hD.mem_nhds (hs hz)))
  · apply continuousAt_const.congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    change 0 = f y * g y
    simp [hy]

private theorem contOn_directional {U : ℂ → ℝ} {D : Set ℂ} (hD : IsOpen D)
    (hU : ContDiffOn ℝ 2 U D) (a : ℂ) : ContinuousOn (directional U a) D :=
  (hU.continuousOn_fderiv_of_isOpen hD (by norm_num)).clm_apply continuousOn_const

private theorem local_integration_by_parts {U ψ : ℂ → ℝ} {D : Set ℂ} (hD : IsOpen D)
    (hU : ContDiffOn ℝ 2 U D) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ D) (a : ℂ) :
    ∫ z, directional U a z * ψ z = -(∫ z, U z * directional ψ a z) := by
  have hcs := compactSupport_directional hc a
  have hts : tsupport (directional ψ a) ⊆ tsupport ψ := tsupport_fderiv_apply_subset ℝ a
  have h1 := (continuous_mul_supported hD (continuous_directional hψ a)
    hU.continuousOn (hts.trans hs)).integrable_of_hasCompactSupport (μ := (volume : Measure ℂ)) hcs.mul_right
  have h2 := (continuous_mul_supported hD hψ.continuous
    (contOn_directional hD hU a) hs).integrable_of_hasCompactSupport (μ := (volume : Measure ℂ)) hc.mul_right
  have h3 := (continuous_mul_supported hD hψ.continuous
    hU.continuousOn hs).integrable_of_hasCompactSupport (μ := (volume : Measure ℂ)) hc.mul_right
  have hpart := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := ψ) (g := U) (v := a) h1 h2 h3
    (fun z _ => hψ.differentiable one_ne_zero z)
    (fun z hz => ((hU.differentiableOn (by norm_num)) z (hs hz)).differentiableAt (hD.mem_nhds (hs hz)))
  simpa [directional, mul_comm] using hpart

private theorem DirichletLimit.grad_eq_ae {K : Set ℂ} (p : DirichletLimit K) (hK : IsClosed K)
    {U : ℂ → ℝ} (hU : HarmonicOnNhd U (exterior K)) (ha : U =ᵐ[(volume : Measure ℂ)] p.value) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∈ exterior K → p.grad z = gradient U z := by
  have hD : IsOpen (exterior K) := Metric.isOpen_ball.sdiff hK
  have hi (a : ℂ) : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ exterior K →
      ⟪p.grad z, a⟫_ℝ = directional U a z := by
    have hL : MemLp (fun z => ⟪p.grad z, a⟫_ℝ) 2 volume := (Lp.memLp p.grad).inner_const a
    have hG := (hL.locallyIntegrable (by norm_num)).locallyIntegrableOn (exterior K)
    have hV := (contOn_directional hD hU.contDiffOn a).locallyIntegrableOn hD.measurableSet
      (μ := (volume : Measure ℂ))
    have hh := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG.sub hV)
      (fun ψ hψ hc hs => by
        have hd : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
        have hI := integrable_l2_inner_test p.grad a hd.continuous hc
        have hJ := (continuous_mul_supported hD hd.continuous
          (contOn_directional hD hU.contDiffOn a) hs).integrable_of_hasCompactSupport (μ := (volume : Measure ℂ)) hc.mul_right
        have hA := weak_deriv_at_limit p.plateau p.value_limit p.grad_limit a hd hc
        have hB := local_integration_by_parts hD hU.contDiffOn hd hc hs a
        have he : (∫ z, U z * directional ψ a z) = ∫ z, p.value z * directional ψ a z := by
          apply integral_congr_ae
          filter_upwards [ha] with z hz
          rw [hz]
        rw [he] at hB
        simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
        rw [integral_sub (by simpa [mul_comm] using hI) hJ]
        have hC : (∫ z, ψ z * ⟪p.grad z, a⟫_ℝ) = ∫ z, ⟪p.grad z, a⟫_ℝ * ψ z :=
          integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
        have hE : (∫ z, ψ z * directional U a z) = ∫ z, directional U a z * ψ z :=
          integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
        rw [hC, hE, hA, hB, sub_self])
    filter_upwards [hh] with z hz h
    exact sub_eq_zero.mp (hz h)
  filter_upwards [hi 1, hi Complex.I] with z h₁ h₂ hz
  have h₁' : ⟪p.grad z, (1 : ℂ)⟫_ℝ = ⟪gradient U z, (1 : ℂ)⟫_ℝ := by
    rw [inner_gradient_left]
    exact h₁ hz
  have h₂' : ⟪p.grad z, Complex.I⟫_ℝ = ⟪gradient U z, Complex.I⟫_ℝ := by
    rw [inner_gradient_left]
    exact h₂ hz
  have hr (w : ℂ) : ⟪w, (1 : ℂ)⟫_ℝ = w.re := by simp
  have hi (w : ℂ) : ⟪w, Complex.I⟫_ℝ = w.im := by simp [Complex.mul_re]
  exact Complex.ext (by simpa only [hr] using h₁') (by simpa only [hi] using h₂')


private theorem transition_deriv_zero {x : ℝ} (hx : x ∉ Icc 0 1) :
    deriv Real.smoothTransition x = 0 := by
  by_cases h : x < 0
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.deriv_eq, deriv_const]
  · have hx₁ : 1 < x := lt_of_not_ge fun h' => hx ⟨le_of_not_gt h, h'⟩
    have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hx₁] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [he.deriv_eq, deriv_const]

private theorem transition_deriv_bounded :
    ∃ B ≥ (0 : ℝ), ∀ x, ‖deriv Real.smoothTransition x‖ ≤ B := by
  have h : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc.image h).isBounded.exists_norm_le
  refine ⟨max 0 B, le_max_left .., fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hB _ (mem_image_of_mem _ hx)).trans (le_max_right ..)
  · rw [transition_deriv_zero hx, norm_zero]
    exact le_max_left ..

private noncomputable def cutTest (η φ : ℂ → ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  η z * Real.smoothTransition (((n : ℝ) + 1) * φ z - 1)

private theorem cutTest_support (η φ : ℂ → ℝ) (n : ℕ) :
    tsupport (cutTest η φ n) ⊆ tsupport η := by
  apply closure_mono
  intro z hz
  exact fun hn => hz (by simp [cutTest, hn])

private theorem cutTest_support_positive (η φ : ℂ → ℝ) (hφ : Continuous φ) (n : ℕ) :
    tsupport (cutTest η φ n) ⊆ {z | 0 < φ z} := by
  have hk : 0 < (n : ℝ) + 1 := by positivity
  have hc : IsClosed {z | 1 ≤ ((n : ℝ) + 1) * φ z} :=
    isClosed_le continuous_const (continuous_const.mul hφ)
  have hs : tsupport (cutTest η φ n) ⊆ {z | 1 ≤ ((n : ℝ) + 1) * φ z} := by
    apply closure_minimal _ hc
    intro z hz
    by_contra h
    have hn : ((n : ℝ) + 1) * φ z < 1 := lt_of_not_ge h
    have hx : ((n : ℝ) + 1) * φ z - 1 ≤ 0 := by linarith
    exact hz (by unfold cutTest; rw [Real.smoothTransition.zero_of_nonpos hx, mul_zero])
  intro z hz
  by_contra h
  have hn := hs hz
  change 1 ≤ ((n : ℝ) + 1) * φ z at hn
  have hh := mul_nonpos_of_nonneg_of_nonpos hk.le (le_of_not_gt h)
  linarith

private theorem cutTest_contDiff {η φ : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hφ : ContDiff ℝ 1 φ)
    (n : ℕ) : ContDiff ℝ 1 (cutTest η φ n) := by
  unfold cutTest
  fun_prop

private theorem cutTest_fderiv {η φ : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hφ : ContDiff ℝ 1 φ)
    (n : ℕ) (z : ℂ) :
    fderiv ℝ (cutTest η φ n) z =
      Real.smoothTransition (((n : ℝ) + 1) * φ z - 1) • fderiv ℝ η z +
        (η z * (((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * φ z - 1))) •
          fderiv ℝ φ z := by
  let k : ℝ := (n : ℝ) + 1
  have hdη := (hη.differentiable one_ne_zero z).hasFDerivAt
  have hdφ := (hφ.differentiable one_ne_zero z).hasFDerivAt.const_mul k
  have had := hdφ.sub_const (1 : ℝ)
  have ht := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (k * φ z - 1)).hasDerivAt
  have hs := ht.comp_hasFDerivAt z had
  change fderiv ℝ (η * (Real.smoothTransition ∘ fun x => k * φ x - 1)) z = _
  rw [(hdη.mul hs).fderiv]
  ext v
  simp only [Function.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  dsimp [k]
  ring

private theorem cutTest_grad_bound {η φ : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport η) {C : ℝ} (hC : 0 ≤ C)
    (hvan : ∀ z ∈ tsupport η, ‖η z‖ ≤ C * |φ z|) :
    ∃ B ≥ (0 : ℝ), ∀ n z, ‖gradient (cutTest η φ n) z‖ ≤ B * (tsupport η).indicator (fun _ => 1) z := by
  obtain ⟨H, hH⟩ := (hc.image (hη.continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  obtain ⟨L, hL⟩ := (hc.image (hφ.continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  obtain ⟨M, hM, hb⟩ := transition_deriv_bounded
  let B := max 0 H + 2 * C * M * max 0 L
  refine ⟨B, by dsimp [B]; positivity, fun n z => ?_⟩
  by_cases hz : z ∈ tsupport η
  · rw [Set.indicator_of_mem hz, mul_one, gradient_norm_eq, cutTest_fderiv hη hφ]
    let k : ℝ := (n : ℝ) + 1
    let y : ℝ := k * φ z - 1
    have hk : 0 < k := by dsimp [k]; positivity
    have hηb : ‖fderiv ℝ η z‖ ≤ max 0 H := (hH _ (mem_image_of_mem _ hz)).trans (le_max_right ..)
    have hφb : ‖fderiv ℝ φ z‖ ≤ max 0 L := (hL _ (mem_image_of_mem _ hz)).trans (le_max_right ..)
    have hfirst : ‖Real.smoothTransition y • fderiv ℝ η z‖ ≤ max 0 H := by
      rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg y)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one y)).trans hηb
    have hsecond : ‖(η z * (k * deriv Real.smoothTransition y)) • fderiv ℝ φ z‖ ≤
        2 * C * M * max 0 L := by
      by_cases hy : y ∈ Icc 0 1
      · have hy₁ : 0 < φ z := by
          have h := hy.1
          change 0 ≤ k * φ z - 1 at h
          by_contra hn
          linarith [mul_nonpos_of_nonneg_of_nonpos hk.le (le_of_not_gt hn)]
        have hy₂ : k * φ z ≤ 2 := by
          have h := hy.2
          change k * φ z - 1 ≤ 1 at h
          linarith
        have he : ‖η z‖ * k ≤ 2 * C := by
          calc
            ‖η z‖ * k ≤ (C * |φ z|) * k := mul_le_mul_of_nonneg_right (hvan z hz) hk.le
            _ = C * (k * φ z) := by rw [abs_of_pos hy₁]; ring
            _ ≤ 2 * C := by rw [mul_comm 2 C]; exact mul_le_mul_of_nonneg_left hy₂ hC
        rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg hk.le, ← mul_assoc ‖η z‖]
        exact mul_le_mul (mul_le_mul he (hb y) (norm_nonneg _) (by positivity))
          hφb (norm_nonneg _) (by positivity)
      · rw [transition_deriv_zero hy, mul_zero, mul_zero, zero_smul, norm_zero]
        positivity
    exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)
  · rw [Set.indicator_of_notMem hz, mul_zero]
    have hh : z ∉ tsupport (cutTest η φ n) := fun h => hz (cutTest_support η φ n h)
    rw [(notMem_tsupport_iff_eventuallyEq.mp hh).gradient_eq]
    change ‖gradient (fun _ : ℂ => (0 : ℝ)) z‖ ≤ 0
    rw [gradient_fun_const, norm_zero]

private theorem cutTest_grad_eventual {η φ : ℂ → ℝ} (hφ : Continuous φ) {z : ℂ}
    (hz : 0 < φ z) : ∀ᶠ n : ℕ in atTop, gradient (cutTest η φ n) z = gradient η z := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.1 ht) (3 / φ z)] with n hn
  have h : 2 < ((n : ℝ) + 1) * φ z := by
    have h₁ := (div_le_iff₀ hz).mp hn
    nlinarith
  have hev : cutTest η φ n =ᶠ[𝓝 z] η := by
    filter_upwards [((continuous_const.mul hφ).continuousAt)
      (Ioi_mem_nhds h)] with w hw
    have hh : 1 ≤ ((n : ℝ) + 1) * φ w - 1 := by
      change 2 < ((n : ℝ) + 1) * φ w at hw
      linarith
    simp [cutTest, Real.smoothTransition.one_of_one_le hh]
  exact hev.gradient_eq

private theorem DirichletLimit.orthogonal_cutdown {K : Set ℂ} (p : DirichletLimit K)
    {η φ : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (hφ : ContDiff ℝ 1 φ) (hσ : HasCompactSupport η)
    (hD : ∀ z ∈ tsupport η, 0 < φ z → z ∈ exterior K)
    (hzero : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ tsupport η → φ z ≤ 0 → p.grad z = 0)
    {C : ℝ} (hC : 0 ≤ C) (hvan : ∀ z ∈ tsupport η, ‖η z‖ ≤ C * |φ z|) :
    ∫ z, ⟪p.grad z, gradient η z⟫_ℝ = 0 := by
  obtain ⟨B, hB, hbound⟩ := cutTest_grad_bound hη hφ hσ hC hvan
  let J : ℕ → ℂ → ℝ := fun n z => ⟪p.grad z, gradient (cutTest η φ n) z⟫_ℝ
  let J₀ : ℂ → ℝ := fun z => ⟪p.grad z, gradient η z⟫_ℝ
  let b : ℂ → ℝ := (tsupport η).indicator fun z => B * ‖p.grad z‖
  have hb : Integrable b (volume : Measure ℂ) := by
    rw [show b = (tsupport η).indicator (fun z => ‖p.grad z‖ * B) by
      funext z; simp [b, mul_comm]]
    rw [integrable_indicator_iff (isClosed_tsupport η).measurableSet]
    exact (((Lp.memLp p.grad).locallyIntegrable (by norm_num)).integrableOn_isCompact hσ).norm.mul_const B
  have intlim : Tendsto (fun n => ∫ z, J n z) atTop (𝓝 (∫ z, J₀ z)) := by
    refine tendsto_integral_of_dominated_convergence b ?_ hb ?_ ?_
    · intro n
      have hc : Continuous (gradient (cutTest η φ n)) :=
        (toDual ℝ ℂ).symm.continuous.comp ((cutTest_contDiff hη hφ n).continuous_fderiv one_ne_zero)
      exact (Lp.aestronglyMeasurable p.grad).inner hc.aestronglyMeasurable
    · intro n
      apply Eventually.of_forall
      intro z
      calc
        ‖J n z‖ ≤ ‖p.grad z‖ * ‖gradient (cutTest η φ n) z‖ := norm_inner_le_norm _ _
        _ ≤ ‖p.grad z‖ * (B * (tsupport η).indicator (fun _ => 1) z) :=
          mul_le_mul_of_nonneg_left (hbound n z) (norm_nonneg _)
        _ = b z := by by_cases hz : z ∈ tsupport η <;> simp [b, hz, mul_comm]
    · filter_upwards [hzero] with z hz
      by_cases h : z ∈ tsupport η
      · by_cases hn : φ z ≤ 0
        · simp [J, J₀, hz h hn, tendsto_const_nhds]
        · apply tendsto_const_nhds.congr'
          filter_upwards [cutTest_grad_eventual (η := η) hφ.continuous (lt_of_not_ge hn)] with n hn'
          simp only [J, J₀, hn']
      · have he : gradient η z = 0 := by
          rw [(notMem_tsupport_iff_eventuallyEq.mp h).gradient_eq]
          exact gradient_fun_const z (0 : ℝ)
        have he' (n : ℕ) : gradient (cutTest η φ n) z = 0 := by
          rw [(notMem_tsupport_iff_eventuallyEq.mp (fun hh => h (cutTest_support η φ n hh))).gradient_eq]
          exact gradient_fun_const z (0 : ℝ)
        simp only [J, J₀, he, he', inner_zero_right]
        exact tendsto_const_nhds
  have he (n : ℕ) : (∫ z, J n z) = 0 := by
    apply min_gradient_orthogonal p.grad_mem p.grad_min (cutTest_contDiff hη hφ n)
    exact fun z hz => hD z (cutTest_support η φ n hz) (cutTest_support_positive η φ hφ.continuous n hz)
  simp_rw [he] at intlim
  exact tendsto_nhds_unique intlim tendsto_const_nhds


private theorem conj_measurePreserving :
    MeasurePreserving (conj : ℂ → ℂ) volume volume := by
  refine ⟨Complex.conjCLE.continuous.measurable, ?_⟩
  have ht : ((Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap).det = -1 := by
    simpa using Complex.det_conjAe
  simpa [ht] using Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
    (f := (Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap) (by rw [ht]; norm_num)

private theorem laplacian_conj_arg (f : ℂ → ℝ) (z : ℂ) :
    (Δ (f ∘ conj)) z = (Δ f) (conj z) := by
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE
  change (Δ (f ∘ L)) z = (Δ f) (L z)
  have hd := Complex.conjCLE.iteratedFDerivWithin_comp_right f
    (s := univ) uniqueDiffOn_univ (x := z) (mem_univ _) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hd
  change iteratedFDeriv ℝ 2 (f ∘ L) z =
    (iteratedFDeriv ℝ 2 f (L z)).compContinuousLinearMap (fun _ => L) at hd
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, hd,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h₁ : (fun i : Fin 2 => L (![1, 1] i)) = ![1, 1] := by
    ext i
    fin_cases i <;> simp [L]
  have h₂ : (fun i : Fin 2 => L (![Complex.I, Complex.I] i)) = (-1 : ℝ) • ![Complex.I, Complex.I] := by
    ext i
    fin_cases i <;> simp [L]
  rw [h₁, h₂]
  have h := (iteratedFDeriv ℝ 2 f (L z)).map_smul_univ
    (fun _ : Fin 2 => (-1 : ℝ)) ![Complex.I, Complex.I]
  have hv : (fun i : Fin 2 => (-1 : ℝ) • ![Complex.I, Complex.I] i) =
      (-1 : ℝ) • ![Complex.I, Complex.I] := rfl
  rw [hv] at h
  exact congrArg ((iteratedFDeriv ℝ 2 f (L z) ![1, 1]) + ·) (by simpa only [
    Fin.prod_univ_two, neg_mul_neg, one_mul, one_smul] using h)

private theorem conj_ball_ofReal (x r : ℝ) (z : ℂ) :
    conj z ∈ Metric.ball (x : ℂ) r ↔ z ∈ Metric.ball (x : ℂ) r := by
  simp only [Metric.mem_ball, dist_eq_norm]
  have h : conj (z - (x : ℂ)) = conj z - (x : ℂ) := by simp
  rw [← h, Complex.norm_conj]

private theorem global_fderiv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContDiff ℝ 1 f) (hσ : HasCompactSupport f) :
    ∃ B ≥ (0 : ℝ), ∀ z, ‖fderiv ℝ f z‖ ≤ B := by
  obtain ⟨B, hB⟩ := (hσ.image (hf.continuous_fderiv one_ne_zero)).isBounded.exists_norm_le
  refine ⟨max 0 B, le_max_left .., fun z => ?_⟩
  by_cases hz : z ∈ tsupport f
  · exact (hB _ (mem_image_of_mem _ hz)).trans (le_max_right ..)
  · rw [(notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]
    change ‖fderiv ℝ (fun _ : ℂ => (0 : E)) z‖ ≤ _
    simpa only [fderiv_fun_const, Pi.zero_apply, norm_zero] using le_max_left (0 : ℝ) B

private theorem norm_sub_conj_eq (z : ℂ) : ‖z - conj z‖ = 2 * |z.im| := by
  have h : z - conj z = (((2 * z.im : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  norm_num

private theorem DirichletLimit.odd_extension {K : Set ℂ} (p : DirichletLimit K) (hK : IsClosed K)
    {U : ℂ → ℝ} (hU : HarmonicOnNhd U (exterior K)) (ha : U =ᵐ[(volume : Measure ℂ)] p.value)
    {x r σ c : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hp : ∀ z ∈ Metric.ball (x : ℂ) r, 0 < σ * z.im → z ∈ exterior K)
    (hn : ∀ z ∈ Metric.ball (x : ℂ) r, σ * z.im ≤ 0 → z ∉ exterior K)
    (hc : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Metric.ball (x : ℂ) r → σ * z.im ≤ 0 → p.value z = c) :
    ∃ V : ℂ → ℝ, HarmonicOnNhd V (Metric.ball (x : ℂ) r) ∧
      (∀ z ∈ Metric.ball (x : ℂ) r, 0 < σ * z.im → V z = U z) ∧
      ∀ z ∈ Metric.ball (x : ℂ) r, z.im = 0 → V z = c := by
  let D : Set ℂ := Metric.ball (x : ℂ) r
  let φ : ℂ → ℝ := fun z => σ * z.im
  let W : ℂ → ℝ := fun z => p.value z - p.value (conj z)
  have hdf : ContDiff ℝ 1 φ := contDiff_const.mul Complex.imCLM.contDiff
  have hP : ∀ z, φ (conj z) = -φ z := fun z => by simp [φ]
  have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hmp := conj_measurePreserving
  let L : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have hwr : LocallyIntegrable W volume := by
    have h₁ := (Lp.memLp p.value).locallyIntegrable (by norm_num)
    have h₂ : LocallyIntegrable (fun z => p.value (conj z)) volume :=
      ((Lp.memLp p.value).comp_measurePreserving hmp).locallyIntegrable (by norm_num)
    exact h₁.sub h₂
  have hw : WeaklyHarmonic W D := by
    intro ψ hψ hψc hψs
    let ψ' : ℂ → ℝ := ψ ∘ conj
    let η : ℂ → ℝ := ψ - ψ'
    have hψ' : ContDiff ℝ 2 ψ' := hψ.comp L.contDiff
    have hts : tsupport ψ' = conj ⁻¹' tsupport ψ := by
      change tsupport (ψ ∘ Complex.conjCLE.toHomeomorph) = _
      exact tsupport_comp_eq_preimage ψ Complex.conjCLE.toHomeomorph
    have hψ'c : HasCompactSupport ψ' := by
      rw [HasCompactSupport, hts, show conj ⁻¹' tsupport ψ = conj '' tsupport ψ by
        ext z; constructor
        · intro hz
          exact ⟨conj z, hz, by simp⟩
        · rintro ⟨w, hw, rfl⟩
          simpa using hw]
      exact hψc.image L.continuous
    have hηs : tsupport η ⊆ D := by
      refine (tsupport_sub ψ ψ').trans (union_subset hψs ?_)
      intro z hz
      rw [hts] at hz
      exact (conj_ball_ofReal x r z).mp (hψs hz)
    have hη := hψ.sub hψ'
    have hηc := hψc.sub hψ'c
    have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
    obtain ⟨B, hB, hB'⟩ := global_fderiv_bound hψ₁ hψc
    have hvan (z : ℂ) : ‖η z‖ ≤ (2 * B) * |φ z| := by
      have he := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hψ₁.differentiable one_ne_zero z) (fun z _ => hB' z) (convex_univ (𝕜 := ℝ))
        (mem_univ (conj z)) (mem_univ z)
      change ‖ψ z - ψ (conj z)‖ ≤ _
      rw [norm_sub_conj_eq] at he
      rw [show |φ z| = |z.im| by simp [φ, abs_mul, hσ']]
      linarith only [he]
    have hzero := p.orthogonal_cutdown (hη.of_le (by norm_num)) hdf hηc
      (fun z hz h => hp z (hηs hz) h)
      (by filter_upwards [p.grad_ae] with z hz h h' using hz (hn z (hηs h) h'))
      (mul_nonneg (by norm_num) hB) (fun z _ => hvan z)
    have hweak := weak_laplacian_at_limit p.plateau p.value_limit p.grad_limit hη hηc
    rw [hzero, neg_zero] at hweak
    have hp₁ (f : ℂ → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
        Integrable (fun z => p.value z * (Δ f) z) := by
      have h (a : ℂ) := contDiff_directional hf a
      have hh (a : ℂ) := compactSupport_directional hfc a
      simp_rw [laplacian_directional hf, mul_add]
      exact (integrable_l2_mul_test p.value (continuous_directional (h 1) 1)
        (compactSupport_directional (hh 1) 1)).add
        (integrable_l2_mul_test p.value (continuous_directional (h Complex.I) Complex.I)
          (compactSupport_directional (hh Complex.I) Complex.I))
    let f : ℂ → ℝ := fun z => p.value z * (Δ ψ') z
    have hfi : Integrable f := hp₁ ψ' hψ' hψ'c
    have hcg : (fun z => p.value (conj z) * (Δ ψ) z) = f ∘ conj := by
      funext z
      change p.value (conj z) * (Δ ψ) z = p.value (conj z) * (Δ (ψ ∘ conj)) (conj z)
      rw [laplacian_conj_arg ψ, show conj (conj z) = z by simp]
    have hi : (∫ z, p.value (conj z) * (Δ ψ) z) = ∫ z, p.value z * (Δ ψ') z := by
      rw [hcg]
      exact hmp.integral_comp Complex.conjCLE.toHomeomorph.toMeasurableEquiv.measurableEmbedding f
    have hfi' : Integrable (fun z => p.value (conj z) * (Δ ψ) z) := by
      rw [hcg]
      exact (hmp.integrable_comp hfi.aestronglyMeasurable).mpr hfi
    simp only [W, sub_mul]
    rw [integral_sub (hp₁ ψ hψ hψc) hfi', hi, ← integral_sub (hp₁ ψ hψ hψc) hfi]
    trans (∫ z, p.value z * (Δ (ψ - ψ')) z)
    · apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        have hl := hψ.contDiffAt (x := z) |>.laplacian_sub (hψ'.contDiffAt (x := z))
        change p.value z * (Δ ψ) z - p.value z * (Δ ψ') z =
          p.value z * (Δ (ψ - ψ')) z
        rw [hl, mul_sub]
    · exact hweak
  obtain ⟨Y, hY, hy⟩ := exists_harmonic_representative hwr Metric.isOpen_ball hw
  let V : ℂ → ℝ := fun z => Y z + c
  have hhv : HarmonicOnNhd V D := fun z hz => (hY z hz).add (harmonicAt_const _)
  refine ⟨V, hhv, ?_, ?_⟩
  · intro z hz hpos
    let E := D ∩ {w | 0 < φ w}
    have hE : IsOpen E := Metric.isOpen_ball.inter (isOpen_lt continuous_const hdf.continuous)
    have hδ : E ⊆ exterior K := fun w hw => hp w hw.1 hw.2
    have hAe : ∀ᵐ w ∂(volume : Measure ℂ), w ∈ E → V w = U w := by
      filter_upwards [hy, ha, hmp.quasiMeasurePreserving.ae hc] with w hw hu hc' hh
      have hcc : p.value (conj w) = c := by
        apply hc' ((conj_ball_ofReal x r w).mpr hh.1)
        change φ (conj w) ≤ 0
        rw [hP]
        exact neg_nonpos.mpr (show 0 < φ w from hh.2).le
      simp [V, hw, W, hu, hcc]
    exact eqOn_of_continuousOn_of_ae_eq hE (hhv.contDiffOn.continuousOn.mono inter_subset_left)
      (hU.contDiffOn.continuousOn.mono hδ) hAe ⟨hz, hpos⟩
  · intro z hz hi
    have hcont : ContinuousOn (fun w => -(Y (conj w))) D :=
      (hY.contDiffOn.continuousOn.comp L.continuous.continuousOn
        (fun w hw => (conj_ball_ofReal x r w).mpr hw)).neg
    have hAe : ∀ᵐ w ∂(volume : Measure ℂ), w ∈ D → Y w = -(Y (conj w)) := by
      filter_upwards [hy, hmp.quasiMeasurePreserving.ae_eq_comp hy] with w hw hw' _
      change Y (conj w) = W (conj w) at hw'
      rw [hw, hw']
      simp [W]
    have he := eqOn_of_continuousOn_of_ae_eq Metric.isOpen_ball hY.contDiffOn.continuousOn hcont hAe hz
    have hconj : conj z = z := by apply Complex.ext <;> simp [hi]
    change Y z = -(Y (conj z)) at he
    rw [hconj] at he
    change Y z + c = c
    linarith


private theorem line_energy_segment {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hs : tsupport u ⊆ Metric.ball 0 1) {t : ℝ} (ht : 0 < t) (ha : 1 ≤ u ((1 - t : ℝ) : ℂ)) :
    1 / (2 * t) ≤ ∫ y in (0 : ℝ)..t,
      ‖fderiv ℝ u (((1 - t : ℝ) : ℂ) + (y : ℂ) * (1 + Complex.I))‖ ^ 2 := by
  let x : ℂ := ((1 - t : ℝ) : ℂ)
  let d : ℂ := 1 + Complex.I
  have hX : x + (t : ℂ) * d ∉ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right, not_lt]
    have he : (x + (t : ℂ) * d).re = 1 := by
      simp [x, d, Complex.mul_re]
    simpa only [he] using Complex.re_le_norm (x + (t : ℂ) * d)
  have hz : u (x + (t : ℂ) * d) = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h => hX (hs h))).self_of_nhds
  have hd : ‖d‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    norm_num [d, Complex.normSq_apply]
  have hE := line_energy hu x d ht.le
  rw [hz, zero_sub, neg_sq, hd, mul_comm t 2] at hE
  apply (div_le_iff₀ (by positivity : 0 < 2 * t)).2
  rw [mul_comm]
  have hA := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1)
    (zero_le_one.trans ha)).2 ha
  simpa only [x, d, Complex.ofReal_sub, Complex.ofReal_one, one_pow] using hA.trans hE

private theorem affine_line_lintegral (Q : ℂ → ℝ≥0∞) (hQ : Measurable Q) :
    (∫⁻ t : ℝ, ∫⁻ y : ℝ, Q (((1 - t : ℝ) : ℂ) + (y : ℂ) * (1 + Complex.I))) = ∫⁻ z, Q z := by
  let f : ℝ → ℝ → ℝ≥0∞ := fun t y => Q (((1 - t : ℝ) : ℂ) + (y : ℂ) * (1 + Complex.I))
  have hf : Measurable (Function.uncurry f) := hQ.comp (by fun_prop)
  rw [show (fun t : ℝ => ∫⁻ y : ℝ,
      Q (((1 - t : ℝ) : ℂ) + (y : ℂ) * (1 + Complex.I))) = fun t => ∫⁻ y, f t y from rfl,
    lintegral_lintegral_swap hf.aemeasurable]
  have hline (y : ℝ) : (∫⁻ t, f t y) =
      ∫⁻ (x : ℝ), Q (x + (y : ℂ) * Complex.I) := by
    let F : ℝ → ℝ≥0∞ := fun x => Q (x + (y : ℂ) * Complex.I)
    have hF : Measurable F := hQ.comp (by fun_prop)
    have he : (fun t => f t y) = fun t => F (1 + y - t) := by
      funext t
      unfold f F
      congr 1
      push_cast
      ring
    rw [he]
    exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 + y)).lintegral_comp hF
  simp_rw [hline]
  have he : (∫⁻ z, Q z) =
      ∫⁻ p : ℝ × ℝ, Q (Complex.measurableEquivRealProd.symm p) :=
    (Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp hQ).symm
  rw [he, Measure.volume_eq_prod]
  have hprod : AEMeasurable (fun p : ℝ × ℝ => Q (Complex.measurableEquivRealProd.symm p))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (hQ.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable
  rw [lintegral_prod _ hprod]
  have hp (x y : ℝ) : Complex.measurableEquivRealProd.symm (x, y) = x + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd, Complex.mul_re, Complex.mul_im]
  simp_rw [hp]
  apply (lintegral_lintegral_swap _).symm
  exact (hQ.comp (show Measurable (fun p : ℝ × ℝ =>
    (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) by fun_prop)).aemeasurable

private theorem segment_capacity_lower {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ Metric.ball 0 1)
    {b : ℝ} (hb : 0 ≤ b) (hb₁ : b < 1) (hseg : ∀ x ∈ Icc (0 : ℝ) b, (x : ℂ) ∈ K) :
    -(Real.log (1 - b)) / 2 ≤ cap K := by
  obtain ⟨v, hv, hv₁, hv₂, hv₃⟩ := is_admissible_test hK hD
  unfold cap
  refine le_csInf ⟨∫ z, ‖fderiv ℝ v z‖ ^ 2, v, hv, hv₁, hv₂, hv₃, rfl⟩ ?_
  rintro _ ⟨u, hu, hu₁, hu₂, hu₃, rfl⟩
  let Q : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)
  have hQc : Continuous (fun z => ‖fderiv ℝ u z‖ ^ 2) := (hu.continuous_fderiv one_ne_zero).norm.pow 2
  have hQm : Measurable Q := ENNReal.measurable_ofReal.comp hQc.measurable
  have hE : Integrable (fun z => ‖fderiv ℝ u z‖ ^ 2) := by
    have h := gradient_memLp hu hu₁
    simpa only [gradient_norm_eq] using (memLp_two_iff_integrable_sq_norm h.1).mp h
  let a := 1 - b
  have ha : 0 < a := sub_pos.mpr hb₁
  have hab : a ≤ 1 := by dsimp [a]; linarith
  have hfi : IntegrableOn (fun t : ℝ => 1 / (2 * t)) (Ioc a 1) := by
    apply (ContinuousOn.integrableOn_compact isCompact_Icc ?_).mono_set Ioc_subset_Icc_self
    apply continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
    intro t ht
    exact mul_ne_zero (by norm_num) (ha.trans_le ht.1).ne'
  have hlog : (∫ t in Ioc a 1, 1 / (2 * t)) = -(Real.log a) / 2 := by
    rw [← intervalIntegral.integral_of_le hab,
      show (fun t : ℝ => 1 / (2 * t)) = fun t => (1 / 2 : ℝ) * t⁻¹ by
        funext t; rw [one_div, mul_inv_rev]; ring,
      intervalIntegral.integral_const_mul, integral_inv]
    · simp; ring
    · rw [Set.uIcc_of_le hab]
      exact fun hh => ha.not_ge hh.1
  have hn : ∀ᵐ t ∂(volume.restrict (Ioc a 1)), 0 ≤ 1 / (2 * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htp := ha.trans ht.1
    positivity
  have hmono : (∫⁻ t in Ioc a 1, ENNReal.ofReal (1 / (2 * t))) ≤
      ∫⁻ t : ℝ, ∫⁻ y : ℝ, Q (((1 - t : ℝ) : ℂ) + (y : ℂ) * (1 + Complex.I)) := by
    calc
      _ ≤ ∫⁻ t in Ioc a 1, ∫⁻ y : ℝ, Q (((1 - t : ℝ) : ℂ) + (y : ℂ) * (1 + Complex.I)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hp := ha.trans ht.1
        have hx : 1 - t ∈ Icc (0 : ℝ) b := by
          have h1 := ht.1
          change 1 - b < t at h1
          exact ⟨sub_nonneg.mpr ht.2, by linarith⟩
        have h := ENNReal.ofReal_le_ofReal (line_energy_segment hu hu₂ hp (hu₃ _ (hseg _ hx)))
        have hint : IntegrableOn (fun y : ℝ => ‖fderiv ℝ u
            (((1 - t : ℝ) : ℂ) + (y : ℂ) * (1 + Complex.I))‖ ^ 2) (Ioc 0 t) :=
          ((hQc.comp (show Continuous (fun y : ℝ => (((1 - t : ℝ) : ℂ) + (y : ℂ) *
            (1 + Complex.I))) by fun_prop)).intervalIntegrable (μ := volume) 0 t).1
        rw [intervalIntegral.integral_of_le hp.le,
          ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)] at h
        exact h.trans (setLIntegral_le_lintegral _ _)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hn, hlog,
    affine_line_lintegral Q hQm,
    show (∫⁻ z, Q z) = _ from (ofReal_integral_eq_lintegral_ofReal hE
      (Eventually.of_forall fun _ => sq_nonneg _)).symm] at hmono
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp hmono


private theorem DirichletLimit.range_harmonic {K : Set ℂ} (p : DirichletLimit K) (hK : IsClosed K)
    {U : ℂ → ℝ} (hU : HarmonicOnNhd U (exterior K)) (ha : U =ᵐ[(volume : Measure ℂ)] p.value) :
    ∀ z ∈ exterior K, U z ∈ Icc 0 1 := by
  let f : ℂ → ℝ := fun z => max 0 (min 1 (U z))
  have hf : ContinuousOn f (exterior K) := by
    unfold f
    have hu := hU.contDiffOn.continuousOn
    fun_prop
  have he : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ exterior K → f z = U z := by
    filter_upwards [ha, p.value_ae] with z hz hr _
    rw [← hz] at hr
    dsimp [f]
    rw [min_eq_right hr.1.2, max_eq_right hr.1.1]
  intro z hz
  have h := eqOn_of_continuousOn_of_ae_eq (Metric.isOpen_ball.sdiff hK) hf
    hU.contDiffOn.continuousOn he hz
  rw [← h]
  exact ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

private def upperRectangle (r : ℝ) : Set ℂ :=
  {z | |z.re| < r ∧ z.im ∈ Ioo 0 r}

private def upperRectangleClosed (r : ℝ) : Set ℂ :=
  {z | |z.re| ≤ r ∧ z.im ∈ Icc 0 r}

private theorem upperRectangle_open (r : ℝ) : IsOpen (upperRectangle r) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

private theorem upperRectangleClosed_compact (r : ℝ) :
    IsCompact (upperRectangleClosed r) := by
  have hc : IsClosed (upperRectangleClosed r) :=
    (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  refine (isCompact_closedBall (0 : ℂ) (2 * r)).of_isClosed_subset hc ?_
  rintro z ⟨hx, hy⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hh := norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
  rw [← hz, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hy.1] at hh
  linarith [hy.2]

private theorem rectangle_closure_subset (r : ℝ) :
    closure (upperRectangle r) ⊆ upperRectangleClosed r := by
  apply closure_minimal _ (upperRectangleClosed_compact r).isClosed
  rintro z ⟨hx, hy⟩
  exact ⟨hx.le, hy.1.le, hy.2.le⟩

private theorem hopf_derivative {u : ℂ → ℝ} {r derivative : ℝ} (hr : 0 < r)
    (hu : ContinuousOn u (upperRectangleClosed r)) (hh : HarmonicOnNhd u (upperRectangle r))
    (hn : ∀ z ∈ upperRectangleClosed r, 0 ≤ u z)
    (ht : ∀ x ∈ Icc (-r) r, 0 < u ((x : ℂ) + (r : ℂ) * Complex.I))
    (h₀ : u 0 = 0) (hd : HasDerivAt (fun t : ℝ => u ((t : ℂ) * Complex.I)) derivative 0) :
    0 < derivative := by
  let top : ℝ → ℂ := fun x => (x : ℂ) + (r : ℂ) * Complex.I
  have htC : Continuous top := by unfold top; fun_prop
  have htS : MapsTo top (Icc (-r) r) (upperRectangleClosed r) := by
    intro x hx
    have he : (top x).re = x := by simp [top, Complex.mul_re]
    have hi : (top x).im = r := by simp [top, Complex.mul_im]
    change |(top x).re| ≤ r ∧ (top x).im ∈ Icc 0 r
    exact ⟨he.symm ▸ abs_le.mpr hx, hi.symm ▸ ⟨hr.le, le_rfl⟩⟩
  obtain ⟨x, hx, hm⟩ := (isCompact_Icc (a := -r) (b := r)).exists_isMinOn
    ⟨0, by constructor <;> linarith⟩ (hu.comp htC.continuousOn htS)
  let c := u (top x) / (2 * r ^ 3)
  have hc : 0 < c := div_pos (ht _ hx) (by positivity)
  let W : ℂ → ℝ := fun z => u z - c * hopfBarrier r z
  have hB : Continuous (hopfBarrier r) := by
    unfold hopfBarrier
    exact Complex.continuous_im.comp (by fun_prop)
  have hW : ContinuousOn W (closure (upperRectangle r)) :=
    (hu.sub (continuous_const.mul hB).continuousOn).mono (rectangle_closure_subset r)
  have hH : HarmonicOnNhd W (upperRectangle r) := by
    intro z hz
    exact (hh z hz).sub ((hopfBarrier_harmonic r z).const_smul (c := c))
  have hnb (z : ℂ) (hz : z ∈ frontier (upperRectangle r)) : 0 ≤ W z := by
    have hclosed := rectangle_closure_subset r hz.1
    have hz₁ : |z.re| ≤ r := hclosed.1
    have hz₂ : 0 ≤ z.im := hclosed.2.1
    have hz₃ : z.im ≤ r := hclosed.2.2
    have hout : z ∉ upperRectangle r := by simpa only [(upperRectangle_open r).interior_eq] using hz.2
    rw [show W z = u z - c * hopfBarrier r z from rfl, sub_nonneg]
    by_cases hIm : z.im = 0
    · rw [hopfBarrier_formula, hIm, zero_mul, mul_zero]
      exact hn _ hclosed
    by_cases hTop : z.im = r
    · have hzr : z.re ∈ Icc (-r) r := abs_le.mp hz₁
      have htop : top z.re = z := by
        apply Complex.ext
        · simp [top, Complex.mul_re]
        · simp [top, Complex.mul_im, hTop]
      have hval := hm hzr
      change u (top x) ≤ u (top z.re) at hval
      rw [htop] at hval
      have hbar : hopfBarrier r z ≤ 2 * r ^ 3 := by
        rw [hopfBarrier_formula, hTop]
        nlinarith [mul_nonneg hr.le (sq_nonneg z.re)]
      refine (mul_le_mul_of_nonneg_left hbar hc.le).trans ?_
      simpa only [c, div_mul_cancel₀ _ (by positivity : 2 * r ^ 3 ≠ 0)] using hval
    have he : |z.re| = r := le_antisymm hz₁ (le_of_not_gt (fun h =>
      hout ⟨h, lt_of_le_of_ne hz₂ (Ne.symm hIm), lt_of_le_of_ne hz₃ hTop⟩))
    have hsq : z.re ^ 2 = r ^ 2 := by rw [← sq_abs z.re, he]
    have h₂ := (sq_le_sq₀ hz₂ hr.le).mpr hz₃
    have hb : hopfBarrier r z ≤ 0 := by
      rw [hopfBarrier_formula, hsq]
      exact mul_nonpos_of_nonneg_of_nonpos hz₂ (by linarith [sq_nonneg r])
    exact (mul_nonpos_of_nonneg_of_nonpos hc.le hb).trans (hn _ hclosed)
  have hcomp : IsCompact (closure (upperRectangle r)) :=
    (upperRectangleClosed_compact r).of_isClosed_subset isClosed_closure (rectangle_closure_subset r)
  have hproper : closure (upperRectangle r) ≠ univ := by
    intro h
    have hmem : (-Complex.I) ∈ closure (upperRectangle r) := by rw [h]; trivial
    have hz := (rectangle_closure_subset r hmem).2.1
    change 0 ≤ (-Complex.I).im at hz
    norm_num at hz
  have hb := harmonic_nonneg_from_frontier (upperRectangle_open r) hcomp hproper hW hH hnb
  have hlim := hd.tendsto_slope_zero_right
  have hlim' : Tendsto (fun t : ℝ => u ((t : ℂ) * Complex.I) / t) (𝓝[>] 0) (𝓝 derivative) := by
    simpa only [zero_add, Complex.ofReal_zero, zero_mul, h₀, sub_zero, smul_eq_mul,
      div_eq_inv_mul] using hlim
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] 0, c * r ^ 2 ≤ u ((t : ℂ) * Complex.I) / t := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t htp htr
    let z : ℂ := (t : ℂ) * Complex.I
    have hzr : z.re = 0 := by simp [z, Complex.mul_re]
    have hzi : z.im = t := by simp [z, Complex.mul_im]
    have hz : z ∈ upperRectangle r := ⟨by simpa only [hzr, abs_zero], by rw [hzi]; exact ⟨htp, htr⟩⟩
    have hv := hb z (subset_closure hz)
    have hval : c * (t * (r ^ 2 + t ^ 2)) ≤ u z := by
      simpa only [W, sub_nonneg, hopfBarrier_formula, hzr, hzi, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, sub_zero] using hv
    apply (le_div_iff₀ htp).mpr
    nlinarith only [hval, mul_nonneg (mul_nonneg hc.le htp.le) (sq_nonneg t)]
  exact (by positivity : 0 < c * r ^ 2).trans_le (ge_of_tendsto hlim' hdom)


private noncomputable def kleinDensity (z : ℂ) : ℝ :=
  (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ ^ 3

private theorem contDiff_normSq_complex {n : ℕ∞} : ContDiff ℝ n Complex.normSq := by
  have hx : ContDiff ℝ n Complex.re := Complex.reCLM.contDiff
  have hy : ContDiff ℝ n Complex.im := Complex.imCLM.contDiff
  rw [show (Complex.normSq : ℂ → ℝ) = fun w => w.re * w.re + w.im * w.im from
    funext Complex.normSq_apply]
  exact (hx.mul hx).add (hy.mul hy)

private theorem kleinToPoincare_contDiffOn {n : ℕ∞} :
    ContDiffOn ℝ n kleinToPoincare (Metric.ball 0 1) := by
  have hN : ContDiffOn ℝ n (fun z : ℂ => 1 - ‖z‖ ^ 2) (Metric.ball 0 1) := by
    simp only [← Complex.normSq_eq_norm_sq]
    exact contDiff_const.contDiffOn.sub contDiff_normSq_complex.contDiffOn
  have hs (z : ℂ) (hz : z ∈ Metric.ball 0 1) : 0 < 1 - ‖z‖ ^ 2 := by
    have h : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    nlinarith [norm_nonneg z]
  have hR := hN.sqrt (fun z hz => (hs z hz).ne')
  have hn : ContDiffOn ℝ n (fun z : ℂ => 1 + Real.sqrt (1 - ‖z‖ ^ 2)) (Metric.ball 0 1) :=
    contDiff_const.contDiffOn.add hR
  have h₁ : ContDiffOn ℝ n (fun z : ℂ => z) (Metric.ball 0 1) := contDiff_id.contDiffOn
  have h₂ : ContDiffOn ℝ n (fun z : ℂ => (1 + Real.sqrt (1 - ‖z‖ ^ 2))⁻¹)
      (Metric.ball 0 1) := hn.inv (fun z _ => by positivity)
  have ht := h₂.smul h₁
  convert ht using 1
  funext z
  change z / ((1 + Real.sqrt (1 - ‖z‖ ^ 2) : ℝ) : ℂ) =
    (1 + Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • z
  rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

private theorem kleinDensity_continuousOn :
    ContinuousOn kleinDensity (Metric.ball 0 1) := by
  unfold kleinDensity
  apply ContinuousOn.pow
  apply (Real.continuous_sqrt.comp_continuousOn
    (continuous_const.sub (continuous_norm.pow 2)).continuousOn).inv₀
  intro z hz
  apply (Real.sqrt_pos.2 _).ne'
  have h : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  change 0 < 1 - ‖z‖ ^ 2
  have h' : ‖z‖ ^ 2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 1)).mpr h
  linarith

private theorem norm_poincareToKlein (z : ℂ) :
    ‖poincareToKlein z‖ = 2 * ‖z‖ / (1 + ‖z‖ ^ 2) := by
  have hm : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [poincareToKlein, norm_div, norm_mul, hm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

private theorem poincareToKlein_sqrt {z : ℂ} (hz : ‖z‖ < 1) :
    Real.sqrt (1 - ‖poincareToKlein z‖ ^ 2) = (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by
  rw [norm_poincareToKlein]
  have h₀ : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have h₁ : 0 ≤ (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) :=
    div_nonneg (by nlinarith [norm_nonneg z]) h₀.le
  rw [show 1 - (2 * ‖z‖ / (1 + ‖z‖ ^ 2)) ^ 2 =
      ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)) ^ 2 by field_simp [h₀.ne']; ring,
    Real.sqrt_sq h₁]

private theorem poincareToKlein_smul (z : ℂ) :
    poincareToKlein z = (2 * (1 + Complex.normSq z)⁻¹) • z := by
  rw [poincareToKlein, Complex.normSq_eq_norm_sq, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv]
  push_cast
  ring

private theorem poincareToKlein_fderiv (z w : ℂ) :
    fderiv ℝ poincareToKlein z w =
      (2 * (1 + Complex.normSq z)⁻¹) • w +
        (2 * (-((1 + Complex.normSq z) ^ 2)⁻¹) * (2 * z.re * w.re + 2 * z.im * w.im)) • z := by
  let d : ℂ →L[ℝ] ℝ :=
    (z.re • Complex.reCLM + z.re • Complex.reCLM) +
      (z.im • Complex.imCLM + z.im • Complex.imCLM)
  have hnorm := (Complex.reCLM.hasFDerivAt (x := z)).mul Complex.reCLM.hasFDerivAt |>.add
    ((Complex.imCLM.hasFDerivAt (x := z)).mul Complex.imCLM.hasFDerivAt)
  have hq : HasFDerivAt (𝕜 := ℝ) (fun w : ℂ => Complex.normSq w) d z := by
    change HasFDerivAt (fun w : ℂ => w.re * w.re + w.im * w.im) d z at hnorm
    convert hnorm using 1
    exact funext Complex.normSq_apply
  have hn : (Complex.normSq z + 1) ≠ 0 := by rw [Complex.normSq_eq_norm_sq]; positivity
  have hd := ((hasDerivAt_inv hn).comp_hasFDerivAt z (hq.add_const 1)).const_mul 2
  have hh := hd.smul (hasFDerivAt_id z)
  have he : poincareToKlein = fun x => (2 * (Complex.normSq x + 1)⁻¹) • x :=
    funext fun x => by rw [poincareToKlein_smul, add_comm (1 : ℝ)]
  change HasFDerivAt (fun x : ℂ => (2 * (Complex.normSq x + 1)⁻¹) • x) _ z at hh
  rw [he, hh.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    add_comm (Complex.normSq z) 1, d, Function.comp_apply, id_eq]
  module

private theorem realDet_formula (A : ℂ →L[ℝ] ℂ) :
    A.det = (A 1).re * (A Complex.I).im - (A Complex.I).re * (A 1).im := by
  change A.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem poincareToKlein_det (z : ℂ) :
    (fderiv ℝ poincareToKlein z).det = 4 * (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ^ 3 := by
  let q : ℝ := 1 + Complex.normSq z
  let s : ℝ := 2 * q⁻¹
  let t : ℝ := -4 * (q ^ 2)⁻¹
  have hq : q ≠ 0 := by dsimp [q]; rw [Complex.normSq_eq_norm_sq]; positivity
  have h₁ : (fderiv ℝ poincareToKlein z 1).re = s + t * z.re ^ 2 := by
    simp only [poincareToKlein_fderiv, Complex.add_re, Complex.smul_re, Complex.one_re,
      Complex.one_im, mul_one, mul_zero, add_zero, s, t, q]
    ring
  have h₂ : (fderiv ℝ poincareToKlein z 1).im = t * z.re * z.im := by
    simp only [poincareToKlein_fderiv, Complex.add_im, Complex.smul_im, Complex.one_re,
      Complex.one_im, mul_one, mul_zero, add_zero, zero_add, t, q]
    ring
  have h₃ : (fderiv ℝ poincareToKlein z Complex.I).re = t * z.re * z.im := by
    simp only [poincareToKlein_fderiv, Complex.add_re, Complex.smul_re, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add, t, q]
    ring
  have h₄ : (fderiv ℝ poincareToKlein z Complex.I).im = s + t * z.im ^ 2 := by
    simp only [poincareToKlein_fderiv, Complex.add_im, Complex.smul_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_add, s, t, q]
    ring
  rw [realDet_formula, h₁, h₂, h₃, h₄,
    show (s + t * z.re ^ 2) * (s + t * z.im ^ 2) - (t * z.re * z.im) * (t * z.re * z.im) =
      s ^ 2 + s * t * (z.re ^ 2 + z.im ^ 2) by ring,
    show z.re ^ 2 + z.im ^ 2 = Complex.normSq z by rw [Complex.normSq_apply]; ring,
    ← Complex.normSq_eq_norm_sq]
  change (2 * q⁻¹) ^ 2 + (2 * q⁻¹) * (-4 * (q ^ 2)⁻¹) * Complex.normSq z =
    4 * (1 - Complex.normSq z) / q ^ 3
  have he : Complex.normSq z = q - 1 := by dsimp [q]; ring
  rw [he]
  field_simp [hq]
  <;> ring


private theorem hypArea_eq_klein_integral {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ Metric.ball 0 1) :
    hypArea (kleinToPoincare '' K) = ∫ z in K, kleinDensity z := by
  let A := kleinToPoincare '' K
  have hA : IsCompact A := hK.image_of_continuousOn
    ((kleinToPoincare_contDiffOn (n := 1)).continuousOn.mono hD)
  have hAD : ∀ z ∈ A, ‖z‖ < 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact kleinToPoincare_in_disk (by simpa [Metric.mem_ball] using hD hz)
  have he : poincareToKlein '' A = K := by
    rw [image_image]
    have hh : Set.EqOn (poincareToKlein ∘ kleinToPoincare) id K :=
      fun z hz => klein_inverse_left (by simpa [Metric.mem_ball] using hD hz)
    change (poincareToKlein ∘ kleinToPoincare) '' K = K
    rw [hh.image_eq, image_id]
  have hh : Differentiable ℝ poincareToKlein := by
    rw [show poincareToKlein = fun z => (2 * (1 + Complex.normSq z)⁻¹) • z from
      funext poincareToKlein_smul]
    have hd : Differentiable ℝ Complex.normSq :=
      contDiff_normSq_complex.differentiable (n := 1) one_ne_zero
    have h : Differentiable ℝ (fun z : ℂ => (1 + Complex.normSq z)⁻¹) :=
      ((differentiable_const (c := (1 : ℝ)) : Differentiable ℝ (fun _ : ℂ => (1 : ℝ))).add hd).inv (fun z => by
        change 1 + Complex.normSq z ≠ 0
        rw [Complex.normSq_eq_norm_sq]
        positivity)
    exact ((differentiable_const (c := (2 : ℝ)) : Differentiable ℝ (fun _ : ℂ => (2 : ℝ))).mul h).smul differentiable_id
  have hin : InjOn poincareToKlein A := by
    intro x hx y hy h
    simpa only [klein_inverse_right (hAD x hx), klein_inverse_right (hAD y hy)] using
      congrArg kleinToPoincare h
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ) hA.measurableSet
    (f' := fderiv ℝ poincareToKlein) (fun z _ => (hh z).hasFDerivAt.hasFDerivWithinAt)
    hin kleinDensity
  rw [he] at hcv
  rw [hcv]
  change hypArea A = _
  unfold hypArea
  apply setIntegral_congr_fun hA.measurableSet
  intro z hz
  have hn : (0 : ℝ) < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, hAD z hz]
  have hp : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  change 4 / (1 - ‖z‖ ^ 2) ^ 2 =
    |(fderiv ℝ poincareToKlein z).det| * kleinDensity (poincareToKlein z)
  rw [poincareToKlein_det, abs_of_nonneg (by positivity),
    kleinDensity, poincareToKlein_sqrt (hAD z hz)]
  field_simp [hn.ne', hp.ne']


private noncomputable def liftedTrial (f : ℂ → ℂ) (u : ℂ → ℝ) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ unitDisk then u (f z) else 0

private theorem liftedTrial_sub (f : ℂ → ℂ) (u v : ℂ → ℝ) :
    liftedTrial f (u - v) = liftedTrial f u - liftedTrial f v := by
  funext z
  by_cases hz : z ∈ unitDisk <;> simp [liftedTrial, hz]

private theorem liftedTrial_properties {f g : ℂ → ℂ}
    (hf : BijOn f unitDisk unitDisk) (hg : MapsTo g unitDisk unitDisk)
    (hgf : LeftInvOn g f unitDisk) (hfs : ContDiffOn ℝ 1 f unitDisk)
    (hgs : ContinuousOn g unitDisk) (hfd : ∀ z ∈ unitDisk, HasDerivAt f (deriv f z) z)
    {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hD : tsupport u ⊆ unitDisk) :
    ContDiff ℝ 1 (liftedTrial f u) ∧ tsupport (liftedTrial f u) ⊆ unitDisk ∧
      (∫ z, ‖fderiv ℝ (liftedTrial f u) z‖ ^ 2) = ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  obtain ⟨v, hv, _, hvD, he, hE⟩ := conformal_trial (D := unitDisk)
    (f := f) (g := g) Metric.isOpen_ball hf hg hgf hfs hgs (analytic_energyJacobian hfd) hu
    (compact_support_in_disk hD) hD
  have he' : liftedTrial f u = v := by
    funext z
    by_cases hz : z ∈ unitDisk
    · simp [liftedTrial, hz, he z hz]
    · have h := (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hvD h))).self_of_nhds
      simp [liftedTrial, hz, h]
  rw [he']
  exact ⟨hv, hvD, hE⟩

private theorem liftedTrial_plateau {K L : Set ℂ} {u : ℂ → ℝ} {f g : ℂ → ℂ}
    (hL : L ⊆ unitDisk) (hK : f '' L = K)
    (hf : BijOn f unitDisk unitDisk) (hg : MapsTo g unitDisk unitDisk)
    (hgf : LeftInvOn g f unitDisk) (hfs : ContDiffOn ℝ 1 f unitDisk)
    (hgs : ContinuousOn g unitDisk) (hfd : ∀ z ∈ unitDisk, HasDerivAt f (deriv f z) z)
    (hu : Plateau K u) : Plateau L (liftedTrial f u) := by
  obtain ⟨hm, hs, _⟩ := liftedTrial_properties hf hg hgf hfs hgs hfd hu.smooth hu.inside
  refine ⟨hm, hs, ?_⟩
  intro z hz
  have hfk : f z ∈ K := hK ▸ mem_image_of_mem f hz
  have hcont : ContinuousAt f z := (hfs.continuousOn z (hL hz)).continuousAt
    (Metric.isOpen_ball.mem_nhds (hL hz))
  have hw := hcont.eventually (hu.onK (f z) hfk)
  filter_upwards [hw, Metric.isOpen_ball.mem_nhds (hL hz)] with w hw hD
  simpa only [liftedTrial, if_pos (show w ∈ unitDisk from hD)] using hw

private theorem gradientLp_sub_of_support {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) (hs : HasCompactSupport (f - g)) :
    gradientLp (f - g) (hf.sub hg) hs = gradientLp f hf hfs - gradientLp g hg hgs := by
  have he : (f - g) = fun x => 1 * f x + (-1) * g x := by funext x; simp [sub_eq_add_neg]
  have hc : ContDiff ℝ 1 (fun x => 1 * f x + (-1) * g x) := he ▸ hf.sub hg
  have hcs : HasCompactSupport (fun x => 1 * f x + (-1) * g x) := he ▸ hs
  have hm := gradientLp_combo hf hg hfs hgs 1 (-1) hc hcs
  simpa only [← he, one_smul, neg_one_smul, sub_eq_add_neg] using hm

private theorem gradient_dist_eq_energy_sub {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    dist (gradientLp f hf hfs) (gradientLp g hg hgs) ^ 2 = ∫ z, ‖fderiv ℝ (f - g) z‖ ^ 2 := by
  rw [dist_eq_norm, ← gradientLp_sub_of_support hf hg hfs hgs (hfs.sub hgs),
    gradientLp_norm_sq]

private theorem ae_pullback_disk {f g : ℂ → ℂ}
    (hf : MapsTo f unitDisk unitDisk) (hgf : LeftInvOn g f unitDisk)
    (hgs : DifferentiableOn ℝ g unitDisk) {P : ℂ → Prop}
    (hP : ∀ᵐ z ∂(volume : Measure ℂ), P z) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∈ unitDisk → P (f z) := by
  let N : Set ℂ := {z | ¬ P z} ∩ unitDisk
  have hn : (volume : Measure ℂ) N = 0 := measure_mono_null inter_subset_left (ae_iff.mp hP)
  have hgn : (volume : Measure ℂ) (g '' N) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      (hgs.mono inter_subset_right) hn
  apply ae_iff.mpr
  refine measure_mono_null ?_ hgn
  intro z hz
  by_cases hzD : z ∈ unitDisk
  · exact ⟨f z, ⟨fun h => hz (fun _ => h), hf hzD⟩, hgf hzD⟩
  · exact (hz (fun hh => (hzD hh).elim)).elim

private theorem DirichletLimit.conformal_transport {K L : Set ℂ} (p : DirichletLimit K)
    (hL : IsCompact L) (hLD : L ⊆ unitDisk) (hKL : cap K = cap L)
    {f g : ℂ → ℂ} (hK : f '' L = K)
    (hf : BijOn f unitDisk unitDisk) (hg : MapsTo g unitDisk unitDisk)
    (hgf : LeftInvOn g f unitDisk) (hfs : ContDiffOn ℝ 1 f unitDisk)
    (hgs : ContDiffOn ℝ 1 g unitDisk) (hfd : ∀ z ∈ unitDisk, HasDerivAt f (deriv f z) z) :
    ∃ q : DirichletLimit L, ∀ᵐ z ∂(volume : Measure ℂ), z ∈ unitDisk → q.value z = p.value (f z) := by
  let u : ℕ → ℂ → ℝ := fun n => liftedTrial f (p.trial n)
  have hU (n) : Plateau L (u n) :=
    liftedTrial_plateau hLD hK hf hg hgf hfs hgs.continuousOn hfd (p.plateau n)
  have hb (n z) : u n z ∈ Icc 0 1 := by
    by_cases hz : z ∈ unitDisk
    · simpa only [u, liftedTrial, if_pos hz] using p.range_trial n (f z)
    · simp [u, liftedTrial, hz]
  let G : ℕ → GradientSpace := p.trialGradient
  let G' : ℕ → GradientSpace := fun n => gradientLp (u n) (hU n).smooth
    (compact_support_in_disk (hU n).inside)
  have hdist (m n : ℕ) : dist (G' m) (G' n) = dist (G m) (G n) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [gradient_dist_eq_energy_sub, gradient_dist_eq_energy_sub]
    have hin : tsupport (p.trial m - p.trial n) ⊆ unitDisk :=
      (tsupport_sub _ _).trans (union_subset (p.plateau m).inside (p.plateau n).inside)
    have h := (liftedTrial_properties hf hg hgf hfs hgs.continuousOn hfd
      (u := p.trial m - p.trial n) ((p.plateau m).smooth.sub (p.plateau n).smooth) hin).2.2
    simpa only [liftedTrial_sub, G', G, u] using h
  have hC : CauchySeq G' := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp p.grad_limit.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => hdist m n ▸ hN m hm n hn⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨w, hw⟩ := exists_function_limit hU hv
  have hcl : v ∈ closure (plateauGradients L) := isClosed_closure.mem_of_tendsto hv
    (Eventually.of_forall fun n => subset_closure ⟨u n, hU n, rfl⟩)
  have hE (n : ℕ) : ‖G' n‖ ^ 2 = ‖G n‖ ^ 2 := by
    simp only [G', G, gradientLp_norm_sq]
    exact (liftedTrial_properties hf hg hgf hfs hgs.continuousOn hfd
      (p.plateau n).smooth (p.plateau n).inside).2.2
  have hV : ‖v‖ ^ 2 = cap L := by
    rw [← hKL, ← p.energy]
    exact tendsto_nhds_unique (hv.norm.pow 2) ((p.grad_limit.norm.pow 2).congr' (Eventually.of_forall fun n => (hE n).symm))
  have hm : ∀ x ∈ closure (plateauGradients L), ‖v‖ ≤ ‖x‖ := by
    obtain ⟨v₀, hv₀, hm⟩ := exists_min_gradient hL hLD
    have hE₀ := min_gradient_sq_eq_cap hL hLD hv₀ hm
    have he : ‖v‖ = ‖v₀‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hV.trans hE₀.symm)
    exact fun x hx => he ▸ hm x hx
  refine ⟨⟨w, v, u, hU, hb, hw, hv, hcl, hm, hV⟩, ?_⟩
  obtain ⟨s, hs, hlim⟩ := tendsto_ae_subseq_of_Tendsto_lp_two
    (fun n => show p.trialValue n =ᵐ[(volume : Measure ℂ)] p.trial n from
      MemLp.coeFn_toLp _) p.value_limit
  obtain ⟨t, ht, hlim'⟩ := tendsto_ae_subseq_of_Tendsto_lp_two
    (f := fun n => u (s n))
    (fun n => show functionLp (u (s n)) (hU (s n)).smooth.continuous
      (compact_support_in_disk (hU (s n)).inside) =ᵐ[(volume : Measure ℂ)] u (s n) from
      MemLp.coeFn_toLp _) (hw.comp hs.tendsto_atTop)
  have htrans := ae_pullback_disk hf.mapsTo hgf (hgs.differentiableOn one_ne_zero) hlim
  filter_upwards [htrans, hlim'] with z hz hq hzD
  have hh := (hz hzD).comp ht.tendsto_atTop
  exact tendsto_nhds_unique hq (by simpa only [u, liftedTrial, if_pos hzD, Function.comp_def] using hh)


private def simplex : Set ℂ :=
  {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

private theorem simplex_compact : IsCompact simplex := by
  have hc : IsClosed simplex :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hc ?_
  rintro z ⟨h₁, h₂, h₃⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have he : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have h := norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
  rw [← he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂] at h
  linarith

private theorem simplex_volume_pos : 0 < (volume : Measure ℂ) simplex := by
  let S : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}
  have ho : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  have he : S.Nonempty := ⟨⟨1 / 3, 1 / 3⟩, by change (0 : ℝ) < 1 / 3 ∧ 0 < 1 / 3 ∧ 1 / 3 + 1 / 3 < 1; norm_num⟩
  exact (ho.measure_pos volume he).trans_le (measure_mono fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)

private noncomputable def triangleLinear (a b c : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight (b - a) + Complex.imCLM.smulRight (c - a)

private noncomputable def triangleAffine (a b c z : ℂ) : ℂ := a + triangleLinear a b c z

private theorem triangleAffine_apply (a b c z : ℂ) :
    triangleAffine a b c z = (1 - z.re - z.im) • a + z.re • b + z.im • c := by
  simp only [triangleAffine, triangleLinear, add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]
  module

private theorem triangleAffine_image (a b c : ℂ) :
    triangleAffine a b c '' simplex = convexHull ℝ ({a, b, c} : Set ℂ) := by
  ext z
  constructor
  · rintro ⟨w, ⟨h₁, h₂, h₃⟩, rfl⟩
    refine hull_three_mem.2 ⟨1 - w.re - w.im, w.re, w.im, by linarith, h₁, h₂, by ring, ?_⟩
    exact (triangleAffine_apply a b c w).symm
  · intro hz
    rcases hull_three_mem.mp hz with ⟨r, s, t, hr, hs, ht, h, h'⟩
    refine ⟨⟨s, t⟩, ⟨hs, ht, by linarith⟩, ?_⟩
    rw [triangleAffine_apply]
    change (1 - s - t) • a + s • b + t • c = z
    rw [show 1 - s - t = r by linarith]
    exact h'

private theorem triangleLinear_det (a b c : ℂ) :
    (triangleLinear a b c).det = (b - a).re * (c - a).im - (b - a).im * (c - a).re := by
  change (triangleLinear a b c).toLinearMap.det = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, triangleLinear, mul_comm]

private theorem triangleLinear_det_zero_iff (a b c : ℂ) :
    (triangleLinear a b c).det = 0 ↔ Collinear ℝ ({a, b, c} : Set ℂ) := by
  rw [triangleLinear_det, collinear_iff_of_mem (k := ℝ) (show a ∈ ({a, b, c} : Set ℂ) by simp)]
  let u := b - a
  let v := c - a
  change u.re * v.im - u.im * v.re = 0 ↔ _
  constructor
  · intro h
    by_cases hU : u = 0
    · have ha : b = a := sub_eq_zero.mp hU
      refine ⟨v, fun p hp => ?_⟩
      simp only [ha, mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [v, vadd_eq_add]⟩
    have hv : ∃ r : ℝ, v = r • u := by
      by_cases hx : u.re = 0
      · have hy : u.im ≠ 0 := fun hh => hU (Complex.ext (by simpa using hx) (by simpa using hh))
        have hV : v.re = 0 := by
          rw [hx, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
          exact h.resolve_left hy
        refine ⟨v.im / u.im, Complex.ext ?_ ?_⟩
        · simp [hx, hV]
        · simpa only [Complex.smul_im, smul_eq_mul] using (div_mul_cancel₀ v.im hy).symm
      · refine ⟨v.re / u.re, Complex.ext ?_ ?_⟩
        · simpa only [Complex.smul_re, smul_eq_mul] using (div_mul_cancel₀ v.re hx).symm
        · rw [Complex.smul_im, smul_eq_mul]
          field_simp [hx]
          linarith [h]
    obtain ⟨r, hr⟩ := hv
    refine ⟨u, fun p hp => ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [u, vadd_eq_add]⟩
    · refine ⟨r, ?_⟩
      rw [eq_vadd_iff_vsub_eq, vsub_eq_sub]
      exact hr
  · rintro ⟨w, hw⟩
    obtain ⟨s, hs⟩ := hw b (by simp)
    obtain ⟨t, ht⟩ := hw c (by simp)
    have hu : u = s • w := by simpa only [u, ← vsub_eq_sub, ← eq_vadd_iff_vsub_eq] using hs
    have hv : v = t • w := by simpa only [v, ← vsub_eq_sub, ← eq_vadd_iff_vsub_eq] using ht
    rw [hu, hv]
    simp [Complex.smul_re, Complex.smul_im]
    ring

private theorem area_simplex_formula {a b c : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) :
    hypArea (hypTriangle a b c) = ∫ z in simplex,
      |(triangleLinear a b c).det| * kleinDensity (triangleAffine a b c z) := by
  let L := triangleLinear a b c
  let A := triangleAffine a b c
  have hA : Continuous A := continuous_const.add L.continuous
  have his : MeasurableSet simplex := simplex_compact.measurableSet
  have hK : IsCompact (convexHull ℝ ({a, b, c} : Set ℂ)) := by
    rw [← triangleAffine_image]
    exact simplex_compact.image hA
  have hD : convexHull ℝ ({a, b, c} : Set ℂ) ⊆ Metric.ball 0 1 := fun x hx =>
    by simpa [Metric.mem_ball] using kleinHull_in_disk ha hb hc hx
  unfold hypTriangle
  rw [hypArea_eq_klein_integral hK hD, ← triangleAffine_image]
  by_cases hn : L.det = 0
  · have hi : A '' simplex = (fun z : ℂ => a + z) '' (L '' simplex) := by
      simp only [image_image]
      rfl
    have hz : volume (A '' simplex) = 0 := by
      rw [hi, show (fun z : ℂ => a + z) '' (L '' simplex) =
          (fun z : ℂ => z + -a) ⁻¹' (L '' simplex) by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          simpa [add_comm a x, add_assoc] using hx
        · intro hz
          exact ⟨z + -a, hz, by abel⟩,
        measure_preimage_add_right (volume : Measure ℂ) (-a) (L '' simplex),
        Measure.addHaar_image_continuousLinearMap]
      have he : L.toLinearMap.det = 0 := hn
      simp only [he, abs_zero, ENNReal.ofReal_zero, zero_mul]
    rw [setIntegral_measure_zero _ hz]
    change 0 = ∫ z in simplex, |L.det| * kleinDensity (A z)
    simp [hn]
  · let E := L.toLinearMap.equivOfDetNeZero hn
    have hm : Function.Injective A := fun x y h => E.injective (add_left_cancel h)
    exact integral_image_eq_integral_abs_det_fderiv_smul volume his
      (fun z _ => (L.hasFDerivAt (x := z)).const_add a |>.hasFDerivWithinAt) hm.injOn kleinDensity

private theorem triangleLinear_det_param_continuous :
    Continuous (fun p : ℂ × ℂ × ℂ => (triangleLinear p.1 p.2.1 p.2.2).det) := by
  simp only [triangleLinear_det]
  fun_prop

private def vertexDisk : Set (ℂ × ℂ × ℂ) :=
  Metric.ball 0 1 ×ˢ Metric.ball 0 1 ×ˢ Metric.ball 0 1

private theorem simplex_image_norm_le {a b c : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (hc : ‖c‖ ≤ r)
    {z : ℂ} (hz : z ∈ simplex) : ‖triangleAffine a b c z‖ ≤ r := by
  have hf : 0 ≤ 1 - z.re - z.im := by linarith [hz.2.2]
  have hr : 0 ≤ z.re := hz.1
  have hi : 0 ≤ z.im := hz.2.1
  rw [triangleAffine_apply]
  calc
    _ ≤ ‖(1 - z.re - z.im) • a‖ + ‖z.re • b‖ + ‖z.im • c‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (1 - z.re - z.im) * r + z.re * r + z.im * r := by
      simp only [norm_smul, Real.norm_of_nonneg hf, Real.norm_of_nonneg hr,
        Real.norm_of_nonneg hi]
      gcongr
    _ = _ := by ring

private noncomputable def boundedKleinDensity (R : ℝ) (z : ℂ) : ℝ :=
  (Real.sqrt (max (1 - R ^ 2) (1 - ‖z‖ ^ 2)))⁻¹ ^ 3

private theorem boundedKleinDensity_continuous {R : ℝ} (hR : 0 ≤ R) (hR' : R < 1) :
    Continuous (boundedKleinDensity R) := by
  have h : Continuous (fun z : ℂ => Real.sqrt (max (1 - R ^ 2) (1 - ‖z‖ ^ 2))) := by fun_prop
  exact (h.inv₀ (fun z => (Real.sqrt_pos.2 ((by nlinarith : 0 < 1 - R ^ 2).trans_le
    (le_max_left _ _))).ne')).pow 3

private theorem boundedKleinDensity_eq {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    boundedKleinDensity R z = kleinDensity z := by
  unfold boundedKleinDensity kleinDensity
  rw [max_eq_right (by nlinarith [(sq_le_sq₀ (norm_nonneg z) hR).mpr hz])]

private theorem continuousOn_area_triangles :
    ContinuousOn (fun p : ℂ × ℂ × ℂ => hypArea (hypTriangle p.1 p.2.1 p.2.2)) vertexDisk := by
  intro p hp
  have hpn : ‖p.1‖ < 1 ∧ ‖p.2.1‖ < 1 ∧ ‖p.2.2‖ < 1 := by
    simpa [vertexDisk, Metric.mem_ball] using hp
  obtain ⟨R, hR, hR₁⟩ := exists_between (max_lt hpn.1 (max_lt hpn.2.1 hpn.2.2))
  have hR₀ : 0 ≤ R := (norm_nonneg p.1).trans ((max_lt_iff.mp hR).1.le)
  let B : Set (ℂ × ℂ × ℂ) := Metric.ball 0 R ×ˢ Metric.ball 0 R ×ˢ Metric.ball 0 R
  have hBo : IsOpen B := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hpB : p ∈ B := by simpa [B, Metric.mem_ball, max_lt_iff] using hR
  let A := fun q : ℂ × ℂ × ℂ => hypArea (hypTriangle q.1 q.2.1 q.2.2)
  let F := fun q : (ℂ × ℂ × ℂ) × ℂ =>
    |(triangleLinear q.1.1 q.1.2.1 q.1.2.2).det| *
      boundedKleinDensity R (triangleAffine q.1.1 q.1.2.1 q.1.2.2 q.2)
  let G := fun q : ℂ × ℂ × ℂ => ∫ z in simplex, F (q,z)
  have hAff : Continuous (fun q : (ℂ × ℂ × ℂ) × ℂ => triangleAffine q.1.1 q.1.2.1 q.1.2.2 q.2) := by
    simp_rw [triangleAffine_apply]
    fun_prop
  have hF : Continuous F := (triangleLinear_det_param_continuous.comp continuous_fst).abs.mul
    ((boundedKleinDensity_continuous hR₀ hR₁).comp hAff)
  have hG : Continuous G := continuous_parametric_integral_of_continuous hF simplex_compact
  have he (q : ℂ × ℂ × ℂ) (hq : q ∈ B) : A q = G q := by
    have hn : ‖q.1‖ < R ∧ ‖q.2.1‖ < R ∧ ‖q.2.2‖ < R := by simpa [B, Metric.mem_ball] using hq
    change hypArea (hypTriangle q.1 q.2.1 q.2.2) = _
    rw [area_simplex_formula (hn.1.trans hR₁) (hn.2.1.trans hR₁) (hn.2.2.trans hR₁)]
    apply setIntegral_congr_fun simplex_compact.measurableSet
    intro z hz
    have hb := simplex_image_norm_le hn.1.le hn.2.1.le hn.2.2.le hz
    simp only [F, boundedKleinDensity_eq hR₀ hb]
  change ContinuousWithinAt A vertexDisk p
  rw [ContinuousWithinAt, he p hpB]
  apply hG.continuousWithinAt.tendsto.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hBo.mem_nhds hpB)] with q hq
  exact (he q hq).symm

private theorem kleinDensity_ge_one {z : ℂ} (hz : ‖z‖ < 1) : 1 ≤ kleinDensity z := by
  have hq : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hs : 0 < Real.sqrt (1 - ‖z‖ ^ 2) := Real.sqrt_pos.2 hq
  have hb : Real.sqrt (1 - ‖z‖ ^ 2) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (sub_le_self (1 : ℝ) (sq_nonneg ‖z‖))
  unfold kleinDensity
  exact one_le_pow₀ ((one_le_inv₀ hs).2 hb)

private theorem hypArea_triangle_pos {a b c : ℂ} (h : IsTriangle a b c) :
    0 < hypArea (hypTriangle a b c) := by
  obtain ⟨ha, hb, hc, hnc⟩ := h
  let D := |(triangleLinear a b c).det|
  have hD : 0 < D := abs_pos.2 (fun hn => hnc ((triangleLinear_det_zero_iff a b c).1 hn))
  rw [area_simplex_formula ha hb hc]
  have haff : Continuous (triangleAffine a b c) := continuous_const.add (triangleLinear a b c).continuous
  have hnorm (z : ℂ) (hz : z ∈ simplex) : ‖triangleAffine a b c z‖ < 1 :=
    kleinHull_in_disk ha hb hc (triangleAffine_image _ _ _ ▸ mem_image_of_mem _ hz)
  have hi : IntegrableOn (fun z => D * kleinDensity (triangleAffine a b c z)) simplex :=
    (continuousOn_const.mul (kleinDensity_continuousOn.comp haff.continuousOn
      (fun z hz => by simpa [Metric.mem_ball] using hnorm z hz))).integrableOn_compact simplex_compact
  have hl : (∫ _ : ℂ in simplex, D) ≤ ∫ z in simplex, D * kleinDensity (triangleAffine a b c z) := by
    apply setIntegral_mono_on (integrableOn_const simplex_compact.measure_ne_top) hi
      simplex_compact.measurableSet
    intro z hz
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (kleinDensity_ge_one (hnorm z hz)) hD.le
  apply lt_of_lt_of_le ?_ hl
  rw [setIntegral_const, smul_eq_mul, Measure.real]
  exact mul_pos (ENNReal.toReal_pos simplex_volume_pos.ne' simplex_compact.measure_ne_top) hD

private theorem triangle_of_area_pos {a b c : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1)
    (h : 0 < hypArea (hypTriangle a b c)) : IsTriangle a b c := by
  refine ⟨ha, hb, hc, fun hn => ?_⟩
  rw [area_simplex_formula ha hb hc, (triangleLinear_det_zero_iff a b c).2 hn] at h
  simpa using h


private noncomputable def fanPoint (c : ℂ) (x s : ℝ) : ℂ := c + s • ((x : ℂ) - c)

private theorem fanPoint_re (c : ℂ) (x s : ℝ) :
    (fanPoint c x s).re = c.re + s * (x - c.re) := by
  simp [fanPoint, Complex.smul_re]

private theorem fanPoint_im (c : ℂ) (x s : ℝ) :
    (fanPoint c x s).im = c.im * (1 - s) := by
  simp [fanPoint, Complex.smul_im]
  ring

private theorem fanPoint_injOn (c : ℂ) (hc : 0 < c.im) :
    InjOn (fun z : ℂ => fanPoint c z.re z.im) {z | 0 < z.im} := by
  intro z hz w hw he
  have h := congrArg Complex.im he
  rw [fanPoint_im, fanPoint_im] at h
  have hi : z.im = w.im := by nlinarith [mul_left_cancel₀ hc.ne' h]
  have h := congrArg Complex.re he
  rw [fanPoint_re, fanPoint_re, hi, add_left_cancel_iff] at h
  have hj := mul_left_cancel₀ (show w.im ≠ 0 from (show 0 < w.im from hw).ne') h
  exact Complex.ext (by linarith only [hj]) hi

private noncomputable def leftWeight (r x : ℝ) : ℝ := (r - x) / (2 * r)

private noncomputable def rightWeight (r x : ℝ) : ℝ := (r + x) / (2 * r)

private theorem weights_sum {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    leftWeight r x + rightWeight r x = 1 := by
  unfold leftWeight rightWeight
  field_simp
  ring

private theorem weighted_base {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    leftWeight r x * -r + rightWeight r x * r = x := by
  unfold leftWeight rightWeight
  field_simp
  ring

private noncomputable def tiltedScale (c : ℂ) (t m x : ℝ) : ℝ :=
  (c.im + t * (c.re - m)) / (c.im - t * (x - c.re))

private theorem tiltedScale_eq_one_add {c : ℂ} {t m x : ℝ}
    (h : c.im - t * (x - c.re) ≠ 0) :
    tiltedScale c t m x = 1 + t * (x - m) / (c.im - t * (x - c.re)) := by
  unfold tiltedScale
  field_simp
  ring

private theorem weights_tiltedScale_inv {r : ℝ} (hr : 0 < r) (c : ℂ) (t m x : ℝ)
    (hn : c.im + t * (c.re - m) ≠ 0) :
    leftWeight r x / tiltedScale c t m (-r) + rightWeight r x / tiltedScale c t m r =
      (tiltedScale c t m x)⁻¹ := by
  simp only [tiltedScale, inv_div, div_eq_mul_inv, mul_inv_rev, inv_inv]
  have he := weights_sum hr.ne' x
  have hb := weighted_base hr.ne' x
  calc
    _ = ((leftWeight r x + rightWeight r x) * (c.im + t * c.re) -
        t * (leftWeight r x * -r + rightWeight r x * r)) * (c.im + t * (c.re - m))⁻¹ := by ring
    _ = _ := by rw [he, hb]; ring

private noncomputable def fanLeft (r : ℝ) (c : ℂ) (t m : ℝ) : ℂ :=
  fanPoint c (-r) (tiltedScale c t m (-r))

private noncomputable def fanRight (r : ℝ) (c : ℂ) (t m : ℝ) : ℂ :=
  fanPoint c r (tiltedScale c t m r)

private theorem weighted_tilted_fan {r : ℝ} (hr : 0 < r) (c : ℂ) (t m x s : ℝ)
    (hl : tiltedScale c t m (-r) ≠ 0) (hq : tiltedScale c t m r ≠ 0) :
    let a := s * (leftWeight r x / tiltedScale c t m (-r))
    let b := s * (rightWeight r x / tiltedScale c t m r)
    a • fanLeft r c t m + b • fanRight r c t m + (1 - a - b) • c = fanPoint c x s := by
  dsimp [fanLeft, fanRight, fanPoint]
  let A := tiltedScale c t m (-r)
  let B := tiltedScale c t m r
  change
    (s * (leftWeight r x / A)) • (c + A • ((↑(-r) : ℂ) - c)) +
      (s * (rightWeight r x / B)) • (c + B • ((r : ℂ) - c)) +
      (1 - s * (leftWeight r x / A) - s * (rightWeight r x / B)) • c =
      c + s • ((x : ℂ) - c)
  rw [show (↑(-r) : ℂ) - c = (-r) • (1 : ℂ) - c by simp [Complex.real_smul],
    show (r : ℂ) - c = r • (1 : ℂ) - c by simp [Complex.real_smul],
    show (x : ℂ) - c = x • (1 : ℂ) - c by simp [Complex.real_smul]]
  rw [smul_add, smul_add, smul_smul, smul_smul]
  have hA : (s * (leftWeight r x / A)) * A = s * leftWeight r x := by
    rw [mul_assoc, div_mul_cancel₀ _ hl]
  have hB : (s * (rightWeight r x / B)) * B = s * rightWeight r x := by
    rw [mul_assoc, div_mul_cancel₀ _ hq]
  rw [hA, hB]
  have hW := weights_sum hr.ne' x
  have hx := weighted_base hr.ne' x
  calc
    _ = c + (s * (leftWeight r x * -r + rightWeight r x * r)) • (1 : ℂ) -
        (s * (leftWeight r x + rightWeight r x)) • c := by module
    _ = _ := by
      rw [hW, hx, mul_one, smul_sub, smul_smul]
      abel

private theorem mem_tilted_hull_iff {r : ℝ} (hr : 0 < r) (c : ℂ) (t m : ℝ)
    (hN : 0 < c.im + t * (c.re - m)) (hD : ∀ x ∈ Icc (-r) r, 0 < c.im - t * (x - c.re))
    {z : ℂ} :
    z ∈ convexHull ℝ {fanLeft r c t m, fanRight r c t m, c} ↔
      ∃ x ∈ Icc (-r) r, ∃ s ∈ Icc 0 (tiltedScale c t m x), z = fanPoint c x s := by
  have hl : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hq : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hScale (x : ℝ) (hx : x ∈ Icc (-r) r) : 0 < tiltedScale c t m x := div_pos hN (hD _ hx)
  have hL := hScale _ hl
  have hR := hScale _ hq
  constructor
  · intro hz
    rcases hull_three_mem.mp hz with ⟨a, b, d, ha, hb, hd, hsum, hval⟩
    let s := a * tiltedScale c t m (-r) + b * tiltedScale c t m r
    have hs : 0 ≤ s := by dsimp [s]; positivity
    by_cases hs₀ : s = 0
    · have h₁ : a = 0 := by
        have hh : a * tiltedScale c t m (-r) = 0 := by
          dsimp [s] at hs₀
          linarith [mul_nonneg ha hL.le, mul_nonneg hb hR.le]
        exact (mul_eq_zero.mp hh).resolve_right hL.ne'
      have h₂ : b = 0 := by
        have hh : b * tiltedScale c t m r = 0 := by
          dsimp [s] at hs₀
          linarith [mul_nonneg ha hL.le, mul_nonneg hb hR.le]
        exact (mul_eq_zero.mp hh).resolve_right hR.ne'
      have h₃ : d = 1 := by linarith
      refine ⟨-r, hl, 0, ⟨le_rfl, (hScale _ hl).le⟩, ?_⟩
      simpa [fanPoint, h₁, h₂, h₃] using hval.symm
    have hs₁ : 0 < s := lt_of_le_of_ne hs (Ne.symm hs₀)
    let x := (a * tiltedScale c t m (-r) * -r + b * tiltedScale c t m r * r) / s
    have hx : x ∈ Icc (-r) r := by
      have ha' := mul_nonneg ha hL.le
      have hb' := mul_nonneg hb hR.le
      constructor
      · apply (le_div_iff₀ hs₁).mpr
        dsimp [s]
        nlinarith only [mul_nonneg hr.le hb']
      · apply (div_le_iff₀ hs₁).mpr
        dsimp [s]
        nlinarith only [mul_nonneg hr.le ha']
    have hxL : s * leftWeight r x = a * tiltedScale c t m (-r) := by
      have hsx : s * x = a * tiltedScale c t m (-r) * -r + b * tiltedScale c t m r * r := by
        dsimp [x]
        rw [mul_div_cancel₀ _ hs₀]
      unfold leftWeight
      rw [← mul_div_assoc]
      apply (div_eq_iff (by positivity : 2 * r ≠ 0)).mpr
      nlinarith only [hsx, show s = _ from rfl]
    have hxR : s * rightWeight r x = b * tiltedScale c t m r := by
      have hh := congrArg (s * ·) (weights_sum hr.ne' x)
      rw [mul_add, hxL, mul_one] at hh
      exact add_left_cancel (hh.trans (show s = _ from rfl))
    have ha' : s * (leftWeight r x / tiltedScale c t m (-r)) = a := by
      rw [← mul_div_assoc, hxL, mul_div_cancel_right₀ _ hL.ne']
    have hb' : s * (rightWeight r x / tiltedScale c t m r) = b := by
      rw [← mul_div_assoc, hxR, mul_div_cancel_right₀ _ hR.ne']
    have hss : s / tiltedScale c t m x = a + b := by
      rw [div_eq_mul_inv, ← weights_tiltedScale_inv hr c t m x hN.ne', mul_add, ha', hb']
    have hsb : s ≤ tiltedScale c t m x := by
      apply (div_le_one (hScale x hx)).mp
      rw [hss]
      linarith
    refine ⟨x, hx, s, ⟨hs, hsb⟩, ?_⟩
    have hh := weighted_tilted_fan hr c t m x s hL.ne' hR.ne'
    dsimp only at hh
    rw [ha', hb', show 1 - a - b = d by linarith] at hh
    exact hval.symm.trans hh
  · rintro ⟨x, hx, s, hs, rfl⟩
    let a := s * (leftWeight r x / tiltedScale c t m (-r))
    let b := s * (rightWeight r x / tiltedScale c t m r)
    have hA : 0 ≤ a := by
      unfold a leftWeight
      exact mul_nonneg hs.1 (div_nonneg (div_nonneg (sub_nonneg.mpr hx.2) (by positivity)) hL.le)
    have hB : 0 ≤ b := by
      unfold b rightWeight
      exact mul_nonneg hs.1 (div_nonneg (div_nonneg (by linarith [hx.1]) (by positivity)) hR.le)
    have hss : a + b = s / tiltedScale c t m x := by
      dsimp [a, b]
      rw [← mul_add, weights_tiltedScale_inv hr c t m x hN.ne', div_eq_mul_inv]
    have hsum : a + b ≤ 1 := hss ▸ (div_le_one (hScale _ hx)).mpr hs.2
    refine hull_three_mem.2 ⟨a, b, 1 - a - b, hA, hB, by linarith, by ring, ?_⟩
    exact weighted_tilted_fan hr c t m x s hL.ne' hR.ne'


section

open scoped Interval

private noncomputable def fanMap (c z : ℂ) : ℂ := fanPoint c z.re z.im

private noncomputable def fanDerivative (c z : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight ((z.im : ℝ) • (1 : ℂ)) +
    Complex.imCLM.smulRight ((z.re : ℂ) - c)

private theorem fanMap_deriv (c z : ℂ) : HasFDerivAt (fanMap c) (fanDerivative c z) z := by
  have hR := ((Complex.ofRealCLM.hasFDerivAt).comp z
    (Complex.reCLM.hasFDerivAt (x := z))).sub_const c
  have hd := ((Complex.imCLM.hasFDerivAt (x := z)).smul hR).const_add c
  change HasFDerivAt (fanMap c) _ z at hd
  convert hd using 1
  ext w
  simp only [fanDerivative, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Complex.imCLM_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply]
  have he : (w.re : ℂ) = w.re • (1 : ℂ) := by simp [Complex.real_smul]
  rw [he]
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.ofRealCLM_apply]
  module

private theorem fanDerivative_det (c z : ℂ) : (fanDerivative c z).det = -(c.im * z.im) := by
  rw [realDet_formula]
  simp [fanDerivative, Complex.smul_re, Complex.smul_im]
  ring

private def fanDomain (r : ℝ) (c : ℂ) (t m : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc (-r) r ∧ z.im ∈ Ioc 0 (tiltedScale c t m z.re)}

private theorem fanDomain_measurable (r : ℝ) (c : ℂ) (t m : ℝ) :
    MeasurableSet (fanDomain r c t m) := by
  have h : Measurable (fun z : ℂ => tiltedScale c t m z.re) := by
    unfold tiltedScale
    fun_prop
  exact (Complex.continuous_re.measurable measurableSet_Icc).inter
    ((Complex.continuous_im.measurable measurableSet_Ioi).inter
      (measurableSet_le Complex.continuous_im.measurable h))

private theorem fanDomain_image {r : ℝ} (hr : 0 < r) (c : ℂ) (t m : ℝ)
    (hN : 0 < c.im + t * (c.re - m)) (hD : ∀ x ∈ Icc (-r) r, 0 < c.im - t * (x - c.re)) :
    insert c (fanMap c '' fanDomain r c t m) =
      convexHull ℝ {fanLeft r c t m, fanRight r c t m, c} := by
  ext z
  rw [mem_tilted_hull_iff hr c t m hN hD, mem_insert_iff]
  constructor
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · have h : (-r : ℝ) ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
      refine ⟨-r, h, 0, ⟨le_rfl, (div_pos hN (hD _ h)).le⟩, ?_⟩
      simp [fanPoint]
    · exact ⟨w.re, hw.1, w.im, ⟨hw.2.1.le, hw.2.2⟩, rfl⟩
  · rintro ⟨x, hx, s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.1 with h | h
    · left
      simp [fanPoint, ← h]
    · right
      exact ⟨⟨x, s⟩, ⟨hx, h, hs.2⟩, rfl⟩

private theorem hypArea_tilted_fan {r : ℝ} (hr : 0 < r) {c : ℂ}
    (hc₀ : 0 < c.im) (t m : ℝ) (hN : 0 < c.im + t * (c.re - m))
    (hD : ∀ x ∈ Icc (-r) r, 0 < c.im - t * (x - c.re))
    (hL : ‖fanLeft r c t m‖ < 1) (hR : ‖fanRight r c t m‖ < 1) (hc : ‖c‖ < 1) :
    hypArea (hypTriangle (fanLeft r c t m) (fanRight r c t m) c) =
      ∫ x in Icc (-r) r, ∫ s in (0 : ℝ)..tiltedScale c t m x,
        c.im * s * kleinDensity (fanPoint c x s) := by
  let D := fanDomain r c t m
  let H : Set ℂ := convexHull ℝ {fanLeft r c t m, fanRight r c t m, c}
  let q : ℂ → ℝ := fun z => c.im * z.im * kleinDensity (fanMap c z)
  have hDm : MeasurableSet D := fanDomain_measurable ..
  have hi : InjOn (fanMap c) D := (fanPoint_injOn c hc₀).mono fun _ hz => hz.2.1
  have hder (z : ℂ) (hz : z ∈ D) : HasFDerivWithinAt (fanMap c) (fanDerivative c z) D z :=
    (fanMap_deriv c z).hasFDerivWithinAt
  have hK : IsCompact H := by
    rw [show H = convexHull ℝ {fanLeft r c t m, fanRight r c t m, c} from rfl, ← triangleAffine_image]
    exact simplex_compact.image (continuous_const.add (triangleLinear _ _ _).continuous)
  have hH : H ⊆ Metric.ball 0 1 := fun z hz =>
    by simpa [Metric.mem_ball] using kleinHull_in_disk hL hR hc hz
  have hE : insert c (fanMap c '' D) = H := fanDomain_image hr c t m hN hD
  have hsub : fanMap c '' D ⊆ H := fun z hz => hE ▸ mem_insert_of_mem _ hz
  have hInt : IntegrableOn kleinDensity (fanMap c '' D) :=
    (kleinDensity_continuousOn.mono hH).integrableOn_compact hK |>.mono_set hsub
  have hcoef (z : ℂ) (hz : z ∈ D) : |(fanDerivative c z).det| • kleinDensity (fanMap c z) = q z := by
    rw [fanDerivative_det, abs_neg, abs_of_nonneg (mul_nonneg hc₀.le hz.2.1.le), smul_eq_mul]
  have hIi : IntegrableOn q D := by
    have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hDm hder hi kleinDensity).mp hInt
    apply h.congr
    filter_upwards [ae_restrict_mem hDm] with z hz using hcoef z hz
  unfold hypTriangle
  have hset : H =ᵐ[(volume : Measure ℂ)] fanMap c '' D := by
    rw [← hE, ae_eq_set]
    refine ⟨measure_mono_null ?_ (measure_singleton c), ?_⟩
    · intro z hz
      exact (mem_insert_iff.mp hz.1).resolve_right hz.2
    · simpa only [sdiff_eq_empty.mpr (subset_insert _ _), measure_empty]
  rw [hypArea_eq_klein_integral hK hH, setIntegral_congr_set hset,
    integral_image_eq_integral_abs_det_fderiv_smul volume hDm hder hi,
    setIntegral_congr_fun hDm hcoef, ← integral_indicator hDm]
  let E := Complex.measurableEquivRealProd.symm
  have hE' (x y : ℝ) : E (x, y) = (x : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [E, Complex.measurableEquivRealProd, Complex.mul_re, Complex.mul_im]
  let F : ℝ × ℝ → ℝ := fun v => (D.indicator q) (E v)
  have hI : Integrable F ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have h := hIi.integrable_indicator hDm
    rw [← Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp h.aestronglyMeasurable).mpr h
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp E.measurableEmbedding (D.indicator q)]
  change (∫ v, F v) = _
  rw [Measure.volume_eq_prod, integral_prod F hI, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ Icc (-r) r
  · have htp : 0 < tiltedScale c t m x := div_pos hN (hD x hx)
    rw [indicator_of_mem hx, intervalIntegral.integral_of_le htp.le, ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    have he : E (x, y) ∈ D ↔ y ∈ Ioc 0 (tiltedScale c t m x) := by
      change ((E (x, y)).re ∈ Icc (-r) r ∧ (E (x, y)).im ∈ Ioc 0 (tiltedScale c t m (E (x, y)).re)) ↔ _
      rw [hE']
      simp [Complex.mul_re, Complex.mul_im, hx]
    by_cases hy : y ∈ Ioc 0 (tiltedScale c t m x)
    · change D.indicator q (E (x, y)) = _
      rw [indicator_of_mem (he.mpr hy), indicator_of_mem hy]
      simp only [q, fanMap, hE',
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, sub_zero, add_zero, zero_add]
    · simp only [F, indicator_of_notMem (fun hh => hy (he.mp hh)), indicator_of_notMem hy]
  · rw [indicator_of_notMem hx]
    have he (y : ℝ) : E (x,y) ∉ D := fun hh => hx (by simpa [hE', Complex.mul_re] using hh.1)
    simp [F, he]

end

private theorem norm_comp_conj (A : ℂ →L[ℝ] ℝ) :
    ‖A.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)‖ = ‖A‖ := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have h (T : ℂ →L[ℝ] ℝ) : ‖T.comp C‖ ≤ ‖T‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro z
    simpa [C] using T.le_opNorm (C z)
  have he : (A.comp C).comp C = A := by
    ext z
    simp [C]
  have hh := h (A.comp C)
  rw [he] at hh
  exact le_antisymm (h A) hh

private theorem conj_disk (z : ℂ) : conj z ∈ Metric.ball 0 1 ↔ z ∈ Metric.ball 0 1 := by
  simp [Metric.mem_ball]

private theorem cap_conj_le {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ Metric.ball 0 1) :
    cap (conj '' K) ≤ cap K := by
  let C := Complex.conjCLE
  have hL : MapsTo conj unitDisk unitDisk := fun z hz => (conj_disk z).2 hz
  have hI : LeftInvOn conj conj unitDisk := fun z _ => by simp
  have hB : BijOn conj unitDisk unitDisk :=
    ⟨hL, C.injective.injOn, fun z hz => ⟨conj z, hL hz, hI hz⟩⟩
  have hJ : energyJacobian (conj : ℂ → ℂ) unitDisk := by
    intro z hz A
    have hD : (C : ℂ →L[ℝ] ℂ).det = -1 := by
      change ((Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap).det = -1
      simpa using Complex.det_conjAe
    rw [show fderiv ℝ (conj : ℂ → ℂ) z = C.toContinuousLinearMap from
      C.toContinuousLinearMap.hasFDerivAt.fderiv, norm_comp_conj, hD]
    simp
  exact cap_conformal_inverse_le hB hL hI hI C.contDiff.contDiffOn
    C.continuous.continuousOn hJ hK hD

private theorem cap_conj {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ Metric.ball 0 1) :
    cap (conj '' K) = cap K := by
  apply le_antisymm (cap_conj_le hK hD)
  have hKC : IsCompact ((conj : ℂ → ℂ) '' K) := hK.image Complex.conjCLE.continuous
  have h := cap_conj_le hKC (image_subset_iff.2 (fun z hz => (conj_disk z).mpr (hD hz)))
  rwa [image_image, show (fun z : ℂ => conj (conj z)) = id by funext z; simp, image_id] at h

private theorem area_conj {K : Set ℂ} (hK : MeasurableSet K) :
    hypArea (conj '' K) = hypArea K := by
  let C : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have hD : C.det = -1 := by
    change ((Complex.conjCLE : ℂ →L[ℝ] ℂ).toLinearMap).det = -1
    simpa using Complex.det_conjAe
  let Q : ℂ → ℝ := fun z => 4 / (1 - ‖z‖ ^ 2) ^ 2
  change (∫ z in C '' K, Q z) = ∫ z in K, Q z
  rw [integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ) hK
    (f' := fun _ => C) (fun z _ => (C.hasFDerivAt (x := z)).hasFDerivWithinAt)
    Complex.conjLIE.injective.injOn]
  simp [hD, Q, C]

private theorem hypTriangle_conj (a b c : ℂ) :
    (conj : ℂ → ℂ) '' hypTriangle a b c = hypTriangle (conj a) (conj b) (conj c) := by
  have hT : (conj : ℂ → ℂ) '' convexHull ℝ ({a, b, c} : Set ℂ) =
      convexHull ℝ {conj a, conj b, conj c} := by
    let L : ℂ →ₗ[ℝ] ℂ := Complex.conjCLE.toLinearMap
    rw [show (conj : ℂ → ℂ) = L from rfl, L.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton]
  simp only [hypTriangle, ← hT, Set.image_image]
  apply Set.EqOn.image_eq
  intro z _
  simp [kleinToPoincare]

private structure DiskIso where
  map : ℂ → ℂ
  in_disk : ∀ z, ‖z‖ < 1 → ‖map z‖ < 1
  area : ∀ a b c, ‖a‖ < 1 → ‖b‖ < 1 → ‖c‖ < 1 →
    hypArea (hypTriangle (map a) (map b) (map c)) = hypArea (hypTriangle a b c)
  cap_eq : ∀ a b c, ‖a‖ < 1 → ‖b‖ < 1 → ‖c‖ < 1 →
    cap (hypTriangle (map a) (map b) (map c)) = cap (hypTriangle a b c)
  delta_eq : ∀ a b, ‖a‖ < 1 → ‖b‖ < 1 →
    delta (kleinToPoincare (map a)) (kleinToPoincare (map b)) =
      delta (kleinToPoincare a) (kleinToPoincare b)

private noncomputable def DiskIso.comp (f g : DiskIso) : DiskIso where
  map := f.map ∘ g.map
  in_disk z hz := f.in_disk _ (g.in_disk z hz)
  area a b c ha hb hc := (f.area _ _ _ (g.in_disk a ha) (g.in_disk b hb) (g.in_disk c hc)).trans
    (g.area a b c ha hb hc)
  cap_eq a b c ha hb hc := (f.cap_eq _ _ _ (g.in_disk a ha) (g.in_disk b hb) (g.in_disk c hc)).trans
    (g.cap_eq a b c ha hb hc)
  delta_eq a b ha hb := (f.delta_eq _ _ (g.in_disk a ha) (g.in_disk b hb)).trans (g.delta_eq a b ha hb)

private noncomputable def DiskIso.translate (a : ℂ) (ha : ‖a‖ < 1) : DiskIso where
  map := kleinMove a
  in_disk _ := kleinMove_in_disk ha
  area p q s hp hq hs := by
    rw [← diskMove_image_hypTriangle ha hp hq hs]
    exact hypArea_diskMove ha (hypTriangle_compact p q s).measurableSet (hypTriangle_in_disk hp hq hs)
  cap_eq p q s hp hq hs := by
    rw [← diskMove_image_hypTriangle ha hp hq hs]
    exact cap_diskMove ha (hypTriangle_compact p q s) (hypTriangle_in_disk hp hq hs)
  delta_eq p q hp hq := by
    rw [kleinMove_poincare ha hp, kleinMove_poincare ha hq]
    exact delta_diskMove ha (kleinToPoincare_in_disk hp) (kleinToPoincare_in_disk hq)

private noncomputable def DiskIso.rotate (a : ℂ) (ha : ‖a‖ = 1) : DiskIso where
  map := fun z => a * z
  in_disk z hz := by simpa [ha] using hz
  area p q s hp hq hs := by
    rw [← rotate_hypTriangle ha]
    exact area_rotate ha (hypTriangle_compact p q s).measurableSet
  cap_eq p q s hp hq hs := by
    rw [← rotate_hypTriangle ha]
    exact cap_rotate ha (hypTriangle_compact p q s) (hypTriangle_in_disk hp hq hs)
  delta_eq p q hp hq := by
    rw [kleinToPoincare_rotate ha, kleinToPoincare_rotate ha]
    exact delta_rotate ha _ _

private noncomputable def DiskIso.reflect : DiskIso where
  map := conj
  in_disk z hz := by simpa using hz
  area p q s hp hq hs := by
    rw [← hypTriangle_conj]
    exact area_conj (hypTriangle_compact p q s).measurableSet
  cap_eq p q s hp hq hs := by
    rw [← hypTriangle_conj]
    exact cap_conj (hypTriangle_compact p q s) (hypTriangle_in_disk hp hq hs)
  delta_eq p q hp hq := by
    have h (z : ℂ) : kleinToPoincare (conj z) = conj (kleinToPoincare z) := by simp [kleinToPoincare]
    rw [h, h]
    simp [delta, ← map_sub]

private theorem DiskIso.isTriangle (f : DiskIso) {a b c : ℂ} (h : IsTriangle a b c) :
    IsTriangle (f.map a) (f.map b) (f.map c) := by
  obtain ⟨ha, hb, hc, hn⟩ := h
  apply triangle_of_area_pos (f.in_disk _ ha) (f.in_disk _ hb) (f.in_disk _ hc)
  rw [f.area _ _ _ ha hb hc]
  exact hypArea_triangle_pos ⟨ha, hb, hc, hn⟩

private theorem DiskIso.isEquilateral_iff (f : DiskIso) {a b c : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) :
    IsEquilateral (f.map a) (f.map b) (f.map c) ↔ IsEquilateral a b c := by
  unfold IsEquilateral
  rw [f.delta_eq _ _ ha hb, f.delta_eq _ _ hb hc, f.delta_eq _ _ hc ha]

private theorem kleinMove_to_zero {a : ℂ} (ha : ‖a‖ < 1) :
    kleinMove (kleinToPoincare a) a = 0 := by
  have hp := kleinToPoincare_in_disk ha
  have h := klein_move_commutes hp hp
  rw [klein_inverse_left ha, show diskMove (kleinToPoincare a) (kleinToPoincare a) = 0 by simp [diskMove]] at h
  simpa [poincareToKlein] using h.symm

private theorem DiskIso.exists_normalized_vertex (a : ℂ) (ha : ‖a‖ < 1) :
    ∃ f : DiskIso, f.map a = 0 :=
  ⟨DiskIso.translate (kleinToPoincare a) (kleinToPoincare_in_disk ha), kleinMove_to_zero ha⟩

private theorem exists_pair_rotation {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : a ≠ b) :
    ∃ q : ℂ, ‖q‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      q * kleinMove (kleinToPoincare a) b = (r : ℂ) := by
  let p := kleinToPoincare a
  have hp := kleinToPoincare_in_disk ha
  let b' := kleinMove p b
  have hb' : b' ≠ 0 := by
    intro h
    have he : kleinMove p a = kleinMove p b := (kleinMove_to_zero ha).trans h.symm
    have hz := congrArg (kleinMove (-p)) he
    rw [kleinMove_inverse hp ha, kleinMove_inverse hp hb] at hz
    exact hab hz
  let r := ‖b'‖
  let q : ℂ := (r : ℂ) / b'
  have hr : 0 < r := norm_pos_iff.mpr hb'
  refine ⟨q, ?_, r, hr, kleinMove_in_disk hp hb, div_mul_cancel₀ _ hb'⟩
  simp [q, r, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, norm_ne_zero_iff.mpr hb']

private theorem DiskIso.exists_normalized_pair {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : a ≠ b) :
    ∃ f : DiskIso, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ f.map a = 0 ∧ f.map b = (r : ℂ) := by
  obtain ⟨q, hq, r, hr, hr', hb'⟩ := exists_pair_rotation ha hb hab
  refine ⟨(DiskIso.rotate q hq).comp (DiskIso.translate _ (kleinToPoincare_in_disk ha)), r, hr, hr', ?_, hb'⟩
  change q * kleinMove (kleinToPoincare a) a = 0
  rw [kleinMove_to_zero ha, mul_zero]


private theorem local_klein_base {a b x : ℝ} (hx₁ : a < x) (hx₂ : x < b) (c : ℂ)
    (hc : c.im ≠ 0) :
    ∀ᶠ z : ℂ in 𝓝 (x : ℂ),
      z ∈ convexHull ℝ {((a : ℝ) : ℂ), ((b : ℝ) : ℂ), c} ↔ 0 ≤ z.im / c.im := by
  let s : ℂ → ℝ := fun z => z.im / c.im
  let L : ℂ → ℝ := fun z => (b * (1 - s z) + c.re * s z - z.re) / (b - a)
  let R : ℂ → ℝ := fun z => (z.re - a * (1 - s z) - c.re * s z) / (b - a)
  have hb : 0 < b - a := sub_pos.mpr (hx₁.trans hx₂)
  have hsC : Continuous s := Complex.continuous_im.div_const _
  have hLC : Continuous L := by dsimp [L]; fun_prop
  have hRC : Continuous R := by dsimp [R]; fun_prop
  have hL : 0 < L (x : ℂ) := by
    have h : 0 < (b - x) / (b - a) := div_pos (sub_pos.mpr hx₂) hb
    simpa [L, s] using h
  have hR : 0 < R (x : ℂ) := by
    have h : 0 < (x - a) / (b - a) := div_pos (sub_pos.mpr hx₁) hb
    simpa [R, s] using h
  filter_upwards [hLC.continuousAt (Ioi_mem_nhds hL), hRC.continuousAt (Ioi_mem_nhds hR)]
    with z hzL hzR
  have hZ : (0 : ℝ) < L z := hzL
  have hZ' : (0 : ℝ) < R z := hzR
  constructor
  · intro hz
    rcases hull_three_mem.mp hz with ⟨u, v, w, _, _, hw, _, he⟩
    have h := congrArg Complex.im he
    simp only [Complex.add_im, Complex.smul_im, Complex.ofReal_im, smul_zero, mul_zero, zero_add, smul_eq_mul] at h
    rw [← h, mul_div_cancel_right₀ _ hc]
    exact hw
  · intro hz
    refine hull_three_mem.2 ⟨L z, R z, s z, hZ.le, hZ'.le, hz, ?_, ?_⟩
    · unfold L R
      field_simp [hb.ne']
      ring
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
        unfold L R
        field_simp [hb.ne']
        ring
      · simp only [Complex.add_im, Complex.smul_im, Complex.ofReal_im, smul_zero, mul_zero, zero_add, smul_eq_mul, s]
        exact div_mul_cancel₀ _ hc

private theorem poincareToKlein_contDiff {n : ℕ∞} : ContDiff ℝ n poincareToKlein := by
  have hh := contDiff_normSq_complex (n := n)
  have h : ContDiff ℝ n (fun z : ℂ => (1 + Complex.normSq z)⁻¹) :=
    (contDiff_const.add hh).inv (fun z => by
      change 1 + Complex.normSq z ≠ 0
      rw [Complex.normSq_eq_norm_sq]
      positivity)
  rw [show poincareToKlein = fun z => (2 * (1 + Complex.normSq z)⁻¹) • z from
    funext poincareToKlein_smul]
  exact (contDiff_const.mul h).smul contDiff_id

private theorem poincareToKlein_im (z : ℂ) :
    (poincareToKlein z).im = (2 * (1 + ‖z‖ ^ 2)⁻¹) * z.im := by
  rw [poincareToKlein_smul, Complex.smul_im, Complex.normSq_eq_norm_sq, smul_eq_mul]

private theorem kleinToPoincare_real (x : ℝ) :
    kleinToPoincare (x : ℂ) = ((x / (1 + Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) := by
  simp only [kleinToPoincare, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_div]

private theorem local_poincare_base {a b x : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hx₁ : a < x) (hx₂ : x < b) (c : ℂ) (hc : ‖c‖ < 1) (hci : c.im ≠ 0) :
    ∃ y : ℝ, kleinToPoincare (x : ℂ) = (y : ℂ) ∧ ∃ r > 0,
      ∀ z ∈ Metric.ball (y : ℂ) r, z ∈ unitDisk ∧
        (z ∈ hypTriangle (a : ℂ) (b : ℂ) c ↔ 0 ≤ z.im / c.im) := by
  let y := x / (1 + Real.sqrt (1 - x ^ 2))
  refine ⟨y, kleinToPoincare_real x, ?_⟩
  have hx : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨lt_trans (abs_lt.mp ha).1 hx₁, lt_trans hx₂ (abs_lt.mp hb).2⟩
  have hy : ‖(y : ℂ)‖ < 1 := (kleinToPoincare_real x) ▸ kleinToPoincare_in_disk hx
  have hI : poincareToKlein (y : ℂ) = x := by
    rw [← kleinToPoincare_real x]
    exact klein_inverse_left hx
  have hC := (poincareToKlein_contDiff (n := 1)).continuous.continuousAt (x := (y : ℂ))
  have hE := (show Tendsto poincareToKlein (𝓝 (y : ℂ)) (𝓝 (x : ℂ)) by
    rw [← hI]; exact hC).eventually (local_klein_base hx₁ hx₂ c hci)
  have hDom : (y : ℂ) ∈ unitDisk := by simpa [unitDisk, Metric.mem_ball] using hy
  have hloc : ∀ᶠ z in 𝓝 (y : ℂ), z ∈ unitDisk ∧
      (z ∈ hypTriangle (a : ℂ) (b : ℂ) c ↔ 0 ≤ z.im / c.im) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hDom, hE] with z hz hd
    have hz₁ : ‖z‖ < 1 := by simpa [unitDisk, Metric.mem_ball] using hz
    have hE' : z ∈ hypTriangle (a : ℂ) (b : ℂ) c ↔
        poincareToKlein z ∈ convexHull ℝ {((a : ℝ) : ℂ), ((b : ℝ) : ℂ), c} := by
      constructor
      · rintro ⟨w, hw, rfl⟩
        have ha' : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using ha
        have hb' : ‖(b : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hb
        rw [klein_inverse_left (kleinHull_in_disk ha' hb' hc hw)]
        exact hw
      · intro h
        exact ⟨poincareToKlein z, h, klein_inverse_right hz₁⟩
    refine ⟨hz, hE'.trans (hd.trans ?_)⟩
    rw [poincareToKlein_im, mul_div_assoc]
    have hp : 0 < 2 * (1 + ‖z‖ ^ 2)⁻¹ := by positivity
    exact mul_nonneg_iff_of_pos_left hp
  exact Metric.nhds_basis_ball.eventually_iff.mp hloc

private theorem DirichletLimit.straight_side_extension {a b x : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (hx₁ : a < x) (hx₂ : x < b) {c : ℂ} (hc : ‖c‖ < 1) (hci : c.im ≠ 0)
    (p : DirichletLimit (hypTriangle (a : ℂ) (b : ℂ) c)) {U : ℂ → ℝ}
    (hU : HarmonicOnNhd U (exterior (hypTriangle (a : ℂ) (b : ℂ) c)))
    (hu : U =ᵐ[(volume : Measure ℂ)] p.value) :
    ∃ r > 0, ∃ V : ℂ → ℝ,
      HarmonicOnNhd V (Metric.ball (kleinToPoincare (x : ℂ)) r) ∧
      (∀ z ∈ Metric.ball (kleinToPoincare (x : ℂ)) r,
        z ∈ exterior (hypTriangle (a : ℂ) (b : ℂ) c) → V z = U z) ∧
      ∀ z ∈ Metric.ball (kleinToPoincare (x : ℂ)) r, z.im = 0 → V z = 1 := by
  let K := hypTriangle (a : ℂ) (b : ℂ) c
  obtain ⟨y, hy, r, hr, h⟩ := local_poincare_base ha hb hx₁ hx₂ c hc hci
  have hK : IsClosed K := (hypTriangle_compact _ _ _).isClosed
  let σ : ℝ := if 0 < c.im then -1 else 1
  have hσ : σ = 1 ∨ σ = -1 := by unfold σ; split <;> simp
  have he (z : ℂ) : 0 < σ * z.im ↔ ¬ 0 ≤ z.im / c.im := by
    unfold σ
    by_cases h : 0 < c.im
    · rw [if_pos h, neg_one_mul, neg_pos, not_le, div_lt_iff₀ h, zero_mul]
    · have h' : c.im < 0 := lt_of_le_of_ne (le_of_not_gt h) hci
      rw [if_neg h, one_mul, not_le, div_lt_iff_of_neg h', zero_mul]
  have hn (z : ℂ) (hz : z ∈ Metric.ball (y : ℂ) r) (hf : σ * z.im ≤ 0) : z ∈ K :=
    (h z hz).2.mpr (by by_contra hd; exact (not_lt_of_ge hf) ((he z).mpr hd))
  have hp (z : ℂ) (hz : z ∈ Metric.ball (y : ℂ) r) (hf : 0 < σ * z.im) : z ∈ exterior K :=
    ⟨(h z hz).1, fun hk => ((he z).mp hf) ((h z hz).2.mp hk)⟩
  have hFlat : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Metric.ball (y : ℂ) r →
      σ * z.im ≤ 0 → p.value z = 1 := by
    filter_upwards [p.value_ae] with z hz h₁ h₂
    exact hz.2.1 (hn z h₁ h₂)
  obtain ⟨V, hV, hs, hf⟩ := p.odd_extension hK hU hu hσ hp
    (fun z hz hq hzE => hzE.2 (hn z hz hq)) hFlat
  rw [hy]
  exact ⟨r, hr, V, hV, fun z hz hzE => hs z hz ((he z).mpr
    (fun h' => hzE.2 ((h z hz).2.mpr h'))), hf⟩


private theorem DirichletLimit.harmonic_transport_image {K : Set ℂ} (p : DirichletLimit K)
    (hK : IsCompact K) (hD : K ⊆ unitDisk) (f : DiskAut) {U : ℂ → ℝ}
    (hU : HarmonicOnNhd U (exterior K)) (ha : U =ᵐ[(volume : Measure ℂ)] p.value) :
    ∃ q : DirichletLimit (f.forward '' K), ∃ V : ℂ → ℝ,
      HarmonicOnNhd V (exterior (f.forward '' K)) ∧
      V =ᵐ[(volume : Measure ℂ)] q.value ∧
      EqOn V (U ∘ f.backward) (exterior (f.forward '' K)) := by
  let L := f.forward '' K
  have hL : IsCompact L := hK.image_of_continuousOn (f.contDiffOn.continuousOn.mono hD)
  have hLD : L ⊆ unitDisk := image_subset_iff.2 (f.forward_disk.comp hD)
  obtain ⟨q, hq⟩ := p.conformal_transport hL hLD (f.cap_eq hK hD).symm
    (f.image_backward hD) f.symm.bij f.forward_disk f.right_inv f.symm.contDiffOn f.contDiffOn
    (fun z hz => (f.backward_analytic z hz).differentiableAt.hasDerivAt)
  obtain ⟨V, hV, hv⟩ := q.harmonic_representative hL.isClosed
  have hback : MapsTo f.backward (exterior L) (exterior K) := by
    intro z hz
    exact ⟨f.backward_disk hz.1, fun hk => hz.2 ⟨f.backward z, hk, f.right_inv hz.1⟩⟩
  have hha := ae_pullback_disk f.backward_disk f.right_inv
    (f.contDiffOn.differentiableOn one_ne_zero) ha
  have hq' : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ exterior L → V z = (U ∘ f.backward) z := by
    filter_upwards [hv, hq, hha] with z hz h₁ h₂ hz'
    exact (hz.trans (h₁ hz'.1)).trans (h₂ hz'.1).symm
  refine ⟨q, V, hV, hv, ?_⟩
  apply eqOn_of_continuousOn_of_ae_eq (Metric.isOpen_ball.sdiff hL.isClosed)
    hV.contDiffOn.continuousOn (hU.contDiffOn.continuousOn.comp
      (f.symm.contDiffOn.continuousOn.mono sdiff_subset) hback) hq'


private theorem triangle_swap_second_third (a b c : ℂ) :
    hypTriangle a b c = hypTriangle a c b := by
  unfold hypTriangle
  congr 2
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

private theorem triangle_swap_first_second (a b c : ℂ) :
    hypTriangle a b c = hypTriangle b a c := by
  unfold hypTriangle
  congr 2
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

private theorem triangle_vertex_ne {a b c : ℂ} (h : IsTriangle a b c) : a ≠ b := by
  intro hab
  subst b
  apply h.2.2.2
  convert collinear_pair ℝ a c using 1
  ext z
  simp

private theorem cap_nonneg (K : Set ℂ) : 0 ≤ cap K := by
  unfold cap
  apply Real.sInf_nonneg
  rintro _ ⟨u, _, _, _, _, rfl⟩
  exact integral_nonneg fun z => sq_nonneg _

private theorem monotone_on_radial_klein :
    MonotoneOn (fun r : ℝ => 2 * r / (1 + r ^ 2)) (Icc 0 1) := by
  intro x hx y hy h
  have hx' : 0 ≤ x := hx.1
  have hy' : 0 ≤ y := hy.1
  have h₁ : x * y ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) hy', hy.2]
  apply (div_le_div_iff₀ (by positivity : 0 < 1 + x ^ 2) (by positivity : 0 < 1 + y ^ 2)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₁)]

private theorem poincareToKlein_real (x : ℝ) :
    poincareToKlein (x : ℂ) = ((2 * x / (1 + x ^ 2) : ℝ) : ℂ) := by
  simp [poincareToKlein, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_div, Complex.ofReal_mul]

private theorem triangle_contains_radial_segment {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (c : ℂ) :
    ∀ x ∈ Icc (0 : ℝ) (r / (1 + Real.sqrt (1 - r ^ 2))), (x : ℂ) ∈ hypTriangle 0 (r : ℂ) c := by
  intro x hx
  let s := r / (1 + Real.sqrt (1 - r ^ 2))
  have hs₀ : 0 ≤ s := div_nonneg hr (by positivity)
  have hs₁ : s < 1 := by
    have h := kleinToPoincare_in_disk (z := (r : ℂ))
      (by simpa only [norm_realCast hr] using hr₁)
    rwa [kleinToPoincare_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₀] at h
  have hxs : x ≤ s := hx.2
  have hxn : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hxs.trans_lt hs₁
  have he : 2 * s / (1 + s ^ 2) = r := by
    have h := klein_inverse_left (z := (r : ℂ))
      (by simpa only [norm_realCast hr] using hr₁)
    rw [kleinToPoincare_real, poincareToKlein_real] at h
    exact Complex.ofReal_injective h
  have hxx : 0 ≤ 2 * x / (1 + x ^ 2) ∧ 2 * x / (1 + x ^ 2) ≤ r := by
    refine ⟨div_nonneg (mul_nonneg (by norm_num) hx.1) (by positivity), ?_⟩
    rw [← he]
    exact monotone_on_radial_klein ⟨hx.1, hxs.trans hs₁.le⟩ ⟨hs₀, hs₁.le⟩ hxs
  refine ⟨poincareToKlein (x : ℂ), ?_, klein_inverse_right hxn⟩
  rw [poincareToKlein_real]
  by_cases hh : r = 0
  · have ht : 2 * x / (1 + x ^ 2) = 0 := le_antisymm (hh ▸ hxx.2) hxx.1
    rw [ht, Complex.ofReal_zero]
    exact subset_convexHull ℝ _ (by simp)
  let t := (2 * x / (1 + x ^ 2)) / r
  have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm hh)
  have ht : 0 ≤ t := div_nonneg hxx.1 hr
  have ht₁ : t ≤ 1 := (div_le_one hr').mpr hxx.2
  refine hull_three_mem.2 ⟨1 - t, t, 0, sub_nonneg.mpr ht₁, ht, le_rfl, by ring, ?_⟩
  have ht₀ : t * r = 2 * x / (1 + x ^ 2) := div_mul_cancel₀ _ hh
  simpa only [smul_zero, zero_smul, zero_add, add_zero, Complex.real_smul, ← Complex.ofReal_mul,
    ht₀]

private theorem capacity_radial_vertex_bound {M : ℝ} (hM : 0 ≤ M)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) {c : ℂ} (hc : ‖c‖ < 1)
    (hcap : cap (hypTriangle 0 (r : ℂ) c) ≤ M) :
    r ≤ 2 * (1 - Real.exp (-2 * M)) / (1 + (1 - Real.exp (-2 * M)) ^ 2) := by
  let s := r / (1 + Real.sqrt (1 - r ^ 2))
  let u := 1 - Real.exp (-2 * M)
  have hs₀ : 0 ≤ s := div_nonneg hr (by positivity)
  have hs₁ : s < 1 := by
    have h := kleinToPoincare_in_disk (z := (r : ℂ))
      (by simpa only [norm_realCast hr] using hr₁)
    rwa [kleinToPoincare_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₀] at h
  have hrn : ‖(r : ℂ)‖ < 1 := by simpa only [norm_realCast hr] using hr₁
  have hL : -(Real.log (1 - s)) / 2 ≤ M :=
    (segment_capacity_lower (hypTriangle_compact _ _ _)
      (hypTriangle_in_disk (by simp) hrn hc) hs₀ hs₁ (triangle_contains_radial_segment hr hr₁ c)).trans hcap
  have haux : -2 * M ≤ Real.log (1 - s) := by linarith
  have hT := Real.exp_le_exp.mpr haux
  rw [Real.exp_log (sub_pos.mpr hs₁)] at hT
  have hU : s ≤ u := by dsimp [u]; linarith
  have hu₁ : u < 1 := by dsimp [u]; linarith [Real.exp_pos (-2 * M)]
  have hu₀ : 0 ≤ u := hs₀.trans hU
  have he : 2 * s / (1 + s ^ 2) = r := by
    have h := klein_inverse_left hrn
    rw [kleinToPoincare_real, poincareToKlein_real] at h
    exact Complex.ofReal_injective h
  rw [← he]
  exact monotone_on_radial_klein ⟨hs₀, hs₁.le⟩ ⟨hu₀, hu₁.le⟩ hU

private theorem capacity_vertex_bound {M : ℝ} (hM : 0 ≤ M)
    {b c : ℂ} (hb : ‖b‖ < 1) (hc : ‖c‖ < 1)
    (hcap : cap (hypTriangle 0 b c) ≤ M) :
    ‖b‖ ≤ 2 * (1 - Real.exp (-2 * M)) / (1 + (1 - Real.exp (-2 * M)) ^ 2) := by
  by_cases h : b = 0
  · rw [h, norm_zero]
    have hexp : Real.exp (-2 * M) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hexp)) (by positivity)
  let s : ℂ := (‖b‖ : ℂ) / b
  have hn : ‖s‖ = 1 := by
    rw [show s = (‖b‖ : ℂ) / b from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h)]
  have hC := (DiskIso.rotate s hn).cap_eq 0 b c (by simp) hb hc
  change cap (hypTriangle (s * 0) (s * b) (s * c)) = _ at hC
  rw [mul_zero, show s * b = (‖b‖ : ℂ) from div_mul_cancel₀ _ h] at hC
  exact capacity_radial_vertex_bound hM (norm_nonneg b) hb (by simpa [hn] using hc) (hC.trans_le hcap)

private theorem radial_vertex_bound_lt_one {M : ℝ} (hM : 0 ≤ M) :
    2 * (1 - Real.exp (-2 * M)) / (1 + (1 - Real.exp (-2 * M)) ^ 2) < 1 := by
  have h := poincareToKlein_in_disk (z := ((1 - Real.exp (-2 * M) : ℝ) : ℂ))
  have he : Real.exp (-2 * M) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have he₀ := Real.exp_pos (-2 * M)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he), norm_poincareToKlein] at h
  exact h (by linarith)

private def nondegenerateTriples : Set (ℂ × ℂ × ℂ) :=
  {p | IsTriangle p.1 p.2.1 p.2.2}

private noncomputable def capacityOfTriple (p : ℂ × ℂ × ℂ) : ℝ :=
  cap (hypTriangle p.1 p.2.1 p.2.2)

private noncomputable def areaOfTriple (p : ℂ × ℂ × ℂ) : ℝ :=
  hypArea (hypTriangle p.1 p.2.1 p.2.2)

private theorem capacity_fixed_area_minimum
    (hLower : LowerSemicontinuousOn capacityOfTriple nondegenerateTriples)
    {a b c : ℂ} (h : IsTriangle a b c) :
    ∃ a₀ b₀ c₀ : ℂ, IsTriangle a₀ b₀ c₀ ∧
      hypArea (hypTriangle a₀ b₀ c₀) = hypArea (hypTriangle a b c) ∧
      ∀ x y z : ℂ, IsTriangle x y z →
        hypArea (hypTriangle x y z) = hypArea (hypTriangle a b c) →
        cap (hypTriangle a₀ b₀ c₀) ≤ cap (hypTriangle x y z) := by
  let A := hypArea (hypTriangle a b c)
  let M := cap (hypTriangle a b c)
  let R := 2 * (1 - Real.exp (-2 * M)) / (1 + (1 - Real.exp (-2 * M)) ^ 2)
  let C : Set (ℂ × ℂ × ℂ) := ({0} : Set ℂ) ×ˢ Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R
  let E := C ∩ areaOfTriple ⁻¹' {A}
  have hA : 0 < A := hypArea_triangle_pos h
  have hM : 0 ≤ M := cap_nonneg _
  have hR : R < 1 := radial_vertex_bound_lt_one hM
  have hcpt : IsCompact C := isCompact_singleton.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hCD : C ⊆ vertexDisk := by
    rintro p ⟨hp₀, hp₁, hp₂⟩
    refine ⟨?_, Metric.closedBall_subset_ball hR hp₁, Metric.closedBall_subset_ball hR hp₂⟩
    simp [mem_singleton_iff.mp hp₀]
  have hEc : IsClosed E := (continuousOn_area_triangles.mono hCD).preimage_isClosed_of_isClosed
    hcpt.isClosed isClosed_singleton
  have hE : IsCompact E := hcpt.of_isClosed_subset hEc inter_subset_left
  have hES : E ⊆ nondegenerateTriples := by
    intro p hp
    have hd := hCD hp.1
    have ha : areaOfTriple p = A := hp.2
    have hpos : 0 < areaOfTriple p := by rwa [ha]
    exact triangle_of_area_pos (by simpa [Metric.mem_ball] using hd.1)
      (by simpa [Metric.mem_ball] using hd.2.1) (by simpa [Metric.mem_ball] using hd.2.2) hpos
  have hmove {x y z : ℂ} (ht : IsTriangle x y z) (ha : hypArea (hypTriangle x y z) = A)
      (hcap : cap (hypTriangle x y z) ≤ M) :
      ∃ p ∈ E, capacityOfTriple p = cap (hypTriangle x y z) := by
    obtain ⟨f, hf⟩ := DiskIso.exists_normalized_vertex x ht.1
    let p : ℂ × ℂ × ℂ := (f.map x, f.map y, f.map z)
    have hp : IsTriangle p.1 p.2.1 p.2.2 := f.isTriangle ht
    have hcap_eq : capacityOfTriple p = cap (hypTriangle x y z) := f.cap_eq x y z ht.1 ht.2.1 ht.2.2.1
    have harea : areaOfTriple p = A := (f.area x y z ht.1 ht.2.1 ht.2.2.1).trans ha
    refine ⟨p, ⟨⟨hf, ?_, ?_⟩, harea⟩, hcap_eq⟩
    · have he : cap (hypTriangle 0 p.2.1 p.2.2) ≤ M := hf ▸ (hcap_eq.trans_le hcap)
      have hk := capacity_vertex_bound hM hp.2.1 hp.2.2.1 he
      simpa only [Metric.mem_closedBall, dist_zero_right] using hk
    · have he : cap (hypTriangle 0 p.2.2 p.2.1) ≤ M := by
        rw [triangle_swap_second_third 0 p.2.2 p.2.1]
        exact hf ▸ (hcap_eq.trans_le hcap)
      have hk := capacity_vertex_bound hM hp.2.2.1 hp.2.1 he
      simpa only [Metric.mem_closedBall, dist_zero_right] using hk
  obtain ⟨p₀, hp₀, hex⟩ := hmove h rfl le_rfl
  obtain ⟨p, hp, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨p₀, hp₀⟩ hE (hLower.mono hES)
  refine ⟨p.1, p.2.1, p.2.2, hES hp, hp.2, ?_⟩
  intro x y z ht ha
  by_cases hc : cap (hypTriangle x y z) ≤ M
  · obtain ⟨q, hq, he⟩ := hmove ht ha hc
    exact (hmin hq).trans_eq he
  · exact ((hmin hp₀).trans_eq hex).trans (le_of_lt (lt_of_not_ge hc))


private theorem norm_outer_bound {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ unitDisk) :
    ∃ R : ℝ, 0 ≤ R ∧ R < 1 ∧ ∀ z ∈ K, ‖z‖ ≤ R := by
  rcases K.eq_empty_or_nonempty with h | h
  · subst K
    exact ⟨0, le_rfl, zero_lt_one, by simp⟩
  obtain ⟨z, hz, hm⟩ := hK.exists_isMaxOn h continuous_norm.continuousOn
  refine ⟨‖z‖, norm_nonneg _, ?_, fun w hw => hm hw⟩
  exact mem_unitDisk.mp (hD hz)

private theorem radial_klein_scaling {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    ∃ r ∈ Icc (0 : ℝ) 1, poincareToKlein (t • z) = r • poincareToKlein z := by
  let r := (t * (1 + ‖z‖ ^ 2)) / (1 + t ^ 2 * ‖z‖ ^ 2)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 1 + t ^ 2 * ‖z‖ ^ 2)).2
    have hz' : ‖z‖ ^ 2 ≤ 1 := by simpa only [one_pow] using
      (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).2 hz.le
    have h := mul_le_of_le_one_left (sq_nonneg ‖z‖) h₁
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr (h.trans hz'))]
  refine ⟨r, ⟨hr, hr₁⟩, ?_⟩
  rw [poincareToKlein_smul, poincareToKlein_smul, smul_smul, smul_smul,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg h₀, mul_pow]
  congr 1
  unfold r
  field_simp

private theorem hypTriangle_star_zero {a b c : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1)
    (h₀ : (0 : ℂ) ∈ convexHull ℝ {a, b, c}) {z : ℂ} (hz : z ∈ hypTriangle a b c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • z ∈ hypTriangle a b c := by
  have hzn : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hypTriangle_in_disk ha hb hc hz
  have htn : ‖t • z‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hzn
  obtain ⟨r, hr, he⟩ := radial_klein_scaling hzn ht.1 ht.2
  have hz' : poincareToKlein z ∈ convexHull ℝ {a, b, c} := by
    rcases hz with ⟨x, hx, rfl⟩
    rw [klein_inverse_left (kleinHull_in_disk ha hb hc hx)]
    exact hx
  refine ⟨poincareToKlein (t • z), ?_, klein_inverse_right htn⟩
  rw [he]
  have h := convex_convexHull ℝ ({a, b, c} : Set ℂ) h₀ hz'
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  simpa using h

private def rightExterior (K : Set ℂ) : Set ℂ := exterior K ∩ {z | 0 < z.re}

private theorem rightExterior_open {K : Set ℂ} (hK : IsClosed K) : IsOpen (rightExterior K) :=
  (Metric.isOpen_ball.sdiff hK).inter (isOpen_lt continuous_const Complex.continuous_re)

private theorem rightExterior_preconnected {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ unitDisk)
    (hstar : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K) :
    IsPreconnected (rightExterior K) := by
  obtain ⟨R₀, h₀, h₁, hR₀⟩ := norm_outer_bound hK hD
  let R := (R₀ + 1) / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hR' : R < 1 := by dsimp [R]; linarith
  have hRR : R₀ < R := by dsimp [R]; linarith
  let A : Set ℂ := {z | 0 < z.re}
  let B : Set ℂ := {z | ‖z‖ = R ∧ 0 < z.re}
  let f : ℂ → ℂ := fun z => (R / ‖z‖) • z
  have hAt (z : ℂ) (hz : z ∈ A) : 0 < ‖z‖ := (show 0 < z.re from hz).trans_le (Complex.re_le_norm _)
  have hRe (t : ℝ) (z : ℂ) : (t • z).re = t * z.re := by simp [Complex.smul_re, smul_eq_mul]
  have hAc : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re
    rw [Complex.add_re, hRe, hRe]
    change 0 < x.re at hx
    change 0 < y.re at hy
    rcases eq_or_lt_of_le ha with h | h
    · have hb' : b = 1 := by linarith
      rw [← h, hb', zero_mul, one_mul, zero_add]
      exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)
  have hB : IsPreconnected B := by
    have hC : ContinuousOn f A := (continuousOn_const.div continuous_norm.continuousOn
      (fun z hz => (hAt z hz).ne')).smul continuousOn_id
    have hImg : f '' A = B := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        have he := div_pos hR (hAt w hw)
        refine ⟨?_, ?_⟩
        · rw [show f w = (R / ‖w‖) • w from rfl, norm_smul, Real.norm_of_nonneg he.le, div_mul_cancel₀ _ (hAt w hw).ne']
        · change 0 < ((R / ‖w‖) • w).re
          rw [hRe]
          exact mul_pos he hw
      · intro hz
        refine ⟨z, hz.2, ?_⟩
        change (R / ‖z‖) • z = z
        rw [hz.1, div_self hR.ne', one_smul]
    rw [← hImg]
    exact hAc.isPreconnected.image _ hC
  have hBD : B ⊆ rightExterior K := by
    intro z hz
    exact ⟨⟨by simp only [Metric.mem_ball, dist_zero_right]; rw [hz.1]; exact hR',
      fun hk => hRR.not_ge (hz.1 ▸ hR₀ z hk)⟩, hz.2⟩
  have hRay (z : ℂ) (hz : z ∈ rightExterior K) :
      ∃ C ⊆ rightExterior K, IsPreconnected C ∧ z ∈ C ∧ (C ∩ B).Nonempty := by
    have hn : 0 < ‖z‖ := hAt z hz.2
    have hz₁ : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz.1.1
    let t := R / ‖z‖
    have ht : 0 < t := div_pos hR hn
    let I := Icc (min 1 t) (max 1 t)
    let P : ℝ → ℂ := fun a => a • z
    let C := P '' I
    have hI₀ : (1 : ℝ) ∈ I := ⟨min_le_left .., le_max_left ..⟩
    have hIt : t ∈ I := ⟨min_le_right .., le_max_right ..⟩
    have hPC : IsPreconnected C := isPreconnected_Icc.image _ (continuous_id.smul continuous_const).continuousOn
    have hscale : t * ‖z‖ = R := div_mul_cancel₀ _ hn.ne'
    refine ⟨C, ?_, hPC, ⟨1, hI₀, one_smul _ _⟩, ⟨t • z, ⟨t, hIt, rfl⟩, ?_⟩⟩
    · rintro w ⟨a, ha, rfl⟩
      have hasa : 0 < a := (lt_min zero_lt_one ht).trans_le ha.1
      have ha' : a * ‖z‖ < 1 := by
        have h := mul_le_mul_of_nonneg_right ha.2 hn.le
        rw [max_mul_of_nonneg _ _ hn.le, one_mul, hscale] at h
        exact h.trans_lt (max_lt hz₁ hR')
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simpa [Metric.mem_ball, P, norm_smul, Real.norm_of_nonneg hasa.le] using ha'
      · intro hh
        by_cases ha₁ : 1 ≤ a
        · have hInv : a⁻¹ ∈ Icc (0 : ℝ) 1 :=
            ⟨inv_nonneg.mpr hasa.le, (inv_le_one₀ hasa).mpr ha₁⟩
          have hh' := hstar _ hh a⁻¹ hInv
          change a⁻¹ • (a • z) ∈ K at hh'
          rw [smul_smul, inv_mul_cancel₀ hasa.ne', one_smul] at hh'
          exact hz.1.2 hh'
        · have ht₁ : t ≤ a := by
            have hh := min_le_iff.mp ha.1
            exact hh.resolve_left ha₁
          have hRa := (mul_le_mul_of_nonneg_right ht₁ hn.le)
          rw [hscale] at hRa
          have h := hR₀ _ hh
          simp only [P, norm_smul, Real.norm_of_nonneg hasa.le] at h
          linarith
      · change 0 < (a • z).re
        exact hRe a z ▸ mul_pos hasa hz.2
    · exact ⟨by rw [norm_smul, Real.norm_of_nonneg ht.le, hscale], by rw [hRe]; exact mul_pos ht hz.2⟩
  apply isPreconnected_of_forall (R : ℂ)
  intro z hz
  obtain ⟨C, hCD, hC, hzC, hi⟩ := hRay z hz
  refine ⟨C ∪ B, union_subset hCD hBD, Or.inr ?_, Or.inl hzC, hC.union' hi hB⟩
  simp [B, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, hR]


private theorem delta_symm (x y : ℂ) : delta x y = delta y x := by
  simp [delta, norm_sub_rev, mul_comm]

private theorem delta_zero (x : ℂ) : delta 0 x = ‖x‖ ^ 2 / (1 - ‖x‖ ^ 2) := by
  simp [delta]

private theorem delta_zero_norm_inj {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (he : delta 0 x = delta 0 y) : ‖x‖ = ‖y‖ := by
  rw [delta_zero, delta_zero] at he
  have h₁ : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h₂ : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have h := (div_eq_div_iff h₁.ne' h₂.ne').mp he
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [h]

private theorem norm_sub_real_sq (r : ℝ) (z : ℂ) :
    ‖((r : ℂ) - z)‖ ^ 2 = r ^ 2 + ‖z‖ ^ 2 - 2 * r * z.re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem equilateral_realPart {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) {z : ℂ}
    (hN : ‖z‖ = a) (h : delta (a : ℂ) z = delta 0 (a : ℂ)) :
    z.re = a * (1 + a ^ 2) / 2 := by
  have hab : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hp : 0 < 1 - a ^ 2 := by nlinarith
  rw [delta_zero, delta, norm_sub_real_sq, hN, hab] at h
  have h' := (div_eq_div_iff (mul_ne_zero hp.ne' hp.ne') hp.ne').mp h
  have h'' : a ^ 2 + a ^ 2 - 2 * a * z.re = a ^ 2 * (1 - a ^ 2) := by
    apply (mul_right_cancel₀ hp.ne')
    nlinarith only [h']
  apply (mul_left_cancel₀ (show (2 * a : ℝ) ≠ 0 by positivity))
  nlinarith only [h'']

private theorem complex_eq_or_conj_of_norm_re {x y : ℂ} (hn : ‖x‖ = ‖y‖) (hre : x.re = y.re) :
    x = y ∨ x = conj y := by
  have he := congrArg (fun t : ℝ => t ^ 2) hn
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, hre] at he
  have hh : (x.im - y.im) * (x.im + y.im) = 0 := by linarith only [he]
  rcases mul_eq_zero.mp hh with h | h
  · exact Or.inl (Complex.ext hre (sub_eq_zero.mp h))
  · exact Or.inr (Complex.ext (by simpa using hre) (by simp; linarith))

private theorem cap_equilateral_eq_of_side {a b c p q r : ℂ}
    (h₁ : IsTriangle a b c) (h₂ : IsTriangle p q r)
    (he₁ : IsEquilateral a b c) (he₂ : IsEquilateral p q r)
    (h : delta (kleinToPoincare a) (kleinToPoincare b) = delta (kleinToPoincare p) (kleinToPoincare q)) :
    cap (hypTriangle a b c) = cap (hypTriangle p q r) ∧
      hypArea (hypTriangle a b c) = hypArea (hypTriangle p q r) := by
  obtain ⟨f, s, hs₀, hs₁, hfa, hfb⟩ := DiskIso.exists_normalized_pair h₁.1 h₁.2.1 (triangle_vertex_ne h₁)
  obtain ⟨g, t, ht₀, ht₁, hgp, hgq⟩ := DiskIso.exists_normalized_pair h₂.1 h₂.2.1 (triangle_vertex_ne h₂)
  have hs := f.delta_eq a b h₁.1 h₁.2.1
  have ht := g.delta_eq p q h₂.1 h₂.2.1
  have hP₀ : kleinToPoincare (0 : ℂ) = 0 := by simp [kleinToPoincare]
  rw [hfa, hfb, hP₀] at hs
  rw [hgp, hgq, hP₀] at ht
  have hsn : ‖kleinToPoincare (s : ℂ)‖ < 1 :=
    kleinToPoincare_in_disk (by simpa only [norm_realCast hs₀.le] using hs₁)
  have htn : ‖kleinToPoincare (t : ℂ)‖ < 1 :=
    kleinToPoincare_in_disk (by simpa only [norm_realCast ht₀.le] using ht₁)
  have hN := delta_zero_norm_inj hsn htn (hs.trans (h.trans ht.symm))
  let S := s / (1 + Real.sqrt (1 - s ^ 2))
  let T := t / (1 + Real.sqrt (1 - t ^ 2))
  have hS : 0 < S := div_pos hs₀ (by positivity)
  have hT : 0 < T := div_pos ht₀ (by positivity)
  have heS : kleinToPoincare (s : ℂ) = (S : ℂ) := kleinToPoincare_real _
  have heT : kleinToPoincare (t : ℂ) = (T : ℂ) := kleinToPoincare_real _
  rw [heS, heT, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hS, abs_of_pos hT] at hN
  have hsD : (s : ℂ) ∈ unitDisk := by
    simpa [unitDisk, Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀] using hs₁
  have htD : (t : ℂ) ∈ unitDisk := by
    simpa [unitDisk, Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀] using ht₁
  have hst : s = t := Complex.ofReal_injective
    (kleinToPoincare_injOn_disk hsD htD (by rw [heS,heT,hN]))
  let u := kleinToPoincare (f.map c)
  let v := kleinToPoincare (g.map r)
  have hun : ‖u‖ < 1 := kleinToPoincare_in_disk (f.in_disk c h₁.2.2.1)
  have hvn : ‖v‖ < 1 := kleinToPoincare_in_disk (g.in_disk r h₂.2.2.1)
  have hu := (f.isEquilateral_iff h₁.1 h₁.2.1 h₁.2.2.1).mpr he₁
  have hv := (g.isEquilateral_iff h₂.1 h₂.2.1 h₂.2.2.1).mpr he₂
  unfold IsEquilateral at hu hv
  rw [hfa, hfb, hP₀, heS] at hu
  rw [hgp, hgq, hP₀, ← hst, heS] at hv
  change delta 0 (S : ℂ) = delta (S : ℂ) u ∧ delta (S : ℂ) u = delta u 0 at hu
  change delta 0 (S : ℂ) = delta (S : ℂ) v ∧ delta (S : ℂ) v = delta v 0 at hv
  have hSn : ‖(S : ℂ)‖ < 1 := heS ▸ hsn
  have hS₁ : S < 1 := by simpa only [norm_realCast hS.le] using hSn
  have hun' : ‖u‖ = S := by
    have h' := (delta_symm 0 u).trans (hu.1.trans hu.2).symm
    simpa only [norm_realCast hS.le] using delta_zero_norm_inj hun hSn h'
  have hvn' : ‖v‖ = S := by
    have h' := (delta_symm 0 v).trans (hv.1.trans hv.2).symm
    simpa only [norm_realCast hS.le] using delta_zero_norm_inj hvn hSn h'
  have hre := (equilateral_realPart hS hS₁ hun' hu.1.symm).trans (equilateral_realPart hS hS₁ hvn' hv.1.symm).symm
  have hF := f.cap_eq a b c h₁.1 h₁.2.1 h₁.2.2.1
  have hFa := f.area a b c h₁.1 h₁.2.1 h₁.2.2.1
  have hG := g.cap_eq p q r h₂.1 h₂.2.1 h₂.2.2.1
  have hGa := g.area p q r h₂.1 h₂.2.1 h₂.2.2.1
  rw [hfa, hfb] at hF hFa
  rw [hgp, hgq, ← hst] at hG hGa
  rcases complex_eq_or_conj_of_norm_re (hun'.trans hvn'.symm) hre with huv | huv
  · have he : f.map c = g.map r := by
      have hk := congrArg poincareToKlein huv
      simpa only [u, v, klein_inverse_left (f.in_disk c h₁.2.2.1),
        klein_inverse_left (g.in_disk r h₂.2.2.1)] using hk
    rw [he] at hF hFa
    exact ⟨hF.symm.trans hG, hFa.symm.trans hGa⟩
  · have hcon (z : ℂ) : poincareToKlein (conj z) = conj (poincareToKlein z) := by
      rw [poincareToKlein, poincareToKlein, map_div₀, map_mul, Complex.norm_conj]
      have ht : conj (2 : ℂ) = 2 := by
        simpa only [Nat.cast_ofNat] using map_natCast (starRingEnd ℂ) 2
      simp [ht]
    have he : f.map c = conj (g.map r) := by
      have hk := congrArg poincareToKlein huv
      simpa only [u, v, hcon, klein_inverse_left (f.in_disk c h₁.2.2.1),
        klein_inverse_left (g.in_disk r h₂.2.2.1)] using hk
    have hC := DiskIso.reflect.cap_eq 0 (s : ℂ) (g.map r) (by simp)
      (by simpa only [norm_realCast hs₀.le] using hs₁)
      (g.in_disk r h₂.2.2.1)
    have hCa := DiskIso.reflect.area 0 (s : ℂ) (g.map r) (by simp)
      (by simpa only [norm_realCast hs₀.le] using hs₁)
      (g.in_disk r h₂.2.2.1)
    change cap (hypTriangle (conj 0) (conj (s : ℂ)) (conj (g.map r))) = _ at hC
    change hypArea (hypTriangle (conj 0) (conj (s : ℂ)) (conj (g.map r))) = _ at hCa
    simp only [map_zero, Complex.conj_ofReal, ← he] at hC hCa
    exact ⟨hF.symm.trans (hC.trans hG), hFa.symm.trans (hCa.trans hGa)⟩


private noncomputable def thirdRoot : ℂ := ⟨-(1 / 2), Real.sqrt 3 / 2⟩

private theorem thirdRoot_im_pos : 0 < thirdRoot.im := by
  change 0 < Real.sqrt 3 / 2
  positivity

private theorem thirdRoot_norm : ‖thirdRoot‖ = 1 := by
  have h : ‖thirdRoot‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change -(1 / 2 : ℝ) * -(1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp (h.trans (one_pow 2).symm)

private theorem thirdRoot_distances :
    ‖(1 : ℂ) - thirdRoot‖ ^ 2 = 3 ∧ ‖thirdRoot - conj thirdRoot‖ ^ 2 = 3 ∧
      ‖conj thirdRoot - (1 : ℂ)‖ ^ 2 = 3 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im, thirdRoot]
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  constructor
  · nlinarith only [h]
  constructor <;> nlinarith only [h]

private noncomputable def regularVertices (s : ℝ) : ℂ × ℂ × ℂ :=
  (s • (1 : ℂ), s • thirdRoot, s • conj thirdRoot)

private theorem regularVertices_disk {s : ℝ} (hs₀ : 0 ≤ s) (hs : s < 1) :
    regularVertices s ∈ vertexDisk := by
  change (s • (1 : ℂ)) ∈ Metric.ball 0 1 ∧
    (s • thirdRoot) ∈ Metric.ball 0 1 ∧ (s • conj thirdRoot) ∈ Metric.ball 0 1
  simpa [Metric.mem_ball, norm_smul, Real.norm_of_nonneg hs₀, thirdRoot_norm] using
    And.intro hs (And.intro hs hs)

private theorem regularVertices_det (s : ℝ) :
    (triangleLinear (regularVertices s).1 (regularVertices s).2.1 (regularVertices s).2.2).det =
      s ^ 2 * (3 * thirdRoot.im) := by
  rw [triangleLinear_det]
  simp only [regularVertices, Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  have h : thirdRoot.re = -(1 / 2 : ℝ) := rfl
  rw [h]
  ring

private theorem regularVertices_isTriangle {s : ℝ} (hs₀ : 0 < s) (hs : s < 1) :
    (regularVertices s) ∈ nondegenerateTriples := by
  have hd := regularVertices_disk hs₀.le hs
  refine ⟨by simpa [Metric.mem_ball] using hd.1,
    by simpa [Metric.mem_ball] using hd.2.1,
    by simpa [Metric.mem_ball] using hd.2.2, fun h => ?_⟩
  have hn := (triangleLinear_det_zero_iff _ _ _).mpr h
  rw [regularVertices_det] at hn
  have hp := mul_pos (sq_pos_of_ne_zero hs₀.ne')
    (mul_pos (by norm_num : (0 : ℝ) < 3) thirdRoot_im_pos)
  exact hp.ne' hn

private theorem regularVertices_sides {s : ℝ} (hs₀ : 0 < s) (hs : s < 1) :
    let p := regularVertices s
    IsEquilateral p.1 p.2.1 p.2.2 ∧
      delta (kleinToPoincare p.1) (kleinToPoincare p.2.1) = 3 * s ^ 2 / (4 * (1 - s ^ 2)) := by
  let a := s / (1 + Real.sqrt (1 - s ^ 2))
  have ha₀ : 0 < a := div_pos hs₀ (by positivity)
  have hs' : ‖(s : ℂ)‖ < 1 := by simpa only [norm_realCast hs₀.le] using hs
  have ha : a < 1 := by
    have h := kleinToPoincare_in_disk hs'
    rw [kleinToPoincare_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha₀] at h
    exact h
  have hr (u : ℂ) (hu : ‖u‖ = 1) : kleinToPoincare (s • u) = a • u := by
    rw [kleinToPoincare, norm_smul, Real.norm_of_nonneg hs₀.le, hu, mul_one]
    simp only [Complex.real_smul, a, Complex.ofReal_div]
    ring
  have hd (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ‖u - v‖ ^ 2 = 3) :
      delta (kleinToPoincare (s • u)) (kleinToPoincare (s • v)) = 3 * a ^ 2 / (1 - a ^ 2) ^ 2 := by
    rw [hr u hu, hr v hv, delta, ← smul_sub]
    simp only [norm_smul, Real.norm_of_nonneg ha₀.le, hu, hv, mul_one, mul_pow, h]
    ring
  have h₁ := hd (1 : ℂ) thirdRoot norm_one thirdRoot_norm thirdRoot_distances.1
  have h₂ := hd thirdRoot (conj thirdRoot) thirdRoot_norm (by simp [thirdRoot_norm]) thirdRoot_distances.2.1
  have h₃ := hd (conj thirdRoot) (1 : ℂ) (by simp [thirdRoot_norm]) norm_one thirdRoot_distances.2.2
  refine ⟨⟨h₁.trans h₂.symm, h₂.trans h₃.symm⟩, h₁.trans ?_⟩
  have hk := congrArg norm (klein_inverse_left hs')
  rw [kleinToPoincare_real, norm_poincareToKlein,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs₀,
    abs_of_pos ha₀] at hk
  have he : s = 2 * a / (1 + a ^ 2) := hk.symm
  have hp : 0 < 1 - a ^ 2 := by nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < 1 + a by positivity)]
  have hq : 1 + a ^ 2 ≠ 0 := by positivity
  have harith (x y : ℝ) (hx : 1 - x ^ 2 ≠ 0) (hx' : 1 + x ^ 2 ≠ 0)
      (hy : y = 2 * x / (1 + x ^ 2)) : 3 * x ^ 2 / (1 - x ^ 2) ^ 2 =
        3 * y ^ 2 / (4 * (1 - y ^ 2)) := by
    have hyy : 1 - y ^ 2 = ((1 - x ^ 2) / (1 + x ^ 2)) ^ 2 := by
      rw [hy]
      field_simp [hx']
      ring
    rw [hyy, hy, div_pow, div_pow]
    field_simp [hx, hx'] <;> ring
  exact harith a s hp.ne' hq he

private theorem kleinDensity_mono_norm {x y : ℂ} (h : ‖x‖ ≤ ‖y‖) (hy : ‖y‖ < 1) :
    kleinDensity x ≤ kleinDensity y := by
  have h₁ : 0 < Real.sqrt (1 - ‖y‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg y])
  have hsq := (sq_le_sq₀ (norm_nonneg x) (norm_nonneg y)).2 h
  have h₂ : Real.sqrt (1 - ‖y‖ ^ 2) ≤ Real.sqrt (1 - ‖x‖ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  apply pow_le_pow_left₀ (inv_nonneg.mpr (h₁.le.trans h₂)) _ 3
  exact inv_anti₀ h₁ h₂

private theorem regularAffine_scaling (s : ℝ) (z : ℂ) :
    triangleAffine (regularVertices s).1 (regularVertices s).2.1 (regularVertices s).2.2 z =
      s • triangleAffine 1 thirdRoot (conj thirdRoot) z := by
  simp only [triangleAffine_apply, regularVertices]
  module

set_option maxHeartbeats 500000 in
private theorem area_regular_strict : StrictMonoOn (areaOfTriple ∘ regularVertices) (Ioo (0 : ℝ) 1) := by
  intro s hs t ht hst
  let P := triangleAffine 1 thirdRoot (conj thirdRoot)
  let J := fun u : ℝ => ∫ z in simplex, kleinDensity (u • P z)
  let D := fun u : ℝ => u ^ 2 * (3 * thirdRoot.im)
  have hD (u : ℝ) (hu : 0 < u) : 0 < D u :=
    mul_pos (sq_pos_of_ne_zero hu.ne') (mul_pos (by norm_num) thirdRoot_im_pos)
  have hDt : D s < D t := mul_lt_mul_of_pos_right
    ((sq_lt_sq₀ hs.1.le ht.1.le).mpr hst) (mul_pos (by norm_num) thirdRoot_im_pos)
  have hP : Continuous P := continuous_const.add (triangleLinear _ _ _).continuous
  have hN (z : ℂ) (hz : z ∈ simplex) : ‖P z‖ ≤ 1 :=
    simplex_image_norm_le norm_one.le thirdRoot_norm.le
      ((Complex.norm_conj _).trans thirdRoot_norm).le hz
  have hI (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      IntegrableOn (fun z => kleinDensity (u • P z)) simplex := by
    have hC : Continuous (fun z => u • P z) := hP.const_smul u
    have hM : MapsTo (fun z => u • P z) simplex (Metric.ball 0 1) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hu.1.le]
      exact (mul_le_of_le_one_right hu.1.le (hN z hz)).trans_lt hu.2
    exact (kleinDensity_continuousOn.comp hC.continuousOn hM).integrableOn_compact simplex_compact
  have hArea (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) :
      areaOfTriple (regularVertices u) = D u * J u := by
    have htri : IsTriangle (regularVertices u).1 (regularVertices u).2.1 (regularVertices u).2.2 :=
      regularVertices_isTriangle hu.1 hu.2
    unfold areaOfTriple
    rw [area_simplex_formula htri.1 htri.2.1 htri.2.2.1, regularVertices_det, ← show D u = _ from rfl,
      abs_of_pos (hD u hu.1)]
    simp_rw [regularAffine_scaling]
    exact integral_const_mul (D u) _
  have hJ : J s ≤ J t := by
    apply setIntegral_mono_on (hI s hs) (hI t ht) simplex_compact.measurableSet
    intro z hz
    apply kleinDensity_mono_norm
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1.le, Real.norm_of_nonneg ht.1.le]
      exact mul_le_mul_of_nonneg_right hst.le (norm_nonneg _)
    · rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_right ht.1.le (hN z hz)).trans_lt ht.2
  have hJt : 0 < J t := by
    have h := hypArea_triangle_pos (regularVertices_isTriangle ht.1 ht.2)
    change 0 < areaOfTriple (regularVertices t) at h
    rw [hArea t ht] at h
    exact pos_of_mul_pos_right h (hD t ht.1).le
  simp only [Function.comp_apply, hArea s hs, hArea t ht]
  exact (mul_le_mul_of_nonneg_left hJ (hD s hs.1).le).trans_lt
    (mul_lt_mul_of_pos_right hDt hJt)

private theorem regular_normal_form {a b c : ℂ} (h : IsTriangle a b c) (he : IsEquilateral a b c) :
    ∃ s ∈ Ioo (0 : ℝ) 1, capacityOfTriple (regularVertices s) = cap (hypTriangle a b c) ∧
      areaOfTriple (regularVertices s) = hypArea (hypTriangle a b c) := by
  let d := delta (kleinToPoincare a) (kleinToPoincare b)
  have hAB : kleinToPoincare a ≠ kleinToPoincare b := fun he =>
    triangle_vertex_ne h (kleinToPoincare_injOn_disk
      (by simpa [unitDisk, Metric.mem_ball] using h.1)
      (by simpa [unitDisk, Metric.mem_ball] using h.2.1) he)
  have hda := kleinToPoincare_in_disk h.1
  have hdb := kleinToPoincare_in_disk h.2.1
  have hD : 0 < d := by
    unfold d delta
    exact div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB)))
      (mul_pos (by nlinarith [norm_nonneg (kleinToPoincare a)])
        (by nlinarith [norm_nonneg (kleinToPoincare b)]))
  let s := Real.sqrt (4 * d / (3 + 4 * d))
  have hs₀ : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hFrac : 4 * d / (3 + 4 * d) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hs₁ : s < 1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by positivity) hFrac
  have hsq : s ^ 2 = 4 * d / (3 + 4 * d) := Real.sq_sqrt (by positivity)
  have hδ : 3 * s ^ 2 / (4 * (1 - s ^ 2)) = d := by
    have hp : 0 < 1 - s ^ 2 := by nlinarith only [mul_pos (sub_pos.mpr hs₁) (show 0 < 1 + s by positivity)]
    apply (div_eq_iff (by positivity : 4 * (1 - s ^ 2) ≠ 0)).mpr
    rw [hsq]
    field_simp [show (3 + 4 * d) ≠ 0 by positivity]
    ring
  have ht := regularVertices_isTriangle hs₀ hs₁
  obtain ⟨he', hr⟩ := regularVertices_sides hs₀ hs₁
  have hsame := cap_equilateral_eq_of_side ht h he' he (hr.trans hδ)
  exact ⟨s, ⟨hs₀, hs₁⟩, hsame⟩

private theorem equilateral_same_area_capacity {a b c p q r : ℂ}
    (h₁ : IsTriangle a b c) (h₂ : IsTriangle p q r)
    (he₁ : IsEquilateral a b c) (he₂ : IsEquilateral p q r)
    (hA : hypArea (hypTriangle a b c) = hypArea (hypTriangle p q r)) :
    cap (hypTriangle a b c) = cap (hypTriangle p q r) := by
  obtain ⟨s, hs, hcap₁, harea₁⟩ := regular_normal_form h₁ he₁
  obtain ⟨t, ht, hcap₂, harea₂⟩ := regular_normal_form h₂ he₂
  have hEq : (areaOfTriple ∘ regularVertices) s = (areaOfTriple ∘ regularVertices) t :=
    harea₁.trans (hA.trans harea₂.symm)
  have hst := area_regular_strict.injOn hs ht hEq
  rw [hst] at hcap₁
  exact hcap₁.symm.trans hcap₂


private theorem DiskAut.maps_exterior_image (f : DiskAut) {K : Set ℂ} (hK : K ⊆ unitDisk) :
    MapsTo f.forward (exterior K) (exterior (f.forward '' K)) := by
  intro z hz
  refine ⟨f.forward_disk hz.1, ?_⟩
  rintro ⟨w, hw, he⟩
  exact hz.2 ((f.bij.injOn (hK hw) hz.1 he) ▸ hw)

private theorem hull_zero_real_pair {r : ℝ} (hr : 0 < r) {w : ℂ}
    (h : w ∈ convexHull ℝ {(0 : ℂ), (r : ℂ), (r : ℂ)}) :
    ∃ u ∈ Icc (0 : ℝ) r, w = (u : ℂ) := by
  rcases hull_three_mem.mp h with ⟨a, b, c, ha, hb, hc, hsum, he⟩
  refine ⟨(b + c) * r, ⟨by positivity, ?_⟩, ?_⟩
  · exact mul_le_of_le_one_left hr.le (by linarith)
  · rw [← he, smul_zero, zero_add, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add]
    ring

private theorem noncollinear_apex_im {r : ℝ} {c : ℂ} (h : IsTriangle 0 (r : ℂ) c) :
    c.im ≠ 0 := by
  intro hi
  apply h.2.2.2
  apply (triangleLinear_det_zero_iff 0 (r : ℂ) c).1
  simp [triangleLinear_det, hi]

private theorem side_chart {a b c : ℂ} (h : IsTriangle a b c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ f : DiskAut, ∃ r : ℝ, ∃ c' : ℂ, ∃ x : ℝ,
      0 < r ∧ r < 1 ∧ ‖c'‖ < 1 ∧ c'.im ≠ 0 ∧ x ∈ Ioo 0 r ∧
      f.forward '' hypTriangle a b c = hypTriangle 0 (r : ℂ) c' ∧
      f.forward (kleinToPoincare ((1 - t) • a + t • b)) = kleinToPoincare (x : ℂ) := by
  obtain ⟨ha, hb, hc, hN⟩ := h
  let p := kleinToPoincare a
  have hp : ‖p‖ < 1 := kleinToPoincare_in_disk ha
  have hzero : kleinMove p a = 0 := kleinMove_to_zero ha
  have hab := triangle_vertex_ne (show IsTriangle a b c from ⟨ha,hb,hc,hN⟩)
  obtain ⟨q,hq,r,hr,hr₁,hcb⟩ := exists_pair_rotation ha hb hab
  have hq₀ : q ≠ 0 := fun he => by simp [he] at hq
  let f := (DiskAut.rotate q hq).comp (DiskAut.translate p hp)
  let g : DiskIso := (DiskIso.rotate q hq).comp (DiskIso.translate p hp)
  let w := (1 - t) • a + t • b
  let c' := g.map c
  have hca : g.map a = 0 := by change q * kleinMove p a = 0; rw [hzero, mul_zero]
  change g.map b = (r : ℂ) at hcb
  have hC := g.isTriangle (show IsTriangle a b c from ⟨ha, hb, hc, hN⟩)
  rw [hca, hcb] at hC
  have hImg : f.forward '' hypTriangle a b c = hypTriangle 0 (r : ℂ) c' := by
    change (fun z => q * diskMove p z) '' hypTriangle a b c = _
    rw [← image_image, diskMove_image_hypTriangle hp ha hb hc, rotate_hypTriangle hq, hzero, mul_zero]
    exact congrArg (fun z => hypTriangle 0 z c') hcb
  have hw : w ∈ convexHull ℝ {a, b, b} := by
    refine hull_three_mem.2 ⟨1 - t, t, 0, sub_nonneg.mpr ht.2.le, ht.1.le, le_rfl, by ring, ?_⟩
    simp [w]
  have hgw : g.map w ∈ convexHull ℝ {0, (r : ℂ), (r : ℂ)} := by
    have h₁ := kleinMove_mem_hull hp ha hb hb hw
    have h₂ := rotate_kleinHull q (kleinMove p a) (kleinMove p b) (kleinMove p b)
    change _ = convexHull ℝ {g.map a, g.map b, g.map b} at h₂
    rw [hca, hcb] at h₂
    exact h₂ ▸ mem_image_of_mem (fun z => q * z) h₁
  obtain ⟨x, hx, hxEq⟩ := hull_zero_real_pair hr hgw
  have hneq₁ : w ≠ a := by
    intro he
    have hf : t • (b - a) = 0 := by
      have hl : w - a = t • (b - a) := by
        simp only [w, Complex.real_smul]
        push_cast
        ring
      rw [he, sub_self] at hl
      exact hl.symm
    exact hab
      (sub_eq_zero.mp ((smul_eq_zero.mp hf).resolve_left ht.1.ne')).symm
  have hneq₂ : w ≠ b := by
    intro he
    have hf : (1 - t) • (a - b) = 0 := by
      have hl : w - b = (1 - t) • (a - b) := by
        simp only [w, Complex.real_smul]
        push_cast
        ring
      rw [he, sub_self] at hl
      exact hl.symm
    exact hab
      (sub_eq_zero.mp ((smul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr ht.2.ne')))
  have hi (z z' : ℂ) (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1) (he : g.map z = g.map z') : z = z' := by
    have h' : q * kleinMove p z = q * kleinMove p z' := he
    have h'' := congrArg (kleinMove (-p)) (mul_left_cancel₀ hq₀ h')
    simpa only [kleinMove_inverse hp hz, kleinMove_inverse hp hz'] using h''
  have hwd : ‖w‖ < 1 := kleinHull_in_disk ha hb hb hw
  have hx₀ : 0 < x := by
    apply lt_of_le_of_ne hx.1
    intro he
    apply hneq₁
    exact hi _ _ hwd ha (hxEq.trans (by rw [← he, Complex.ofReal_zero, hca]))
  have hx₁ : x < r := by
    apply lt_of_le_of_ne hx.2
    intro he
    apply hneq₂
    exact hi _ _ hwd hb (hxEq.trans (by rw [he, hcb]))
  refine ⟨f, r, c', x, hr, hr₁, hC.2.2.1, noncollinear_apex_im hC, ⟨hx₀, hx₁⟩, hImg, ?_⟩
  rw [← hxEq]
  change q * diskMove p (kleinToPoincare w) = kleinToPoincare (q * kleinMove p w)
  rw [kleinToPoincare_rotate hq, kleinMove_poincare hp hwd]

private theorem DirichletLimit.side_extension {a b c : ℂ} (h : IsTriangle a b c)
    (p : DirichletLimit (hypTriangle a b c)) {U : ℂ → ℝ}
    (hU : HarmonicOnNhd U (exterior (hypTriangle a b c)))
    (ha : U =ᵐ[(volume : Measure ℂ)] p.value) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let z := kleinToPoincare ((1 - t) • a + t • b)
    ∃ r > 0, ∃ V : ℂ → ℝ, HarmonicOnNhd V (Metric.ball z r) ∧ V z = 1 ∧
      EqOn V U (Metric.ball z r ∩ exterior (hypTriangle a b c)) := by
  let K := hypTriangle a b c
  let z := kleinToPoincare ((1 - t) • a + t • b)
  obtain ⟨f, R, c', x, hR, hR₁, hc', hci, hx, hImg, hPt⟩ := side_chart h ht
  have hKD := hypTriangle_in_disk h.1 h.2.1 h.2.2.1
  have hzK : z ∈ K := by
    refine ⟨_, hull_three_mem.2 ⟨1 - t, t, 0, sub_nonneg.mpr ht.2.le, ht.1.le, le_rfl, by ring, ?_⟩, rfl⟩
    simp
  have hzD := hKD hzK
  have hTransport := p.harmonic_transport_image (hypTriangle_compact _ _ _) hKD f hU ha
  rw [hImg] at hTransport
  obtain ⟨q, Y, hY, hYa, hYeq⟩ := hTransport
  obtain ⟨s, hs, T, hT, hTe, hT₁⟩ := q.straight_side_extension
    (by simp) (by simpa [abs_of_pos hR] using hR₁) hx.1 hx.2 hc' hci hY hYa
  have hcont : ContinuousAt f.forward z := (f.contDiffOn.continuousOn z hzD).continuousAt
    (Metric.isOpen_ball.mem_nhds hzD)
  have hN : ∀ᶠ w in 𝓝 z, w ∈ unitDisk ∧ f.forward w ∈ Metric.ball (kleinToPoincare (x : ℂ)) s := by
    have h1 : f.forward z ∈ Metric.ball (kleinToPoincare (x : ℂ)) s := by rw [hPt]; exact Metric.mem_ball_self hs
    filter_upwards [Metric.isOpen_ball.mem_nhds hzD, hcont (Metric.isOpen_ball.mem_nhds h1)] with w hw hfw
    exact ⟨hw, hfw⟩
  obtain ⟨r, hr, hS⟩ := Metric.nhds_basis_ball.eventually_iff.mp hN
  refine ⟨r, hr, T ∘ f.forward, fun w hw => harmonic_comp_analytic (hT _ (hS hw).2)
    (f.forward_analytic _ (hS hw).1), ?_, ?_⟩
  · apply hT₁ _ (hS (Metric.mem_ball_self hr)).2
    rw [hPt, kleinToPoincare_real, Complex.ofReal_im]
  · intro w hw
    have hwe := f.maps_exterior_image hKD hw.2
    rw [hImg] at hwe
    exact (hTe _ (hS hw.1).2 hwe).trans ((hYeq hwe).trans (congrArg U (f.left_inv hw.2.1)))


private structure AffineSide where
  linear : ℂ →L[ℝ] ℝ
  offset : ℝ
  transverse : ℂ
  transverse_eq : linear transverse = 1

private noncomputable def AffineSide.eval (s : AffineSide) (z : ℂ) : ℝ := s.linear z + s.offset

private theorem AffineSide.tangent_bound (s : AffineSide) {V : ℂ → ℂ} {C : ℝ≥0}
    (hL : LipschitzWith C V) (hV : ∀ z, s.eval z = 0 → s.linear (V z) = 0) (z : ℂ) :
    |s.linear (V z)| ≤ (‖s.linear‖ * (C : ℝ) * ‖s.transverse‖) * |s.eval z| := by
  let w := z - s.eval z • s.transverse
  have hw : s.eval w = 0 := by
    unfold AffineSide.eval w
    rw [map_sub, map_smul, s.transverse_eq, smul_eq_mul, mul_one]
    unfold AffineSide.eval
    ring
  have hD := hL.dist_le_mul z w
  rw [dist_eq_norm, dist_eq_norm, show z - w = s.eval z • s.transverse by dsimp [w]; abel,
    norm_smul, Real.norm_eq_abs] at hD
  rw [← sub_zero (s.linear (V z)), ← hV w hw, ← map_sub, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖s.linear‖ * ‖V z - V w‖ := s.linear.le_opNorm _
    _ ≤ ‖s.linear‖ * ((C : ℝ) * (|s.eval z| * ‖s.transverse‖)) :=
      mul_le_mul_of_nonneg_left hD (norm_nonneg _)
    _ = _ := by ring

private theorem AffineSide.tangent_sign (s : AffineSide) {V : ℂ → ℂ} {C : ℝ≥0} {t : ℝ}
    (hL : LipschitzWith C V) (hV : ∀ z, s.eval z = 0 → s.linear (V z) = 0)
    (ht : |t| * (‖s.linear‖ * (C : ℝ) * ‖s.transverse‖) < 1) (z : ℂ) :
    0 ≤ s.eval (z + t • V z) ↔ 0 ≤ s.eval z := by
  have he : s.eval (z + t • V z) = s.eval z + t * s.linear (V z) := by
    unfold AffineSide.eval
    rw [map_add, map_smul, smul_eq_mul]
    ring
  rw [he]
  by_cases hz : s.eval z = 0
  · simp [hz, hV z hz]
  have hA : 0 < |s.eval z| := abs_pos.2 hz
  have hb := s.tangent_bound hL hV z
  have hB : |t * s.linear (V z)| < |s.eval z| := by
    rw [abs_mul]
    calc
      _ ≤ |t| * ((‖s.linear‖ * (C : ℝ) * ‖s.transverse‖) * |s.eval z|) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ < _ := by
        rw [← mul_assoc]
        simpa only [one_mul] using mul_lt_mul_of_pos_right ht hA
  rcases lt_or_gt_of_ne hz with h | h
  · have hb' : t * s.linear (V z) < -s.eval z := (abs_lt.1 (by simpa [abs_of_neg h] using hB)).2
    have h' : s.eval z + t * s.linear (V z) < 0 := by linarith
    simp [not_le.mpr h', not_le.mpr h]
  · have hb' : -s.eval z < t * s.linear (V z) := (abs_lt.1 (by simpa [abs_of_pos h] using hB)).1
    have h' : 0 < s.eval z + t * s.linear (V z) := by linarith
    simp [h'.le, h.le]


private theorem uniform_at_parameter {A E : Type*} [NormedAddCommGroup A] [ProperSpace A]
    [NormedAddCommGroup E] {C : Set ℂ} (hC : IsCompact C)
    {F : A × ℂ → E} (hF : Continuous F) (a : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ b : A, dist b a ≤ δ → ∀ z ∈ C, ‖F (b, z) - F (a, z)‖ ≤ ε := by
  let B := Metric.closedBall a 1 ×ˢ C
  have hB : IsCompact B := (isCompact_closedBall a 1).prod hC
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff_le.1
    (hB.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  let δ := min 1 r
  have hδ : 0 < δ := lt_min zero_lt_one hr
  refine ⟨δ, hδ, min_le_left .., fun b hb z hz => ?_⟩
  have hbp : (b, z) ∈ B := ⟨Metric.mem_closedBall.mpr (hb.trans (min_le_left ..)), hz⟩
  have hap : (a, z) ∈ B := ⟨Metric.mem_closedBall_self zero_le_one, hz⟩
  have hD : dist (b, z) (a, z) ≤ r := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hb.trans (min_le_right ..)
  simpa only [dist_eq_norm] using h (b, z) hbp (a, z) hap hD

private theorem uniform_slice_linearization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set ℂ} (hC : IsCompact C) {F G : ℝ × ℂ → E}
    (hG : Continuous G) (hF : ∀ t z, HasDerivAt (fun u : ℝ => F (u, z)) (G (t, z)) t)
    (hZ : ∀ z ∈ C, F (0, z) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Ioc (0 : ℝ) δ, ∀ z ∈ C, ‖F (t, z) - t • G (0, z)‖ ≤ ε * t := by
  obtain ⟨δ, hδ, _, hB⟩ := uniform_at_parameter hC hG 0 hε
  refine ⟨δ, hδ, fun t ht z hz => ?_⟩
  let H : ℝ → E := fun u => F (u, z) - u • G (0, z)
  have hD (u : ℝ) : HasDerivAt H (G (u, z) - G (0, z)) u := by
    have hLin : HasDerivAt (fun v : ℝ => v • G (0, z)) (G (0, z)) u := by
      exact ((hasDerivAt_id u).smul_const (G (0, z))).congr_deriv (one_smul ℝ _)
    exact (hF u z).sub hLin
  have hh : ‖H t - H 0‖ ≤ ε * ‖t - 0‖ := by
    apply Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (0 : ℝ) t)
      (fun u _ => (hD u).differentiableAt) _ (convex_Icc _ _) ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩
    intro u hu
    rw [(hD u).deriv]
    exact hB u (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; exact hu.2.trans ht.2) z hz
  simpa [H, hZ z hz, Real.norm_eq_abs, abs_of_pos ht.1] using hh

private noncomputable def rightDerivative {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (F : A × ℂ → ℂ) (p : A × ℂ) : ℂ →L[ℝ] ℂ :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ A ℂ)

private theorem rightDerivative_eq {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : A × ℂ → ℂ} (hF : Differentiable ℝ F) (a : A) (z : ℂ) :
    fderiv ℝ (fun x => F (a, x)) z = rightDerivative F (a, z) :=
  ((hF (a, z)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right a z)).fderiv

private theorem rightDerivative_continuous {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : A × ℂ → ℂ} (hF : ContDiff ℝ 1 F) : Continuous (rightDerivative F) := by
  let L := (ContinuousLinearMap.compL ℝ ℂ (A × ℂ) ℂ).flip (ContinuousLinearMap.inr ℝ A ℂ)
  exact (L.continuous.comp (hF.continuous_fderiv one_ne_zero) : Continuous (rightDerivative F))

private noncomputable def timeDerivative (F : ℝ × ℂ → ℂ) (p : ℝ × ℂ) : ℂ :=
  fderiv ℝ F p (1, 0)

private theorem timeDerivative_contDiff {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (timeDerivative F) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ F) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) F from hF)).2.2
  exact hD.clm_apply contDiff_const

private theorem timeDerivative_hasDerivAt {F : ℝ × ℂ → ℂ} (hF : Differentiable ℝ F)
    (t : ℝ) (z : ℂ) : HasDerivAt (fun u : ℝ => F (u, z)) (timeDerivative F (t,z)) t := by
  have h := (hF (t, z)).hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t z)
  exact h.hasDerivAt

private theorem mixedDerivative_eq {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ 2 F)
    (t : ℝ) (z : ℂ) :
    HasDerivAt (fun u : ℝ => rightDerivative F (u, z))
      (fderiv ℝ (fun x => timeDerivative F (t, x)) z) t := by
  let B := fderiv ℝ (fderiv ℝ F) (t,z)
  let L := (ContinuousLinearMap.compL ℝ ℂ (ℝ × ℂ) ℂ).flip (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have hD : ContDiff ℝ 1 (fderiv ℝ F) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) F from hF)).2.2
  have h := (L.hasFDerivAt.comp (t,z) ((hD.differentiable one_ne_zero (t,z)).hasFDerivAt)).comp t
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t z)
  have ht : HasDerivAt (fun u : ℝ => rightDerivative F (u, z)) (L (B (1,0))) t := h.hasDerivAt
  have hX := ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℂ))).hasFDerivAt.comp (t,z)
    ((hD.differentiable one_ne_zero (t,z)).hasFDerivAt)).comp z (hasFDerivAt_prodMk_right t z)
  change HasFDerivAt (fun x => timeDerivative F (t,x)) _ z at hX
  have he : fderiv ℝ (fun x => timeDerivative F (t,x)) z = L (B (1,0)) := by
    rw [hX.fderiv]
    ext w
    change B (0,w) (1,0) = B (1,0) (0,w)
    exact (hF.contDiffAt (x := (t,z))).isSymmSndFDerivAt (by norm_num) _ _
  rwa [he]


private theorem DirichletLimit.local_energy {K : Set ℂ} (p : DirichletLimit K)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχD : tsupport χ ⊆ Metric.ball 0 1)
    (hχb : ∀ z, ‖χ z‖ ≤ 1) :
    (∫ z, χ z ^ 2 * ‖p.grad z‖ ^ 2) ≤
      4 * (∫ z, (p.value z - 1) ^ 2 * ‖gradient χ z‖ ^ 2) := by
  let W : ℂ → ℂ := fun z => χ z ^ 2 • p.grad z
  let J : ℂ → ℝ := fun z => 2 * χ z * ⟪p.grad z, gradient χ z⟫_ℝ
  have hχc := compact_support_in_disk hχD
  have hgrad := (toDual ℝ ℂ).symm.continuous.comp (hχ.continuous_fderiv one_ne_zero)
  have hgradL := gradient_memLp hχ hχc
  have hL : MemLp W 2 volume := by
    apply (Lp.memLp p.grad).of_le
      ((hχ.continuous.pow 2).aestronglyMeasurable.smul (Lp.aestronglyMeasurable p.grad))
    apply Eventually.of_forall
    intro z
    change ‖W z‖ ≤ ‖p.grad z‖
    rw [show ‖W z‖ = ‖χ z‖ ^ 2 * ‖p.grad z‖ by simp [W, norm_smul, norm_pow]]
    exact mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [hχb z, norm_nonneg (χ z)])
  obtain ⟨B, hB, hgB⟩ := global_fderiv_bound hχ hχc
  have hJL : MemLp J 2 volume := by
    have hj : AEStronglyMeasurable (fun z => ⟪p.grad z, gradient χ z⟫_ℝ) volume :=
      (Lp.aestronglyMeasurable p.grad).inner hgrad.aestronglyMeasurable
    apply (Lp.memLp p.grad).of_le_mul (c := 2 * B)
      ((continuous_const.mul hχ.continuous).aestronglyMeasurable.mul hj)
    apply Eventually.of_forall
    intro z
    have hz : ‖gradient χ z‖ ≤ B := by rw [gradient_norm_eq]; exact hgB z
    calc
      ‖J z‖ = 2 * ‖χ z‖ * ‖⟪p.grad z, gradient χ z⟫_ℝ‖ := by simp [J, norm_mul]
      _ ≤ 2 * 1 * (‖p.grad z‖ * B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hχb z) (by norm_num))
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
          (norm_nonneg _) (by norm_num)
      _ = (2 * B) * ‖p.grad z‖ := by ring
  have hJ : Integrable J := by
    have h := (hJL.locallyIntegrable (by norm_num)).integrableOn_isCompact hχc
    apply (integrableOn_iff_integrable_of_support_subset _).mp h
    intro z hz
    exact subset_tsupport χ (fun he => hz (by simp [J, he]))
  let w := hL.toLp W
  let j := hJL.toLp J
  have hWe : w =ᵐ[(volume : Measure ℂ)] W := MemLp.coeFn_toLp _
  have hJe : j =ᵐ[(volume : Measure ℂ)] J := MemLp.coeFn_toLp _
  let f : ℕ → FunctionSpace := p.trialValue
  let g : ℕ → GradientSpace := p.trialGradient
  have hpair (g : GradientSpace) : ⟪w, g⟫_ℝ = ∫ z, χ z ^ 2 * ⟪p.grad z, g z⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hWe] with z hz
    rw [hz, show W z = χ z ^ 2 • p.grad z from rfl, real_inner_smul_left]
  have hpair' (f : FunctionSpace) : ⟪f, j⟫_ℝ = ∫ z, f z * J z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hJe] with z hz
    rw [hz, Real.inner_apply]
  have hf : ∀ n, ⟪w, g n⟫_ℝ + ⟪f n, j⟫_ℝ - ∫ z, J z = 0 := by
    intro n
    let u := p.trial n
    let ψ : ℂ → ℝ := fun z => (χ z * χ z) * (u z - 1)
    have hψ : ContDiff ℝ 1 ψ := (hχ.mul hχ).mul ((p.plateau n).smooth.sub contDiff_const)
    have hs : tsupport ψ ⊆ exterior K := by
      intro z hz
      have hsub : tsupport ψ ⊆ tsupport χ := by
        apply closure_mono
        intro x hx
        exact fun hn => hx (by simp [ψ, hn])
      refine ⟨hχD (hsub hz), fun hk => ?_⟩
      have he : ψ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(p.plateau n).onK z hk] with y hy
        simp [ψ, u, hy]
      exact (notMem_tsupport_iff_eventuallyEq.mpr he) hz
    have hzero := min_gradient_orthogonal p.grad_mem p.grad_min hψ hs
    have hF : f n =ᵐ[(volume : Measure ℂ)] u := MemLp.coeFn_toLp _
    have hG : g n =ᵐ[(volume : Measure ℂ)] gradient u := MemLp.coeFn_toLp _
    have he : (fun z => ⟪p.grad z, gradient ψ z⟫_ℝ) =ᵐ[(volume : Measure ℂ)]
        (fun z => ⟪w z, g n z⟫_ℝ + (⟪f n z, j z⟫_ℝ - J z)) := by
      filter_upwards [hF, hG, hWe, hJe] with z hz hzz hwz hjz
      rw [hz, hzz, hwz, hjz, show W z = χ z ^ 2 • p.grad z from rfl,
        real_inner_smul_left, Real.inner_apply, real_inner_comm (gradient ψ z) (p.grad z),
        inner_gradient_left]
      have hdu := ((p.plateau n).smooth.differentiable one_ne_zero z).hasFDerivAt
      have hdχ := (hχ.differentiable one_ne_zero z).hasFDerivAt
      change HasFDerivAt u _ z at hdu
      have hD := (hdχ.mul hdχ).mul (hdu.sub_const (1 : ℝ))
      change HasFDerivAt ψ _ z at hD
      rw [hD.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, real_inner_comm (gradient u z) (p.grad z),
        inner_gradient_left, J, real_inner_comm (gradient χ z) (p.grad z), Pi.mul_apply]
      dsimp only [u]
      ring
    let A : ℂ → ℝ := fun z => ⟪w z, g n z⟫_ℝ
    let B : ℂ → ℝ := fun z => ⟪f n z, j z⟫_ℝ
    have hiA : Integrable A := L2.integrable_inner w (g n)
    have hiB : Integrable B := L2.integrable_inner (f n) j
    rw [integral_congr_ae he] at hzero
    change (∫ z, A z + (B - J) z) = 0 at hzero
    rw [integral_add hiA (hiB.sub hJ), integral_sub' hiB hJ] at hzero
    change (∫ z, ⟪w z, g n z⟫_ℝ) + ((∫ z, ⟪f n z, j z⟫_ℝ) - ∫ z, J z) = 0 at hzero
    rw [← L2.inner_def, ← L2.inner_def] at hzero
    linarith
  have hl : Tendsto (fun n => ⟪w, g n⟫_ℝ + ⟪f n, j⟫_ℝ - ∫ z, J z) atTop
      (𝓝 (⟪w, p.grad⟫_ℝ + ⟪p.value, j⟫_ℝ - ∫ z, J z)) :=
    ((tendsto_const_nhds.inner p.grad_limit).add (p.value_limit.inner tendsto_const_nhds)).sub tendsto_const_nhds
  simp_rw [hf] at hl
  have he := tendsto_nhds_unique hl tendsto_const_nhds
  have hself : Integrable (fun z => χ z ^ 2 * ‖p.grad z‖ ^ 2) := by
    apply (L2.integrable_inner w p.grad).congr
    filter_upwards [hWe] with z hz
    rw [hz, show W z = χ z ^ 2 • p.grad z from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have huJ : Integrable (fun z => p.value z * J z) := by
    apply (L2.integrable_inner p.value j).congr
    filter_upwards [hJe] with z hz
    rw [hz, Real.inner_apply]
  rw [hpair, hpair', add_sub_assoc, ← integral_sub huJ hJ] at he
  simp_rw [real_inner_self_eq_norm_sq, ← sub_one_mul] at he
  have hR : Integrable (fun z => (p.value z - 1) ^ 2 * ‖gradient χ z‖ ^ 2) := by
    apply ((memLp_two_iff_integrable_sq_norm hgradL.1).mp hgradL).mono'
      (((Lp.aestronglyMeasurable p.value).sub aestronglyMeasurable_const).pow 2 |>.mul
        (hgrad.norm.pow 2).aestronglyMeasurable)
    filter_upwards [p.value_ae] with z hz
    have ha : (p.value z - 1) ^ 2 ≤ 1 := by nlinarith [hz.1.1, hz.1.2, mul_nonneg hz.1.1 (sub_nonneg.mpr hz.1.2)]
    change ‖(p.value z - 1) ^ 2 * ‖gradient χ z‖ ^ 2‖ ≤ ‖gradient χ z‖ ^ 2
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) ha
  have hYoung : (∫ z, -((p.value z - 1) * J z)) ≤
      (∫ z, (1 / 2 : ℝ) * (χ z ^ 2 * ‖p.grad z‖ ^ 2) +
        2 * ((p.value z - 1) ^ 2 * ‖gradient χ z‖ ^ 2)) := by
    refine integral_mono_ae ?_ ((hself.const_mul _).add (hR.const_mul _)) (Eventually.of_forall fun z => ?_)
    · have hh := (huJ.sub hJ).neg
      change Integrable (fun z => -(p.value z * J z - J z)) at hh
      simpa only [sub_one_mul] using hh
    let a := ‖χ z‖ * ‖p.grad z‖
    let b := ‖p.value z - 1‖ * ‖gradient χ z‖
    have h₁ : -((p.value z - 1) * J z) ≤ 2 * a * b := by
      refine (neg_le_abs _).trans ?_
      simp only [J, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← Real.norm_eq_abs]
      have h := mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) (p.grad z) (gradient χ z))
        (show 0 ≤ ‖p.value z - 1‖ * (2 * ‖χ z‖) by positivity)
      convert h using 1 <;> dsimp [a, b] <;> ring
    refine h₁.trans ?_
    have hab := sq_nonneg (a - 2 * b)
    have ha : a ^ 2 = χ z ^ 2 * ‖p.grad z‖ ^ 2 := by simp [a, mul_pow, Real.norm_eq_abs]
    have hb : b ^ 2 = (p.value z - 1) ^ 2 * ‖gradient χ z‖ ^ 2 := by simp [b, mul_pow, Real.norm_eq_abs]
    nlinarith only [hab, ha, hb]
  rw [integral_neg, integral_add (hself.const_mul _) (hR.const_mul _),
    integral_const_mul, integral_const_mul] at hYoung
  linarith


section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private noncomputable abbrev FieldSpace (E : Type*) [NormedAddCommGroup E] :=
  Lp E 2 (volume : Measure ℂ)

private theorem weighted_memLp {A : ℂ → E →L[ℝ] E}
    (hA : AEStronglyMeasurable A (volume : Measure ℂ)) {B : ℝ}
    (hB : ∀ z, ‖A z‖ ≤ B) (g : FieldSpace E) :
    MemLp (fun z => A z (g z)) 2 volume := by
  have hc : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hm := hc.comp_aestronglyMeasurable (hA.prodMk (Lp.aestronglyMeasurable g))
  apply (Lp.memLp g).of_le_mul hm
  apply Eventually.of_forall
  intro z
  exact ((A z).le_opNorm (g z)).trans (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))

private noncomputable def weightedLp {A : ℂ → E →L[ℝ] E}
    (hA : AEStronglyMeasurable A (volume : Measure ℂ)) {B : ℝ}
    (hB : ∀ z, ‖A z‖ ≤ B) (g : FieldSpace E) : FieldSpace E :=
  (weighted_memLp hA hB g).toLp _

private theorem weightedLp_tendsto {A : ℂ → E →L[ℝ] E}
    (hA : AEStronglyMeasurable A (volume : Measure ℂ)) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z, ‖A z‖ ≤ B) {g : ℕ → FieldSpace E} {g₀ : FieldSpace E}
    (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n => weightedLp hA hB (g n)) atTop (𝓝 (weightedLp hA hB g₀)) := by
  have hd (p q : FieldSpace E) :
      ‖weightedLp hA hB p - weightedLp hA hB q‖ ≤ B * ‖p - q‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (weightedLp hA hB p) (weightedLp hA hB q),
      Lp.coeFn_sub p q, MemLp.coeFn_toLp (weighted_memLp hA hB p),
      MemLp.coeFn_toLp (weighted_memLp hA hB q)] with z h h' hp hq
    change weightedLp hA hB p z = A z (p z) at hp
    change weightedLp hA hB q z = A z (q z) at hq
    rw [h, h', Pi.sub_apply, Pi.sub_apply, hp, hq, ← map_sub]
    exact ((A z).le_opNorm (p z - q z)).trans
      (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul B
  rw [mul_zero] at hh
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hd _ _) hh

private theorem weighted_inner_eq_integral {A : ℂ → E →L[ℝ] E}
    (hA : AEStronglyMeasurable A (volume : Measure ℂ)) {B : ℝ} (hB : ∀ z, ‖A z‖ ≤ B)
    (g h : FieldSpace E) :
    ⟪g, weightedLp hA hB h⟫_ℝ = ∫ z, ⟪g z, A z (h z)⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (weighted_memLp hA hB h)] with z hz
  change weightedLp hA hB h z = _ at hz
  rw [hz]

private theorem weighted_inner_integrable {A : ℂ → E →L[ℝ] E}
    (hA : AEStronglyMeasurable A (volume : Measure ℂ)) {B : ℝ} (hB : ∀ z, ‖A z‖ ≤ B)
    (g h : FieldSpace E) :
    Integrable (fun z => ⟪g z, A z (h z)⟫_ℝ) := by
  apply (L2.integrable_inner g (weightedLp hA hB h)).congr
  filter_upwards [MemLp.coeFn_toLp (weighted_memLp hA hB h)] with z hz
  change weightedLp hA hB h z = _ at hz
  rw [hz]

private theorem weighted_inner_tendsto {A : ℂ → E →L[ℝ] E}
    (hA : AEStronglyMeasurable A (volume : Measure ℂ)) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z, ‖A z‖ ≤ B) {g h : ℕ → FieldSpace E} {g₀ h₀ : FieldSpace E}
    (hg : Tendsto g atTop (𝓝 g₀)) (hh : Tendsto h atTop (𝓝 h₀)) :
    Tendsto (fun n => ∫ z, ⟪g n z, A z (h n z)⟫_ℝ) atTop
      (𝓝 (∫ z, ⟪g₀ z, A z (h₀ z)⟫_ℝ)) := by
  simpa only [weighted_inner_eq_integral hA hB] using
    hg.inner (𝕜 := ℝ) (weightedLp_tendsto hA hB₀ hB hh)

private theorem set_sq_norm_tendsto {g : ℕ → FieldSpace E} {g₀ : FieldSpace E}
    (hg : Tendsto g atTop (𝓝 g₀)) {W : Set ℂ} (_hW : MeasurableSet W) :
    Tendsto (fun n => ∫ z in W, ‖g n z‖ ^ 2) atTop (𝓝 (∫ z in W, ‖g₀ z‖ ^ 2)) := by
  let R := LpToLpRestrictCLM ℂ E ℝ (volume : Measure ℂ) 2 W
  have h (f : FieldSpace E) : ‖R f‖ ^ 2 = ∫ z in W, ‖f z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ W f] with z hz
    rw [real_inner_self_eq_norm_sq, show R f z = f z from hz]
  simpa only [Function.comp_apply, h] using ((R.continuous.tendsto g₀).comp hg).norm.pow 2

end

private def perturb (V : ℂ → ℂ) (z : ℂ) : ℂ := z + V z

private theorem perturb_lower_dist {V : ℂ → ℂ} {c : ℝ≥0} (hV : LipschitzWith c V) (x y : ℂ) :
    (1 - (c : ℝ)) * dist x y ≤ dist (perturb V x) (perturb V y) := by
  have h := norm_add_le (perturb V x - perturb V y) (V y - V x)
  have he : perturb V x - perturb V y + (V y - V x) = x - y := by unfold perturb; abel
  rw [he, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, dist_comm (V y) (V x)] at h
  linarith [hV.dist_le_mul x y]

private theorem perturb_bijective {V : ℂ → ℂ} {c : ℝ≥0} (hc : c < 1) (hV : LipschitzWith c V) :
    Function.Bijective (perturb V) := by
  constructor
  · intro x y h
    have hp : 0 < 1 - (c : ℝ) := by exact_mod_cast (sub_pos.mpr (show (c : ℝ) < 1 by exact_mod_cast hc))
    have hz := perturb_lower_dist hV x y
    rw [h, dist_self] at hz
    exact dist_le_zero.mp ((nonpos_of_mul_nonpos_right hz hp))
  · intro y
    let f : ℂ → ℂ := fun z => y - V z
    have hL : LipschitzWith c f := by
      apply LipschitzWith.of_dist_le_mul
      intro x x'
      have he : dist (f x) (f x') = dist (V x) (V x') := by
        simp only [f, dist_eq_norm]
        rw [show y - V x - (y - V x') = -(V x - V x') by abel, norm_neg]
      rw [he]
      exact hV.dist_le_mul x x'
    let hC : ContractingWith c f := ⟨hc, hL⟩
    let x := hC.fixedPoint
    have hx : y - V x = x := hC.fixedPoint_isFixedPt
    exact ⟨x, by unfold perturb; exact (sub_eq_iff_eq_add.mp hx).symm⟩

private theorem perturb_inverse_lipschitz {V : ℂ → ℂ} {c : ℝ≥0} (hc : c < 1) (hV : LipschitzWith c V) :
    ∃ e : ℂ ≃ ℂ, (e : ℂ → ℂ) = perturb V ∧ Continuous e.symm := by
  let e := Equiv.ofBijective (perturb V) (perturb_bijective hc hV)
  refine ⟨e, rfl, ?_⟩
  have hp : 0 < 1 - (c : ℝ) := sub_pos.mpr (by exact_mod_cast hc)
  have hL : LipschitzWith ⟨(1 - (c : ℝ))⁻¹, inv_nonneg.mpr hp.le⟩ e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := perturb_lower_dist hV (e.symm x) (e.symm y)
    change (1 - (c : ℝ)) * dist (e.symm x) (e.symm y) ≤ dist (e (e.symm x)) (e (e.symm y)) at h
    rw [e.apply_symm_apply, e.apply_symm_apply] at h
    change dist (e.symm x) (e.symm y) ≤ (1 - (c : ℝ))⁻¹ * dist x y
    rwa [← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
  exact hL.continuous

private noncomputable def realTrace (A : ℂ →L[ℝ] ℂ) : ℝ := (A 1).re + (A Complex.I).im

private theorem realTrace_bound (A : ℂ →L[ℝ] ℂ) : |realTrace A| ≤ 2 * ‖A‖ := by
  unfold realTrace
  refine (abs_add_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add ((Complex.abs_re_le_norm _).trans (by simpa using A.le_opNorm 1))
    ((Complex.abs_im_le_norm _).trans (by simpa using A.le_opNorm Complex.I))

private theorem realDet_bound (A : ℂ →L[ℝ] ℂ) : |A.det| ≤ 2 * ‖A‖ ^ 2 := by
  have h₁ : ‖A 1‖ ≤ ‖A‖ := by simpa using A.le_opNorm 1
  have h₂ : ‖A Complex.I‖ ≤ ‖A‖ := by simpa using A.le_opNorm Complex.I
  rw [realDet_formula]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul, pow_two]
  exact add_le_add
    (mul_le_mul ((Complex.abs_re_le_norm _).trans h₁) ((Complex.abs_im_le_norm _).trans h₂)
      (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul ((Complex.abs_re_le_norm _).trans h₂) ((Complex.abs_im_le_norm _).trans h₁)
      (abs_nonneg _) (norm_nonneg _))

private theorem realDet_add_one (A : ℂ →L[ℝ] ℂ) :
    ((1 : ℂ →L[ℝ] ℂ) + A).det = 1 + realTrace A + A.det := by
  rw [realDet_formula, realDet_formula]
  simp [realTrace]
  ring


private theorem realTrace_add (A B : ℂ →L[ℝ] ℂ) :
    realTrace (A + B) = realTrace A + realTrace B := by
  simp [realTrace]
  ring

private theorem realTrace_smul (a : ℝ) (A : ℂ →L[ℝ] ℂ) :
    realTrace (a • A) = a * realTrace A := by
  simp [realTrace, Complex.smul_re, Complex.smul_im]
  ring

private theorem realTrace_smulRight (A : ℂ →L[ℝ] ℝ) (z : ℂ) :
    realTrace (A.smulRight z) = A z := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  unfold realTrace
  simp only [ContinuousLinearMap.smulRight_apply, Complex.smul_re, Complex.smul_im]
  conv_rhs => rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private noncomputable def divField (V : ℂ → ℂ) (z : ℂ) : ℝ :=
  realTrace (fderiv ℝ V z)


private noncomputable def quadraticVariation (A : ℂ →L[ℝ] ℂ) (g : ℂ) : ℝ :=
  realTrace A * ‖g‖ ^ 2 - 2 * ⟪g, A g⟫_ℝ

private theorem quadraticVariation_bound (A : ℂ →L[ℝ] ℂ) (g : ℂ) :
    |quadraticVariation A g| ≤ 4 * ‖A‖ * ‖g‖ ^ 2 := by
  have h₁ := realTrace_bound A
  have h₂ : |⟪g, A g⟫_ℝ| ≤ ‖A‖ * ‖g‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖g‖ * ‖A g‖ := norm_inner_le_norm (𝕜 := ℝ) g (A g)
      _ ≤ ‖g‖ * (‖A‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm g) (norm_nonneg _)
      _ = _ := by ring
  unfold quadraticVariation
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖g‖), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖g‖),
    mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℝ) ≤ 2)]

private theorem quadraticVariation_add (A B : ℂ →L[ℝ] ℂ) (g : ℂ) :
    quadraticVariation (A + B) g = quadraticVariation A g + quadraticVariation B g := by
  simp [quadraticVariation, realTrace_add, inner_add_right]
  ring

private theorem quadraticVariation_smul (t : ℝ) (A : ℂ →L[ℝ] ℂ) (g : ℂ) :
    quadraticVariation (t • A) g = t * quadraticVariation A g := by
  simp [quadraticVariation, realTrace_smul, real_inner_smul_right]
  ring

private theorem pullback_scalar_remainder {a b q j k l : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ l)
    (hℓ' : l ≤ 1 / 4) (hb : |b| ≤ 2 * l * a) (hq : 0 ≤ q ∧ q ≤ l ^ 2 * a)
    (hj : |j| ≤ 2 * l) (hk : |k| ≤ 2 * l ^ 2) :
    0 < 1 + j + k ∧ |(a + b + q) / (1 + j + k) - a - (b - j * a)| ≤
      40 * l ^ 2 * a := by
  have hlsq : l ^ 2 ≤ (1 / 4 : ℝ) * l := by nlinarith only [mul_le_mul_of_nonneg_right hℓ' hℓ]
  have hlsq' : l ^ 2 ≤ (1 / 16 : ℝ) := by nlinarith [hlsq]
  have hd : (3 / 8 : ℝ) ≤ 1 + j + k := by linarith [(abs_le.mp hj).1, (abs_le.mp hk).1]
  have hd' : 0 < 1 + j + k := by linarith
  refine ⟨hd', ?_⟩
  have hsum : |j + k| ≤ (5 / 2 : ℝ) * l :=
    (abs_add_le _ _).trans (by linarith)
  have he : (a + b + q) / (1 + j + k) - a - (b - j * a) =
      (q - k * a - (j + k) * b + j * (j + k) * a) / (1 + j + k) := by
    field_simp [hd'.ne']
    ring
  rw [he, abs_div, abs_of_pos hd', div_le_iff₀ hd']
  have h₁ : |k * a| ≤ 2 * l ^ 2 * a := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right hk ha
  have h₂ : |(j + k) * b| ≤ 5 * l ^ 2 * a := by
    rw [abs_mul]
    calc
      _ ≤ ((5 / 2 : ℝ) * l) * (2 * l * a) :=
        mul_le_mul hsum hb (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h₃ : |j * (j + k) * a| ≤ 5 * l ^ 2 * a := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha]
    calc
      _ ≤ (2 * l * ((5 / 2 : ℝ) * l)) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul hj hsum (abs_nonneg _) (by positivity)) ha
      _ = _ := by ring
  have h₄ : |q - k * a - (j + k) * b + j * (j + k) * a| ≤ 13 * l ^ 2 * a := by
    calc
      _ ≤ |q - k * a - (j + k) * b| + |j * (j + k) * a| := abs_add_le _ _
      _ ≤ (|q - k * a| + |(j + k) * b|) + |j * (j + k) * a| :=
        add_le_add_left (abs_sub _ _) _
      _ ≤ (|q| + |k * a| + |(j + k) * b|) + |j * (j + k) * a| :=
        add_le_add_left (add_le_add_left (abs_sub _ _) _) _
      _ ≤ _ := by rw [abs_of_nonneg hq.1]; linarith only [hq.2, h₁, h₂, h₃]
  have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ 40 * l ^ 2 * a by positivity)
  exact h₄.trans (by nlinarith only [h, mul_nonneg (sq_nonneg l) ha])

private theorem pullback_quadratic_close (H : ℂ →L[ℝ] ℂ) (g : ℂ) (hH : ‖H‖ ≤ 1 / 4) :
    0 < ((1 : ℂ →L[ℝ] ℂ) + H).det ∧
      |‖((1 : ℂ →L[ℝ] ℂ) + H).adjoint g‖ ^ 2 / ((1 : ℂ →L[ℝ] ℂ) + H).det -
        ‖g‖ ^ 2 + quadraticVariation H g| ≤ 40 * ‖H‖ ^ 2 * ‖g‖ ^ 2 := by
  have h₁ : |2 * ⟪g, H g⟫_ℝ| ≤ 2 * ‖H‖ * ‖g‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← Real.norm_eq_abs]
    calc
      _ ≤ 2 * (‖g‖ * ‖H g‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) g (H g)) (by norm_num)
      _ ≤ 2 * (‖g‖ * (‖H‖ * ‖g‖)) := by gcongr; exact H.le_opNorm g
      _ = _ := by ring
  have h₂ : ‖H.adjoint g‖ ^ 2 ≤ ‖H‖ ^ 2 * ‖g‖ ^ 2 := by
    rw [← mul_pow]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).2
    simpa using H.adjoint.le_opNorm g
  obtain ⟨hpos, h⟩ := pullback_scalar_remainder (a := ‖g‖ ^ 2)
    (b := 2 * ⟪g, H g⟫_ℝ) (q := ‖H.adjoint g‖ ^ 2) (sq_nonneg ‖g‖)
    (norm_nonneg H) hH h₁ ⟨sq_nonneg _, h₂⟩ (realTrace_bound H) (realDet_bound H)
  have hN : ‖((1 : ℂ →L[ℝ] ℂ) + H).adjoint g‖ ^ 2 =
      ‖g‖ ^ 2 + 2 * ⟪g, H g⟫_ℝ + ‖H.adjoint g‖ ^ 2 := by
    rw [map_add, adjoint_one, add_apply]
    have h : (1 : ℂ →L[ℝ] ℂ) g = g := rfl
    rw [h, norm_add_sq_real, adjoint_inner_right, real_inner_comm]
  rw [realDet_add_one, hN]
  refine ⟨hpos, ?_⟩
  convert h using 2 <;> unfold quadraticVariation <;> ring

private theorem gradient_comp_real {f : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hu : DifferentiableAt ℝ u (f z)) :
    gradient (u ∘ f) z = (fderiv ℝ f z).adjoint (gradient u (f z)) := by
  apply (toDual ℝ ℂ).injective
  ext w
  rw [toDual_gradient, (hu.hasFDerivAt.comp z hf.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, toDual_apply_apply, adjoint_inner_left, inner_gradient_left]


private theorem perturb_trial_support {W : ℂ → ℂ} (hW : tsupport W ⊆ unitDisk)
    {u : ℂ → ℝ} (hu : tsupport u ⊆ unitDisk) :
    tsupport (u ∘ perturb W) ⊆ unitDisk := by
  intro z hz
  by_contra hn
  have hw : W =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (hW h))
  have hU : u =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hn (hu h))
  have hv0 : u ∘ perturb W =ᶠ[𝓝 z] 0 := by
    filter_upwards [hw, hU] with y hy hy'
    simpa [Function.comp_def, perturb, hy] using hy'
  exact (notMem_tsupport_iff_eventuallyEq.mpr hv0) hz

private theorem perturb_fderiv {W : ℂ → ℂ} (hW : Differentiable ℝ W) (z : ℂ) :
    fderiv ℝ (perturb W) z = 1 + fderiv ℝ W z :=
  ((hasFDerivAt_id z).add (hW z).hasFDerivAt).fderiv

private theorem pullback_point_bound {H A : ℂ →L[ℝ] ℂ} {t B ε : ℝ}
    (ht : 0 < t) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hH : ‖H‖ ≤ t * B)
    (htB : t * B ≤ 1 / 4) (hcl : ‖H + t • A‖ ≤ ε * t) (g : ℂ) :
    ‖((1 : ℂ →L[ℝ] ℂ) + H).adjoint g‖ ^ 2 / ((1 : ℂ →L[ℝ] ℂ) + H).det ≤
      (1 + 4 * ε * t + 40 * (t * B) ^ 2) * ‖g‖ ^ 2 + t * quadraticVariation A g := by
  have hR := (abs_le.mp (pullback_quadratic_close H g (hH.trans htB)).2).2
  have h₁ : -(quadraticVariation H g) ≤ t * quadraticVariation A g + 4 * ε * t * ‖g‖ ^ 2 := by
    have h := (abs_le.mp (quadraticVariation_bound (H + t • A) g)).1
    rw [quadraticVariation_add, quadraticVariation_smul] at h
    have hh : 4 * ‖H + t • A‖ * ‖g‖ ^ 2 ≤ 4 * ε * t * ‖g‖ ^ 2 := by
      rw [mul_assoc 4 ε t]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcl (by norm_num)) (sq_nonneg _)
    linarith
  have h₂ : 40 * ‖H‖ ^ 2 * ‖g‖ ^ 2 ≤ 40 * (t * B) ^ 2 * ‖g‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht.le hB)).2 hH) (by norm_num)) (sq_nonneg _)
  linarith only [hR, h₁, h₂]

private noncomputable def variationMatrix (V : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  divField V z • (1 : ℂ →L[ℝ] ℂ) - 2 • fderiv ℝ V z

private theorem variationMatrix_inner (V : ℂ → ℂ) (z g : ℂ) :
    ⟪g, variationMatrix V z g⟫_ℝ = quadraticVariation (fderiv ℝ V z) g := by
  unfold variationMatrix quadraticVariation
  have h₁ : (1 : ℂ →L[ℝ] ℂ) g = g := rfl
  simp only [sub_apply, smul_apply, h₁, divField, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp [two_nsmul, inner_add_right, two_mul]

private theorem variationMatrix_continuous {V : ℂ → ℂ} (hV : ContDiff ℝ 1 V) :
    Continuous (variationMatrix V) := by
  have hD := hV.continuous_fderiv one_ne_zero
  have hT : Continuous (divField V) := by
    unfold divField realTrace
    exact (Complex.continuous_re.comp (hD.clm_apply continuous_const)).add
      (Complex.continuous_im.comp (hD.clm_apply continuous_const))
  exact (hT.smul continuous_const).sub (continuous_const.smul hD)

private theorem variationMatrix_bounded {V : ℂ → ℂ} (hV : ContDiff ℝ 1 V)
    (hS : tsupport V ⊆ unitDisk) : ∃ B ≥ (0 : ℝ), ∀ z, ‖variationMatrix V z‖ ≤ B := by
  have hC : HasCompactSupport V := compact_support_in_disk hS
  have hD (z : ℂ) (hz : z ∉ tsupport V) : fderiv ℝ V z = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]
    simp
  obtain ⟨B, hB⟩ := (hC.image (variationMatrix_continuous hV)).isBounded.exists_norm_le
  refine ⟨max 0 B, le_max_left .., fun z => ?_⟩
  by_cases hz : z ∈ tsupport V
  · exact (hB _ (mem_image_of_mem _ hz)).trans (le_max_right ..)
  · simp [variationMatrix, divField, realTrace, hD z hz]

private theorem dirichlet_limit_variation_bound {K L : Set ℂ} (p : DirichletLimit L)
    {W V : ℂ → ℂ} (hW : ContDiff ℝ 1 W) (hV : ContDiff ℝ 1 V)
    (hWS : tsupport W ⊆ unitDisk) (hVS : tsupport V ⊆ unitDisk)
    (hKL : MapsTo (perturb W) K L)
    (e : ℂ ≃ ℂ) (he : (e : ℂ → ℂ) = perturb W)
    {t B ε : ℝ} (ht : 0 < t) (hB : 0 ≤ B) (hε : 0 ≤ ε) (htB : t * B ≤ 1 / 4)
    (hB' : ∀ x, ‖fderiv ℝ W x‖ ≤ t * B)
    (hcl : ∀ y, ‖fderiv ℝ W (e.symm y) + t • fderiv ℝ V y‖ ≤ ε * t) :
    cap K ≤ (1 + 4 * ε * t + 40 * (t * B) ^ 2) * cap L +
      t * ∫ y, quadraticVariation (fderiv ℝ V y) (p.grad y) := by
  let f := perturb W
  have hf : ContDiff ℝ 1 f := contDiff_id.add hW
  have hEq (x : ℂ) : fderiv ℝ f x = 1 + fderiv ℝ W x := perturb_fderiv (hW.differentiable one_ne_zero) x
  let H : ℂ → ℂ →L[ℝ] ℂ := fun y => fderiv ℝ W (e.symm y)
  let D : ℝ := 1 + 4 * ε * t + 40 * (t * B) ^ 2
  let Q : ℂ → ℂ → ℝ := fun y g => ‖((1 : ℂ →L[ℝ] ℂ) + H y).adjoint g‖ ^ 2 /
    ((1 : ℂ →L[ℝ] ℂ) + H y).det
  have hH (y : ℂ) : 0 < ((1 : ℂ →L[ℝ] ℂ) + H y).det :=
    (pullback_quadratic_close _ 0 ((hB' (e.symm y)).trans htB)).1
  have heI : Function.Injective f := by
    change Function.Injective (perturb W)
    rw [← he]
    exact e.injective
  have heS : Function.Surjective f := by
    change Function.Surjective (perturb W)
    rw [← he]
    exact e.surjective
  have heU : f '' (univ : Set ℂ) = univ :=
    Set.eq_univ_of_forall (fun y => by obtain ⟨x, hx⟩ := heS y; exact ⟨x, mem_univ _, hx⟩)
  obtain ⟨M, hM, hMb⟩ := variationMatrix_bounded hV hVS
  have hMc := (variationMatrix_continuous hV).aestronglyMeasurable (μ := (volume : Measure ℂ))
  let g : ℕ → GradientSpace := p.trialGradient
  have hg : Tendsto g atTop (𝓝 p.grad) := p.grad_limit
  have hT := weighted_inner_tendsto hMc hM hMb hg hg
  simp_rw [variationMatrix_inner] at hT
  have hE (w : GradientSpace) : (∫ z, ‖w z‖ ^ 2) = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hl := ((hg.norm.pow 2).const_mul D).add (hT.const_mul t)
  rw [p.energy] at hl
  apply ge_of_tendsto hl
  apply Eventually.of_forall
  intro n
  let u := p.trial n
  let v := u ∘ f
  have hu := (p.plateau n).smooth
  have hv : ContDiff ℝ 1 v := hu.comp hf
  have hvS : tsupport v ⊆ unitDisk := perturb_trial_support hWS (p.plateau n).inside
  have hcap := cap_le_trial (K := K) hv hvS (fun z hz =>
    ((p.plateau n).onK _ (hKL hz)).self_of_nhds.ge)
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
    MeasurableSet.univ (f' := fderiv ℝ f) (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    heI.injOn (fun y => Q y (gradient u y))
  rw [heU, setIntegral_univ, setIntegral_univ] at hcv
  have hpoint (x : ℂ) :
      |(fderiv ℝ f x).det| • Q (f x) (gradient u (f x)) = ‖fderiv ℝ v x‖ ^ 2 := by
    have hef : e.symm (f x) = x := by
      change e.symm (perturb W x) = x
      rw [← he]
      exact e.symm_apply_apply x
    have hd : 0 < (fderiv ℝ f x).det := by simpa only [hEq, H, hef] using hH (f x)
    dsimp only [Q, H]
    rw [hef, ← hEq, abs_of_pos hd, smul_eq_mul, ← gradient_norm_eq,
      gradient_comp_real (hf.differentiable one_ne_zero x) (hu.differentiable one_ne_zero (f x))]
    field_simp [hd.ne']
    rfl
  simp_rw [hpoint] at hcv
  have huG : g n =ᵐ[(volume : Measure ℂ)] gradient u := MemLp.coeFn_toLp _
  have hcv' : (∫ x, Q x (g n x)) = ∫ x, ‖fderiv ℝ v x‖ ^ 2 := by
    rw [← hcv]
    exact integral_congr_ae (by filter_upwards [huG] with x hx; rw [hx])
  refine hcap.trans ?_
  rw [← hcv', ← hE (g n), ← integral_const_mul, ← integral_const_mul]
  have hI : Integrable (fun y => ‖g n y‖ ^ 2) :=
    gradientSpace_sq_integrable (g n)
  have hQ : Integrable (fun y => quadraticVariation (fderiv ℝ V y) (g n y)) := by
    simp_rw [← variationMatrix_inner]
    exact weighted_inner_integrable hMc hMb (g n) (g n)
  have hUp (y : ℂ) : Q y (g n y) ≤ D * ‖g n y‖ ^ 2 + t * quadraticVariation (fderiv ℝ V y) (g n y) :=
    pullback_point_bound ht hB hε (hB' (e.symm y)) htB (hcl y) (g n y)
  have hQI : Integrable (fun y => Q y (g n y)) := by
    refine Integrable.congr ?_ (huG.mono (fun y hy => congrArg (Q y) hy.symm))
    have hJi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure ℂ)
      MeasurableSet.univ (f' := fderiv ℝ f)
      (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      heI.injOn (fun y => Q y (gradient u y))
    simp only [heU, integrableOn_univ, hpoint] at hJi
    have hg := gradient_memLp hv (compact_support_in_disk hvS)
    apply hJi.mpr
    simpa only [gradient_norm_eq] using (memLp_two_iff_integrable_sq_norm hg.1).mp hg
  rw [← integral_add (hI.const_mul D) (hQ.const_mul t)]
  exact integral_mono hQI ((hI.const_mul D).add (hQ.const_mul t)) hUp


private theorem DirichletLimit.collar_value_energy {K : Set ℂ} (p : DirichletLimit K)
    {x d : ℂ} {r l : ℝ} (hl : 0 ≤ l) (hd : ‖d‖ = 1)
    (hzero : ∀ z ∈ Metric.ball x r, z + (l : ℂ) * d ∉ Metric.ball 0 1) :
    (∫ z in Metric.ball x r, p.value z ^ 2) ≤ l ^ 2 *
      ∫ z in Metric.ball x (r + l), ‖p.grad z‖ ^ 2 := by
  let U : ℕ → FunctionSpace := p.trialValue
  let G : ℕ → GradientSpace := p.trialGradient
  have hU := set_sq_norm_tendsto p.value_limit Metric.isOpen_ball.measurableSet
    (W := Metric.ball x r)
  have hG := set_sq_norm_tendsto p.grad_limit Metric.isOpen_ball.measurableSet
    (W := Metric.ball x (r + l))
  have hlims := hG.const_mul (l ^ 2)
  have hUs : Tendsto (fun n => ∫ z in Metric.ball x r, U n z ^ 2) atTop
      (𝓝 (∫ z in Metric.ball x r, p.value z ^ 2)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hU
  refine le_of_tendsto_of_tendsto hUs hlims (Eventually.of_forall fun n => ?_)
  have hr := translated_trial_energy (p.plateau n).smooth
    (compact_support_in_disk (p.plateau n).inside)
    (D := Metric.ball x r) (E := Metric.ball x (r + l))
    Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hl hd (fun z hz =>
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hzero z hz ((p.plateau n).inside h))).self_of_nhds)
    (fun t ht z hz => by
      have hh := norm_add_le (z - x) ((t : ℂ) * d)
      rw [show z - x + (t : ℂ) * d = z + (t : ℂ) * d - x by abel,
        norm_mul, hd, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] at hh
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      linarith [ht.2])
  have hUe : U n =ᵐ[(volume : Measure ℂ)] p.trial n := MemLp.coeFn_toLp _
  have hGe : G n =ᵐ[(volume : Measure ℂ)] gradient (p.trial n) := MemLp.coeFn_toLp _
  have hu : (∫ z in Metric.ball x r, U n z ^ 2) = ∫ z in Metric.ball x r, p.trial n z ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hUe] with z hz
    rw [hz]
  have hg : (∫ z in Metric.ball x (r + l), ‖G n z‖ ^ 2) =
      ∫ z in Metric.ball x (r + l), ‖fderiv ℝ (p.trial n) z‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hGe] with z hz
    rw [hz, gradient_norm_eq]
  change (∫ z in Metric.ball x r, U n z ^ 2) ≤ l ^ 2 * ∫ z in Metric.ball x (r + l), ‖G n z‖ ^ 2
  rwa [hu, hg]


private theorem DirichletLimit.kernel_value_eq {K : Set ℂ} (p : DirichletLimit K) (hK : IsClosed K)
    {U : ℂ → ℝ} (hU : HarmonicOnNhd U (exterior K)) (ha : U =ᵐ[(volume : Measure ℂ)] p.value)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hD : Metric.closedBall z (3 * r) ⊆ exterior K) :
    scalarConvolution p.value (radialKernel r) z = U z := by
  let E := Metric.ball z (r / 4)
  have he : E ⊆ exterior K :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hD
  have hL : LocallyIntegrable p.value (volume : Measure ℂ) := (Lp.memLp p.value).locallyIntegrable (by norm_num)
  have hc : Continuous (scalarConvolution p.value (radialKernel r)) :=
    (convolution_contDiff_two hL (radialKernel_smooth r) (radialKernel_compact hr)).continuous
  have hh : ∀ᵐ y ∂(volume : Measure ℂ), y ∈ E →
      scalarConvolution p.value (radialKernel r) y = U y := by
    filter_upwards [radialKernel_approx hL, ha] with y hy heq hyB
    have hlim : Tendsto (fun s => scalarConvolution p.value (radialKernel s) y)
        (𝓝[>] (0 : ℝ)) (𝓝 (p.value y)) := by
      simp_rw [scalarConvolution_apply, mul_comm (p.value _)]
      exact hy
    have hevent : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        scalarConvolution p.value (radialKernel s) y = scalarConvolution p.value (radialKernel r) y := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < r / 8 by positivity))] with s hs₀ hs
      apply radial_convolutions_eq hL p.weakly_harmonic hs₀ hr
      intro x hx
      apply hD
      rw [Metric.mem_closedBall] at hx ⊢
      have hyb : dist y z < r / 4 := hyB
      have hs' : s < r / 8 := hs
      linarith [dist_triangle x y z]
    rw [heq]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hevent.mono fun _ h => h.symm)) hlim
  exact eqOn_of_continuousOn_of_ae_eq Metric.isOpen_ball hc.continuousOn
    (hU.contDiffOn.continuousOn.mono he) hh (Metric.mem_ball_self (by positivity))

private noncomputable def kernelConstant : ℝ :=
  4 / (Real.pi * Real.smoothTransition (3 / 4))

private theorem kernelConstant_pos : 0 < kernelConstant := by
  unfold kernelConstant
  exact div_pos (by norm_num) (mul_pos Real.pi_pos (Real.smoothTransition.pos_of_pos (by norm_num)))

private theorem radialKernel_upper {r : ℝ} (hr : 0 < r) (z : ℂ) :
    radialKernel r z ≤ kernelConstant / r ^ 2 := by
  have hM := radialMass_lower hr
  have he : Real.smoothTransition (3 / 4) * (Real.pi * (r / 2) ^ 2) = r ^ 2 / kernelConstant := by
    unfold kernelConstant
    field_simp [Real.pi_ne_zero, (Real.smoothTransition.pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4)).ne']
    <;> ring
  unfold radialKernel
  have hh := (div_le_div_iff_of_pos_right (radialMass_pos hr)).2 (radialWeight_le_one r z)
  refine hh.trans ?_
  rw [he] at hM
  apply (div_le_iff₀ (radialMass_pos hr)).2
  have hb := (div_le_iff₀ kernelConstant_pos).1 hM.2
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sq_pos_of_ne_zero hr.ne')).2 (by simpa [mul_comm] using hb)

private theorem DirichletLimit.point_value_energy {K : Set ℂ} (p : DirichletLimit K) (hK : IsClosed K)
    {U : ℂ → ℝ} (hU : HarmonicOnNhd U (exterior K)) (ha : U =ᵐ[(volume : Measure ℂ)] p.value)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hD : Metric.closedBall z (3 * r) ⊆ exterior K) :
    U z ^ 2 ≤ kernelConstant / r ^ 2 * ∫ w in Metric.ball z r, p.value w ^ 2 := by
  let k : ℂ → ℝ := fun w => radialKernel r (z - w)
  let a := U z
  let C := kernelConstant / r ^ 2
  have hk : Continuous k := (radialKernel_smooth r).continuous.comp (continuous_const.sub continuous_id)
  have hks (w : ℂ) (hw : k w ≠ 0) : w ∈ Metric.ball z r := by
    have h := radialKernel_support hr hw
    rwa [Metric.mem_ball, dist_zero_right, norm_sub_rev, ← dist_eq_norm] at h
  have hkc : HasCompactSupport k :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z r)
      (fun w hw => Metric.ball_subset_closedBall (hks w hw))
  have hnon (w : ℂ) : 0 ≤ k w := div_nonneg (radialWeight_nonneg _ _) (radialMass_pos hr).le
  have hkb (w : ℂ) : k w ≤ C := radialKernel_upper hr _
  have hK1 : (∫ w, k w) = 1 := radialKernel_integral_sub hr z
  have huK : (∫ w, p.value w * k w) = a := p.kernel_value_eq hK hU ha hr hD
  have hI := integrable_l2_mul_test p.value hk hkc
  have hiK : Integrable k (volume : Measure ℂ) := hk.integrable_of_hasCompactSupport hkc
  have hU2 : Integrable (fun w => p.value w ^ 2) := (Lp.memLp p.value).integrable_sq
  have hI2 : Integrable (fun w => p.value w ^ 2 * k w) := by
    apply (hU2.mul_const C).mono'
      (((Lp.aestronglyMeasurable p.value).pow 2).mul hk.aestronglyMeasurable)
    apply Eventually.of_forall
    intro w
    change ‖p.value w ^ 2 * k w‖ ≤ p.value w ^ 2 * C
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hnon w))]
    exact mul_le_mul_of_nonneg_left (hkb w) (sq_nonneg _)
  have hM := integral_mono ((hI.const_mul (2*a)).sub (hiK.const_mul (a^2))) hI2
    (fun w => show (2*a) * (p.value w * k w) - a^2 * k w ≤ p.value w ^ 2 * k w by
      nlinarith only [mul_nonneg (sq_nonneg (p.value w - a)) (hnon w)])
  rw [integral_sub' (hI.const_mul (2*a)) (hiK.const_mul (a^2)),
    integral_const_mul, integral_const_mul, huK, hK1, mul_one] at hM
  have hb : a ^ 2 ≤ ∫ w, p.value w ^ 2 * k w := by nlinarith only [hM]
  refine hb.trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball z r)
    (f := fun w => p.value w ^ 2 * k w) (fun w hw => by rw [not_ne_iff.mp (fun hn => hw (hks w hn)), mul_zero]),
    ← integral_const_mul]
  apply setIntegral_mono_on hI2.integrableOn (hU2.const_mul C).integrableOn Metric.isOpen_ball.measurableSet
  intro w _
  have h := mul_le_mul_of_nonneg_left (hkb w) (sq_nonneg (p.value w))
  simpa only [mul_comm] using h

private theorem DirichletLimit.outer_energy_small {K : Set ℂ} (p : DirichletLimit K) :
    Tendsto (fun d : ℝ => ∫ z in {z | 1 - 4 * d < ‖z‖}, ‖p.grad z‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  let F : ℂ → ℝ := fun z => ‖p.grad z‖ ^ 2
  let S : ℝ → Set ℂ := fun d => {z | 1 - 4 * d < ‖z‖}
  have hFi : Integrable F := gradientSpace_sq_integrable p.grad
  have hS (d : ℝ) : MeasurableSet (S d) :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  change Tendsto (fun d : ℝ => ∫ z in S d, F z) (𝓝[>] (0 : ℝ)) (𝓝 0)
  simp_rw [← integral_indicator (hS _)]
  suffices hlim : Tendsto (fun d => ∫ z, (S d).indicator F z) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ _ : ℂ, (0 : ℝ))) by simpa only [integral_zero] using hlim
  refine tendsto_integral_filter_of_dominated_convergence F ?_ ?_ hFi ?_
  · exact Eventually.of_forall fun d => (hFi.aestronglyMeasurable.indicator (hS d))
  · apply Eventually.of_forall
    intro d
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ S d <;> simp [hz, F, Real.norm_eq_abs]
  · filter_upwards [p.grad_ae] with z hg
    apply tendsto_const_nhds.congr'
    by_cases hz : ‖z‖ < 1
    · have hp : 0 < (1 - ‖z‖) / 4 := by linarith
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with d hd
      have hd' : d < (1 - ‖z‖) / 4 := hd
      have hc : z ∉ S d := by unfold S; simp only [mem_setOf_eq, not_lt]; linarith
      simp [hc]
    · have hd : z ∉ exterior K := fun h => hz (by simpa [Metric.mem_ball] using h.1)
      have he : F z = 0 := by simp [F, hg hd]
      exact Eventually.of_forall fun d => by by_cases h : z ∈ S d <;> simp [h, he]

private theorem DirichletLimit.outer_value_bound {K : Set ℂ} (p : DirichletLimit K) (hK : IsClosed K)
    {U : ℂ → ℝ} (hU : HarmonicOnNhd U (exterior K)) (ha : U =ᵐ[(volume : Measure ℂ)] p.value)
    {z : ℂ} (hz₀ : 0 < ‖z‖) (hz₁ : ‖z‖ < 1)
    (hD : Metric.closedBall z (3 * ((1 - ‖z‖) / 8)) ⊆ exterior K) :
    U z ^ 2 ≤ (256 * kernelConstant) *
      (∫ w in {w : ℂ | 1 - 4 * (1 - ‖z‖) < ‖w‖}, ‖p.grad w‖ ^ 2) := by
  let d := 1 - ‖z‖
  let r := d / 8
  let e : ℂ := z / (‖z‖ : ℂ)
  have hd : 0 < d := sub_pos.mpr hz₁
  have hr : 0 < r := by dsimp [r]; positivity
  have he : ‖e‖ = 1 := by
    rw [show e = z / (‖z‖ : ℂ) from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hz₀, div_self hz₀.ne']
  have hze : (‖z‖ : ℂ) * e = z := by
    change (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z
    rw [mul_div_cancel₀]
    exact_mod_cast hz₀.ne'
  have hzero (w : ℂ) (hw : w ∈ Metric.ball z r) :
      w + (((2 * d : ℝ) : ℂ) * e) ∉ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right, not_lt]
    let q := (((2 * d : ℝ) : ℂ) * e)
    have hN : ‖z + q‖ = 1 + d := by
      dsimp [q]
      rw [← hze, ← add_mul, ← Complex.ofReal_add, norm_mul, he, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      dsimp [d]
      ring
    have hX := norm_add_le (w + q) (z - w)
    rw [show w + q + (z - w) = z + q by abel, hN, norm_sub_rev] at hX
    have hw' : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    dsimp [r] at hw'
    linarith
  have hc := p.collar_value_energy (x := z) (r := r) (l := 2 * d) (by positivity) he hzero
  have hUq := p.point_value_energy hK hU ha hr hD
  have hSub : Metric.ball z (r + 2 * d) ⊆ {w : ℂ | 1 - 4 * d < ‖w‖} := by
    intro w hw
    have hh : ‖w - z‖ < r + 2 * d := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hT := norm_add_le w (z - w)
    rw [show w + (z - w) = z by abel, norm_sub_rev] at hT
    change 1 - 4 * d < ‖w‖
    dsimp [r] at hh
    dsimp [d] at *
    linarith
  have hI := gradientSpace_sq_integrable p.grad
  have hE : (∫ w in Metric.ball z (r + 2 * d), ‖p.grad w‖ ^ 2) ≤
      ∫ w in {w : ℂ | 1 - 4 * d < ‖w‖}, ‖p.grad w‖ ^ 2 :=
    setIntegral_mono_set hI.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hw => hSub hw)
  have hkc := kernelConstant_pos
  refine hUq.trans ((mul_le_mul_of_nonneg_left hc (div_nonneg hkc.le (sq_nonneg _))).trans ?_)
  rw [← mul_assoc, show kernelConstant / r ^ 2 * (2 * d) ^ 2 = 256 * kernelConstant by
    dsimp [r]; field_simp [hd.ne']; ring]
  exact mul_le_mul_of_nonneg_left hE (by positivity)

private theorem DirichletLimit.uniform_small_outer {K : Set ℂ} (p : DirichletLimit K) (hK : IsClosed K)
    {U : ℂ → ℝ} (hU : HarmonicOnNhd U (exterior K)) (ha : U =ᵐ[(volume : Measure ℂ)] p.value)
    {R : ℝ} (hR₀ : 0 ≤ R) (hR₁ : R < 1) (hRK : ∀ z ∈ K, ‖z‖ ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T < (1 : ℝ), ∀ z : ℂ, T < ‖z‖ → ‖z‖ < 1 → |U z| < ε := by
  let M := 256 * kernelConstant
  have hM : 0 < M := mul_pos (by norm_num) kernelConstant_pos
  have htop := (tendsto_order.1 p.outer_energy_small).2 (ε ^ 2 / M) (by positivity)
  obtain ⟨r, hr, hloc⟩ := Metric.mem_nhdsWithin_iff.mp htop
  let T := max ((R + 1) / 2) (1 - r)
  have hT : T < 1 := by dsimp [T]; apply max_lt <;> linarith
  refine ⟨T, hT, fun z hz hzb => ?_⟩
  have hz' := (max_lt_iff.mp hz).1
  have hd : 0 < 1 - ‖z‖ := sub_pos.mpr hzb
  have hD : Metric.closedBall z (3 * ((1 - ‖z‖) / 8)) ⊆ exterior K := by
    intro w hw
    have hw' : ‖w - z‖ ≤ 3 * ((1 - ‖z‖) / 8) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hb₁ := norm_add_le z (w - z)
    have hb₂ := norm_add_le w (z - w)
    rw [show z + (w - z) = w by abel] at hb₁
    rw [show w + (z - w) = z by abel, norm_sub_rev] at hb₂
    exact ⟨by simp only [Metric.mem_ball, dist_zero_right]; linarith,
      fun h => by linarith [hRK w h]⟩
  have hG := p.outer_value_bound hK hU ha (by linarith) hzb hD
  have hloc' := hloc (show 1 - ‖z‖ ∈ Metric.ball (0 : ℝ) r ∩ Ioi (0 : ℝ) by
    refine ⟨?_, hd⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
    linarith [(max_lt_iff.mp hz).2])
  have he : (∫ w in {w : ℂ | 1 - 4 * (1 - ‖z‖) < ‖w‖}, ‖p.grad w‖ ^ 2) < ε ^ 2 / M := hloc'
  have hE := (lt_div_iff₀ hM).mp he
  have hsq : U z ^ 2 < ε ^ 2 := hG.trans_lt (by simpa only [M, mul_comm] using hE)
  apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
  simpa only [sq_abs] using hsq


private theorem nested_linearization {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ 2 F)
    (h0 : ∀ z, F (0, z) = 0) (hFS : ∀ t, tsupport (fun z => F (t, z)) ⊆ unitDisk)
    {V : ℂ → ℂ} (hV : ContDiff ℝ 1 V) (hVS : tsupport V ⊆ unitDisk)
    (hTime : ∀ z, timeDerivative F (0, z) = -V z) :
    ∃ B ≥ (0 : ℝ), ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ e : ℂ ≃ ℂ, (e : ℂ → ℂ) = perturb (fun z => F (t, z)) ∧ Continuous e.symm ∧
        t * B ≤ 1 / 4 ∧ (∀ x, ‖fderiv ℝ (fun z => F (t, z)) x‖ ≤ t * B) ∧
        ∀ y, ‖fderiv ℝ (fun z => F (t, z)) (e.symm y) + t • fderiv ℝ V y‖ ≤ ε * t := by
  let C : Set ℂ := Metric.closedBall 0 1
  have hC : IsCompact C := isCompact_closedBall _ _
  have hD : unitDisk ⊆ C := Metric.ball_subset_closedBall
  let D := fun p : ℝ × ℂ => fderiv ℝ (fun x => timeDerivative F (p.1, x)) p.2
  have htF := timeDerivative_contDiff hF
  have hD' : Continuous D := by
    have he : D = rightDerivative (timeDerivative F) := by
      funext p
      exact rightDerivative_eq (htF.differentiable one_ne_zero) p.1 p.2
    rw [he]
    exact rightDerivative_continuous htF
  have hD0 (x : ℂ) : D (0, x) = -fderiv ℝ V x := by
    have he : (fun z => timeDerivative F (0, z)) = fun z => -V z := funext hTime
    change fderiv ℝ (fun z => timeDerivative F (0, z)) x = _
    rw [he]
    exact ((hV.differentiable one_ne_zero x).hasFDerivAt.neg).fderiv
  have rD0 (x : ℂ) : rightDerivative F (0, x) = 0 := by
    rw [← rightDerivative_eq (hF.differentiable (by norm_num)) 0 x, funext h0]
    simp
  obtain ⟨B0, hB0, hBV⟩ := global_fderiv_bound hV (compact_support_in_disk hVS)
  let B := B0 + 1
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨B, hB.le, fun ε hε => ?_⟩
  obtain ⟨d, hd, hlin⟩ := uniform_slice_linearization hC hD'
    (mixedDerivative_eq hF) (fun x _ => rD0 x) (lt_min (by norm_num) (half_pos hε) : 0 < min 1 (ε / 2))
  have hVC := ((compact_support_in_disk hVS).fderiv ℝ).uniformContinuous_of_continuous
    (hV.continuous_fderiv one_ne_zero)
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.1 hVC (ε / 2) (half_pos hε)
  obtain ⟨b, hb, _, hsmall⟩ := uniform_at_parameter hC hF.continuous 0 (half_pos hδ)
  have htB' : ∀ᶠ t : ℝ in 𝓝[>] 0, t * B < 1 / 4 :=
    nhdsWithin_le_nhds (show ∀ᶠ t : ℝ in 𝓝 0, t * B < 1 / 4 from
      (continuous_id.mul continuous_const).continuousAt (Iio_mem_nhds (by norm_num)))
  filter_upwards [Ioc_mem_nhdsGT hd, Ioc_mem_nhdsGT hb, htB'] with t ht ht' htB
  have htB : t * B ≤ 1 / 4 := htB.le
  let W := fun x => F (t, x)
  have hW : ContDiff ℝ 1 W := (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp
    (contDiff_const.prodMk contDiff_id)
  have hEx (x : ℂ) (hx : x ∉ C) : W =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hD (hFS t h)))
  have hVx (x : ℂ) (hx : x ∉ C) : fderiv ℝ V x = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hD (hVS h)))).fderiv_eq]
    simp
  have hDx (x : ℂ) (hx : x ∉ C) : fderiv ℝ W x = 0 := by
    rw [(hEx x hx).fderiv_eq]
    simp
  have hclose (x : ℂ) : ‖fderiv ℝ W x + t • fderiv ℝ V x‖ ≤ min 1 (ε / 2) * t := by
    by_cases hx : x ∈ C
    · have he := hlin t ht x hx
      rw [← rightDerivative_eq (hF.differentiable (by norm_num)) t x, hD0, smul_neg, sub_neg_eq_add] at he
      exact he
    · simp only [hDx x hx, hVx x hx, smul_zero, add_zero, norm_zero]
      exact mul_nonneg (le_min zero_le_one (half_pos hε).le) ht.1.le
  have hWB (x : ℂ) : ‖fderiv ℝ W x‖ ≤ t * B := by
    have h := norm_add_le (fderiv ℝ W x + t • fderiv ℝ V x) (-(t • fderiv ℝ V x))
    rw [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le] at h
    have hc := (hclose x).trans (mul_le_mul_of_nonneg_right (min_le_left ..) ht.1.le)
    have hb := mul_le_mul_of_nonneg_left (hBV x) ht.1.le
    dsimp [B]
    linarith
  have hWsmall (x : ℂ) : ‖W x‖ ≤ δ / 2 := by
    by_cases hx : x ∈ C
    · have h := hsmall t (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht'.2) x hx
      simpa only [h0, sub_zero] using h
    · have h : W x = (0 : ℂ) := (hEx x hx).self_of_nhds
      rw [h, norm_zero]
      exact (half_pos hδ).le
  let c : ℝ≥0 := ⟨t * B, mul_nonneg ht.1.le hB.le⟩
  have hc : c < 1 := by exact_mod_cast (show t * B < 1 by linarith)
  have hWL : LipschitzWith c W := lipschitzWith_of_nnnorm_fderiv_le
    (hW.differentiable one_ne_zero) hWB
  obtain ⟨e, he, he'⟩ := perturb_inverse_lipschitz hc hWL
  refine ⟨e, he, he', htB, hWB, fun y => ?_⟩
  let x := e.symm y
  have hxy : x + W x = y := by
    change perturb W (e.symm y) = y
    rw [← he, Equiv.apply_symm_apply]
  have hdist : dist y x < δ := by
    rw [dist_eq_norm, ← hxy, add_sub_cancel_left]
    exact (hWsmall x).trans_lt (half_lt_self hδ)
  have hdiff := hmod hdist
  rw [dist_eq_norm] at hdiff
  have hc₁ := (hclose x).trans (mul_le_mul_of_nonneg_right (min_le_right ..) ht.1.le)
  calc
    _ = ‖(fderiv ℝ W x + t • fderiv ℝ V x) +
          t • (fderiv ℝ V y - fderiv ℝ V x)‖ := by congr 1; rw [smul_sub]; abel
    _ ≤ ‖fderiv ℝ W x + t • fderiv ℝ V x‖ + ‖t • (fderiv ℝ V y - fderiv ℝ V x)‖ :=
      norm_add_le _ _
    _ ≤ ε * t := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      linarith [mul_le_mul_of_nonneg_left hdiff.le ht.1.le]

private noncomputable def energyVariation {L : Set ℂ} (p : DirichletLimit L) (V : ℂ → ℂ) : ℝ :=
  ∫ y, quadraticVariation (fderiv ℝ V y) (p.grad y)

private theorem eventual_capacity_lt {L : Set ℂ} (p : DirichletLimit L)
    {F : ℝ × ℂ → ℂ} (hF : ContDiff ℝ 2 F)
    (h0 : ∀ z, F (0, z) = 0) (hFS : ∀ t, tsupport (fun z => F (t, z)) ⊆ unitDisk)
    {V : ℂ → ℂ} (hV : ContDiff ℝ 1 V) (hVS : tsupport V ⊆ unitDisk)
    (hTime : ∀ z, timeDerivative F (0, z) = -V z)
    {K : ℝ → Set ℂ} (hMaps : ∀ᶠ t in 𝓝[>] (0 : ℝ), MapsTo (perturb (fun z => F (t, z))) (K t) L)
    (hneg : energyVariation p V < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), cap (K t) < cap L := by
  let η := -(energyVariation p V)
  let ε := η / (16 * (cap L + 1))
  have hη : 0 < η := neg_pos.mpr hneg
  have hC : 0 ≤ cap L := cap_nonneg L
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨B, hB, h⟩ := nested_linearization hF h0 hFS hV hVS hTime
  let F₀ := fun t : ℝ => 4 * ε * cap L + 40 * t * B ^ 2 * cap L + energyVariation p V
  have hF₀ : Continuous F₀ := by unfold F₀; fun_prop
  have hneg₀ : F₀ 0 < 0 := by
    have he : ε * (16 * (cap L + 1)) = η := by
      dsimp [ε]
      field_simp
    dsimp [F₀]
    nlinarith only [he, show energyVariation p V = -η by simp [η], hε, hη]
  have hF₀neg : ∀ᶠ t : ℝ in 𝓝[>] 0, F₀ t < 0 :=
    (show ∀ᶠ t : ℝ in 𝓝 0, F₀ t < 0 from hF₀.continuousAt (Iio_mem_nhds hneg₀)) |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [h ε hε, hMaps, hF₀neg, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht hM hFt ht₀
  obtain ⟨e, he, _, htB, hdf, hclose⟩ := ht
  have hW : ContDiff ℝ 1 (fun z => F (t, z)) := (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp
    (contDiff_const.prodMk contDiff_id)
  refine (dirichlet_limit_variation_bound p hW hV (hFS t) hVS hM e he
    ht₀ hB hε.le htB hdf hclose).trans_lt ?_
  change (1 + 4 * ε * t + 40 * (t * B) ^ 2) * cap L + t * energyVariation p V < cap L
  have he := mul_neg_of_neg_of_pos hFt ht₀
  dsimp [F₀] at he
  nlinarith only [he]


private theorem tsupport_scalar_mul_subset {E : Type*} [TopologicalSpace E]
    (f : E → ℝ) (g : E → ℂ) : tsupport (fun z => f z • g z) ⊆ tsupport f := by
  apply closure_mono
  intro z hz
  exact fun he => hz (by simp [he])

private theorem tsupport_scalar_mul_subset_right (f : ℂ → ℝ) (g : ℂ → ℂ) :
    tsupport (fun z => f z • g z) ⊆ tsupport g := by
  apply closure_mono
  intro z hz hz'
  exact hz (by simp [hz'])

private theorem smoothKleinChart {n : ℕ∞} {R : ℝ} (hR : 0 < R) (hR' : R < 1) :
    ∃ P : ℂ → ℂ, ContDiff ℝ n P ∧ EqOn P kleinToPoincare (Metric.closedBall 0 R) := by
  let R' := (R + 1) / 2
  let χ : ContDiffBump (0 : ℂ) := ⟨R, R', hR, by dsimp [R']; linarith⟩
  let P := fun z => χ z • kleinToPoincare z
  have hS : tsupport P ⊆ unitDisk := by
    refine (tsupport_scalar_mul_subset χ kleinToPoincare).trans ?_
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by dsimp [χ, R']; linarith)
  refine ⟨P, ?_, fun z hz => ?_⟩
  · apply contDiff_iff_contDiffAt.2
    intro z
    by_cases hz : z ∈ unitDisk
    · exact χ.contDiff.contDiffAt.smul
        ((kleinToPoincare_contDiffOn z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hS h)))
  · change χ z • kleinToPoincare z = kleinToPoincare z
    rw [χ.one_of_mem_closedBall hz, one_smul]

private theorem compact_disk_bump {K : Set ℂ} (hK : IsCompact K) (hD : K ⊆ unitDisk) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ 2 χ ∧ tsupport χ ⊆ unitDisk ∧ EqOn χ (fun _ => 1) K := by
  obtain ⟨χ, hχ, _, hS, hP⟩ := disk_plateau_function (n := 2) hK hD
  exact ⟨χ, hχ, hS, fun z hz => (hP _ hz).self_of_nhds⟩

private theorem triangle_perturbations {p : ℂ × ℂ × ℂ} (hp : p ∈ nondegenerateTriples) :
    ∃ F : (ℂ × ℂ × ℂ) × ℂ → ℂ, ContDiff ℝ 2 F ∧ (∀ z, F (p, z) = 0) ∧
      (∀ q, tsupport (fun z => F (q, z)) ⊆ unitDisk) ∧
      ∀ᶠ q in 𝓝 p, perturb (fun z => F (q, z)) '' hypTriangle p.1 p.2.1 p.2.2 =
        hypTriangle q.1 q.2.1 q.2.2 := by
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  have ht : IsTriangle a b c := hp
  let K := hypTriangle a b c
  have hK := hypTriangle_compact a b c
  have hKD := hypTriangle_in_disk ht.1 ht.2.1 ht.2.2.1
  obtain ⟨χ, hχ, hχS, hχK⟩ := compact_disk_bump hK hKD
  let R₀ := max ‖a‖ (max ‖b‖ ‖c‖)
  have hR₀ : 0 ≤ R₀ := (norm_nonneg a).trans (le_max_left ..)
  have hR₁ : R₀ < 1 := max_lt ht.1 (max_lt ht.2.1 ht.2.2.1)
  let R := (R₀ + 1) / 2
  have hR₀' : R₀ < R := by dsimp [R]; linarith
  obtain ⟨P, hP, hPR⟩ := smoothKleinChart (by dsimp [R]; positivity : 0 < R)
    (by dsimp [R]; linarith : R < 1)
  let L := triangleLinear a b c
  have hL : L.det ≠ 0 := fun hd => ht.2.2.2 ((triangleLinear_det_zero_iff a b c).mp hd)
  let E := L.toLinearMap.equivOfDetNeZero hL
  let B : ℂ → ℂ := fun z => E.symm (z - a)
  have hB : ContDiff ℝ 2 B := E.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)
  have hBa (z : ℂ) : B (triangleAffine a b c z) = z := by
    change E.symm (a + E z - a) = z
    rw [add_sub_cancel_left, LinearEquiv.symm_apply_apply]
  have hAb (z : ℂ) : triangleAffine a b c (B z) = z := by
    change a + E (E.symm (z - a)) = z
    rw [LinearEquiv.apply_symm_apply, add_sub_cancel]
  let D := fun u : (ℂ × ℂ × ℂ) × ℂ => triangleAffine u.1.1 u.1.2.1 u.1.2.2 (B (poincareToKlein u.2))
  have hD : ContDiff ℝ 2 D := by
    unfold D
    simp only [triangleAffine_apply]
    have hCD : ContDiff ℝ 2 (fun u : (ℂ × ℂ × ℂ) × ℂ => B (poincareToKlein u.2)) :=
      hB.comp (poincareToKlein_contDiff.comp contDiff_snd)
    have hRe := Complex.reCLM.contDiff.comp hCD
    have hIm := Complex.imCLM.contDiff.comp hCD
    exact (((contDiff_const.sub hRe).sub hIm).smul (contDiff_fst.comp contDiff_fst)).add
      (hRe.smul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))) |>.add
      (hIm.smul (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  let F := fun u : (ℂ × ℂ × ℂ) × ℂ =>
    χ u.2 • (P (D u) - P (poincareToKlein u.2))
  refine ⟨F, (hχ.comp contDiff_snd).smul ((hP.comp hD).sub
    (hP.comp (poincareToKlein_contDiff.comp contDiff_snd))), ?_,
    fun q => (tsupport_scalar_mul_subset χ _).trans hχS, ?_⟩
  · intro z
    change χ z • (P (triangleAffine a b c (B (poincareToKlein z))) - P (poincareToKlein z)) = 0
    rw [hAb, sub_self, smul_zero]
  have hE : ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 p, ‖q.1‖ < R ∧ ‖q.2.1‖ < R ∧ ‖q.2.2‖ < R := by
    have hO : IsOpen {q : ℂ × ℂ × ℂ | ‖q.1‖ < R ∧ ‖q.2.1‖ < R ∧ ‖q.2.2‖ < R} :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        ((isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const).inter
          (isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const))
    apply hO.mem_nhds
    exact ⟨(le_max_left _ _).trans_lt hR₀',
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hR₀',
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hR₀'⟩
  filter_upwards [hE] with q hq
  have hSm (w : ℂ) (hw : w ∈ simplex) (u : ℂ × ℂ × ℂ)
      (hu : ‖u.1‖ ≤ R ∧ ‖u.2.1‖ ≤ R ∧ ‖u.2.2‖ ≤ R) :
      triangleAffine u.1 u.2.1 u.2.2 w ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact simplex_image_norm_le hu.1 hu.2.1 hu.2.2 hw
  have hHull (u : ℂ × ℂ × ℂ) :
    hypTriangle u.1 u.2.1 u.2.2 = (kleinToPoincare ∘ triangleAffine u.1 u.2.1 u.2.2) '' simplex := by
    rw [image_comp, triangleAffine_image]
    rfl
  have ha : ‖a‖ ≤ R := (le_max_left _ _).trans hR₀'.le
  have hb : ‖b‖ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR₀'.le
  have hc : ‖c‖ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR₀'.le
  rw [hHull p, hHull q, ← image_comp]
  apply image_congr
  intro w hw
  let x := triangleAffine a b c w
  let y := triangleAffine q.1 q.2.1 q.2.2 w
  let z := kleinToPoincare x
  have hx := hSm w hw p ⟨ha, hb, hc⟩
  have hy := hSm w hw q ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
  have hxD : ‖x‖ < 1 := by
    have hm : x ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball (by dsimp [R]; linarith) hx
    simpa [Metric.mem_ball] using hm
  have hzK : z ∈ K := by rw [show K = hypTriangle p.1 p.2.1 p.2.2 from rfl, hHull]; exact ⟨w, hw, rfl⟩
  change z + χ z • (P (triangleAffine q.1 q.2.1 q.2.2 (B (poincareToKlein z))) -
    P (poincareToKlein z)) = kleinToPoincare y
  rw [hχK hzK, one_smul, show poincareToKlein z = x from klein_inverse_left hxD,
    show B x = w from hBa w, hPR hx, hPR hy]
  change z + (kleinToPoincare y - z) = _
  abel

private theorem capacity_lowerSemicontinuous :
    LowerSemicontinuousOn capacityOfTriple nondegenerateTriples := by
  intro p hp v hv
  obtain ⟨F, hF, hF0, hFS, hMap⟩ := triangle_perturbations hp
  let M : ℝ → ℝ := fun s => 1 + 4 * s + 40 * s ^ 2
  have hQ : ContinuousAt (fun s : ℝ => capacityOfTriple p / M s) 0 := by
    unfold M
    fun_prop (disch := norm_num)
  have hV : ∀ᶠ s : ℝ in 𝓝 0, v < capacityOfTriple p / M s :=
    hQ (Ioi_mem_nhds (show v < capacityOfTriple p / M 0 by simpa [M] using hv))
  have hsv : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 (1 / 4) ∧ v < capacityOfTriple p / M s := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num), nhdsWithin_le_nhds hV]
      with s hs hv using ⟨hs,hv⟩
  obtain ⟨s, hs, hvM⟩ := hsv.exists
  have hMp : 0 < M s := by dsimp [M]; have := hs.1; positivity
  let K := hypTriangle p.1 p.2.1 p.2.2
  let C : Set ℂ := Metric.closedBall 0 1
  have hC : IsCompact C := isCompact_closedBall _ _
  have hR := rightDerivative_continuous (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  obtain ⟨r, hr, _, hsmall⟩ := uniform_at_parameter hC hR p hs.1
  have hB : ∀ᶠ q in 𝓝 p, ∀ z, ‖fderiv ℝ (fun x => F (q, x)) z‖ ≤ s := by
    filter_upwards [Metric.closedBall_mem_nhds p hr] with q hq z
    by_cases hz : z ∈ C
    · have h := hsmall q hq z hz
      rw [← rightDerivative_eq (hF.differentiable (by norm_num)),
        ← rightDerivative_eq (hF.differentiable (by norm_num)), funext hF0,
        fderiv_fun_const] at h
      simpa only [Pi.zero_apply, sub_zero] using h
    · have h := notMem_tsupport_iff_eventuallyEq.mp (fun hh =>
        hz (Metric.ball_subset_closedBall (hFS q hh)))
      rw [h.fderiv_eq]
      simpa using hs.1.le
  have ht : IsTriangle p.1 p.2.1 p.2.2 := hp
  have hd : ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 p, q ∈ vertexDisk := by
    have ho : IsOpen vertexDisk := Metric.isOpen_ball.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
    exact ho.mem_nhds (by simpa [vertexDisk, Metric.mem_ball] using ⟨ht.1, ht.2.1, ht.2.2.1⟩)
  suffices hh : ∀ᶠ q in 𝓝 p, v < capacityOfTriple q from nhdsWithin_le_nhds hh
  filter_upwards [hB, hMap, hd] with q hb hm hD
  let W := fun z => F (q, z)
  let L := hypTriangle q.1 q.2.1 q.2.2
  have hW : ContDiff ℝ 1 W :=
    (hF.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).comp (contDiff_const.prodMk contDiff_id)
  have hmL : MapsTo (perturb W) K L := by
    intro z hz
    change perturb W z ∈ hypTriangle q.1 q.2.1 q.2.2
    rw [← hm]
    exact mem_image_of_mem _ hz
  obtain ⟨pL⟩ := dirichletLimit_exists (hypTriangle_compact _ _ _)
    (hypTriangle_in_disk (by simpa [Metric.mem_ball] using hD.1)
      (by simpa [Metric.mem_ball] using hD.2.1) (by simpa [Metric.mem_ball] using hD.2.2))
  have hL : LipschitzWith ⟨s,hs.1.le⟩ W := lipschitzWith_of_nnnorm_fderiv_le
    (hW.differentiable one_ne_zero) hb
  have hs₁ : (⟨s,hs.1.le⟩ : ℝ≥0) < 1 := by exact_mod_cast (show s < 1 by linarith [hs.2])
  obtain ⟨e,he,_⟩ := perturb_inverse_lipschitz hs₁ hL
  have h0 : ContDiff ℝ 1 (0 : ℂ → ℂ) := contDiff_const
  have h := dirichlet_limit_variation_bound pL hW h0 (hFS q) (by simp) hmL e he
    (t := 1) (B := s) (ε := s) zero_lt_one hs.1.le hs.1.le (by simpa using hs.2.le)
    (by simpa using hb) (fun y => by simpa using hb (e.symm y))
  have h' : capacityOfTriple p ≤ M s * capacityOfTriple q := by
    simpa [capacityOfTriple,K,L,M,quadraticVariation,realTrace] using h
  exact hvM.trans_le ((div_le_iff₀ hMp).2 (by simpa only [mul_comm] using h'))


private theorem tiltedScale_zero {c : ℂ} (hc : c.im ≠ 0) (m x : ℝ) :
    tiltedScale c 0 m x = 1 := by simp [tiltedScale, hc]

private theorem fanLeft_zero {c : ℂ} (hc : c.im ≠ 0) (r m : ℝ) :
    fanLeft r c 0 m = (-r : ℝ) := by simp [fanLeft, fanPoint, tiltedScale_zero hc]

private theorem fanRight_zero {c : ℂ} (hc : c.im ≠ 0) (r m : ℝ) :
    fanRight r c 0 m = (r : ℂ) := by simp [fanRight, fanPoint, tiltedScale_zero hc]

private theorem tilt_vertices_continuousAt {c : ℂ} (hc : c.im ≠ 0) (r m : ℝ) :
    ContinuousAt (fun t => fanLeft r c t m) 0 ∧ ContinuousAt (fun t => fanRight r c t m) 0 := by
  have h (x : ℝ) : ContinuousAt (fun t => tiltedScale c t m x) 0 := by
    unfold tiltedScale
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simpa using hc
  exact ⟨continuousAt_const.add ((h (-r)).smul continuousAt_const),
    continuousAt_const.add ((h r).smul continuousAt_const)⟩

private theorem tilt_vertices_eventually_inside {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {c : ℂ} (hc : c.im ≠ 0) (m : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ‖fanLeft r c t m‖ < R ∧ ‖fanRight r c t m‖ < R := by
  have h := tilt_vertices_continuousAt hc r m
  have hl : ‖fanLeft r c 0 m‖ < R := by
    simpa [fanLeft_zero hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hR
  have hq : ‖fanRight r c 0 m‖ < R := by
    simpa [fanRight_zero hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hR
  have hL : ∀ᶠ t in 𝓝 (0 : ℝ), ‖fanLeft r c t m‖ < R := h.1.norm (Iio_mem_nhds hl)
  have hR' : ∀ᶠ t in 𝓝 (0 : ℝ), ‖fanRight r c t m‖ < R := h.2.norm (Iio_mem_nhds hq)
  exact hL.and hR'

private theorem tilt_denominators_uniform {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : 0 < c.im) (m : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < c.im + t * (c.re - m) ∧
      ∀ x ∈ Icc (-r) r, c.im / 2 < c.im - t * (x - c.re) := by
  let δ := c.im / (2 * (r + |c.re| + 1))
  have hδ : 0 < δ := div_pos hc (by positivity)
  have hN : ∀ᶠ t : ℝ in 𝓝 0, 0 < c.im + t * (c.re - m) :=
    (show ContinuousAt (fun t : ℝ => c.im + t * (c.re - m)) 0 by fun_prop)
      (Ioi_mem_nhds (by simpa using hc))
  filter_upwards [hN, Metric.ball_mem_nhds (0 : ℝ) hδ] with t hNt ht
  refine ⟨hNt, fun x hx => ?_⟩
  have ht' : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hx' : |x| ≤ r := abs_le.mpr hx
  have hxc : |x - c.re| ≤ r + |c.re| := (abs_sub _ _).trans (by linarith)
  have h := mul_le_mul_of_nonneg_left hxc (abs_nonneg t)
  have h' := (lt_div_iff₀ (by positivity : 0 < 2 * (r + |c.re| + 1))).mp ht'
  have hl := le_abs_self (t * (x - c.re))
  rw [abs_mul] at hl
  nlinarith only [h, h', hl, abs_nonneg t]

private theorem tilt_denominators {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : 0 < c.im) (m : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < c.im + t * (c.re - m) ∧
      ∀ x ∈ Icc (-r) r, 0 < c.im - t * (x - c.re) :=
  (tilt_denominators_uniform hr hc m).mono fun _ ht =>
    ⟨ht.1, fun x hx => (half_pos hc).trans (ht.2 x hx)⟩

private theorem fan_inverse_scalar {c : ℂ} (hc : 0 < c.im) {t m x s : ℝ}
    (hN : 0 < c.im + t * (c.re - m)) (hD : 0 < c.im - t * (x - c.re))
    (hs : s ∈ Icc 0 (tiltedScale c t m x)) :
    let d := c.im + t * ((fanPoint c x s).re - m)
    0 < d ∧ c.im / d * s ∈ Icc 0 1 := by
  dsimp only
  rw [fanPoint_re]
  have hbound := (le_div_iff₀ hD).mp hs.2
  have hle : c.im * s ≤ c.im + t * (c.re + s * (x - c.re) - m) := by nlinarith only [hbound]
  have hpos : 0 < c.im + t * (c.re + s * (x - c.re) - m) := by
    rcases hs.1.eq_or_lt with h | h
    · simpa [← h] using hN
    · exact (mul_pos hc h).trans_le hle
  refine ⟨hpos, mul_nonneg (div_nonneg hc.le hpos.le) hs.1, ?_⟩
  rw [div_mul_eq_mul_div, div_le_one hpos]
  exact hle

private theorem inverse_fan_maps {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : 0 < c.im)
    {t m : ℝ} (hN : 0 < c.im + t * (c.re - m)) (hD : ∀ x ∈ Icc (-r) r, 0 < c.im - t * (x - c.re)) :
    MapsTo (fun k : ℂ => c + (c.im / (c.im + t * (k.re - m))) • (k - c))
      (convexHull ℝ {fanLeft r c t m, fanRight r c t m, c})
      (convexHull ℝ {((-r : ℝ) : ℂ), (r : ℂ), c}) := by
  intro z hz
  obtain ⟨x, hx, s, hs, rfl⟩ := (mem_tilted_hull_iff hr c t m hN hD).1 hz
  have h := fan_inverse_scalar hc hN (hD x hx) hs
  let a := c.im / (c.im + t * ((fanPoint c x s).re - m))
  have he : c + a • (fanPoint c x s - c) = fanPoint c x (a * s) := by
    unfold fanPoint
    rw [add_sub_cancel_left, smul_smul]
  change c + a • (fanPoint c x s - c) ∈ _
  rw [he, ← fanLeft_zero hc.ne' r m, ← fanRight_zero hc.ne' r m]
  apply (mem_tilted_hull_iff hr c 0 m (by simpa using hc) (fun _ _ => by simpa using hc)).2
  exact ⟨x, hx, a * s, by simpa [tiltedScale_zero hc.ne'] using h.2, rfl⟩

private theorem smoothInverseNear {h : ℝ} (hh : 0 < h) :
    ∃ J : ℝ → ℝ, ContDiff ℝ 2 J ∧ EqOn J Inv.inv (Metric.ball h (h / 4)) := by
  let χ : ContDiffBump h := ⟨h / 4, h / 2, by positivity, by linarith⟩
  let J := fun d : ℝ => χ d * d⁻¹
  refine ⟨J, ?_, fun x hx => ?_⟩
  · apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hz : x = 0
    · subst x
      have hS : tsupport J ⊆ tsupport χ := by
        apply closure_mono
        exact fun x hx hn => hx (by simp [J, hn])
      have hc : (0 : ℝ) ∉ tsupport χ := by
        rw [χ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hh]
        change ¬ h ≤ h / 2
        linarith
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun hm => hc (hS hm)))
    · exact χ.contDiff.contDiffAt.mul (contDiffAt_id.inv hz)
  · change χ x * x⁻¹ = x⁻¹
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), one_mul]

private noncomputable def tiltVelocity (P : ℂ → ℂ) (χ : ℂ → ℝ) (c : ℂ) (m : ℝ) (z : ℂ) : ℂ :=
  χ z • fderiv ℝ P (poincareToKlein z)
    ((((poincareToKlein z).re - m) / c.im) • (poincareToKlein z - c))

private theorem tiltVelocity_smooth {P : ℂ → ℂ} (hP : ContDiff ℝ 2 P) {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (c : ℂ) (m : ℝ) : ContDiff ℝ 1 (tiltVelocity P χ c m) := by
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) P from hP)).2.2
  have hQ : ContDiff ℝ 1 poincareToKlein := poincareToKlein_contDiff
  have hS : ContDiff ℝ 1 (fun z => ((poincareToKlein z).re - m) / c.im) :=
    ((Complex.reCLM.contDiff.comp hQ).sub contDiff_const).div_const _
  exact (hχ.of_le (by norm_num)).smul
    ((hDP.comp hQ).clm_apply (hS.smul (hQ.sub contDiff_const)))

private theorem tiltVelocity_affine (P : ℂ → ℂ) (χ : ℂ → ℝ) (c : ℂ) (m : ℝ) :
    tiltVelocity P χ c m = tiltVelocity P χ c 0 + m • (tiltVelocity P χ c 1 - tiltVelocity P χ c 0) := by
  funext z
  simp only [tiltVelocity, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  rw [show ((poincareToKlein z).re - m) / c.im =
    ((poincareToKlein z).re - 0) / c.im +
      m * (((poincareToKlein z).re - 1) / c.im - ((poincareToKlein z).re - 0) / c.im) by ring]
  simp only [add_smul, mul_smul, sub_smul, map_add, map_sub, map_smul]
  module

private theorem tilt_deformation {r R : ℝ} (hr : 0 < r) {c : ℂ} (hc : 0 < c.im)
    (hrR : r < R) (hcR : ‖c‖ < R) (hR : R < 1)
    {P : ℂ → ℂ} (hP : ContDiff ℝ 2 P) (hPR : EqOn P kleinToPoincare (Metric.closedBall 0 R))
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχS : tsupport χ ⊆ unitDisk)
    (hχR : EqOn χ (fun _ => 1) (Metric.closedBall 0 R)) (m : ℝ) :
    ∃ F : ℝ × ℂ → ℂ, ContDiff ℝ 2 F ∧ (∀ z, F (0, z) = 0) ∧
      (∀ t, tsupport (fun z => F (t, z)) ⊆ unitDisk) ∧
      (∀ z, timeDerivative F (0, z) = -tiltVelocity P χ c m z) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), MapsTo (perturb (fun z => F (t, z)))
        (hypTriangle (fanLeft r c t m) (fanRight r c t m) c)
        (symmetricTriangle r c) := by
  obtain ⟨J, hJ, hJb⟩ := smoothInverseNear hc
  let Q := poincareToKlein
  let k := fun p : ℝ × ℂ => c + (c.im * J (c.im + p.1 * ((Q p.2).re - m))) • (Q p.2 - c)
  let F := fun p : ℝ × ℂ => χ p.2 • (P (k p) - P (Q p.2))
  have hD : ContDiff ℝ 2 k := by
    have hQ : ContDiff ℝ 2 (fun p : ℝ × ℂ => Q p.2) := poincareToKlein_contDiff.comp contDiff_snd
    have hA : ContDiff ℝ 2 (fun p : ℝ × ℂ => c.im + p.1 * ((Q p.2).re - m)) :=
      contDiff_const.add (contDiff_fst.mul ((Complex.reCLM.contDiff.comp hQ).sub contDiff_const))
    exact contDiff_const.add ((contDiff_const.mul (hJ.comp hA)).smul (hQ.sub contDiff_const))
  have hF : ContDiff ℝ 2 F := (hχ.comp contDiff_snd).smul ((hP.comp hD).sub
    (hP.comp (poincareToKlein_contDiff.comp contDiff_snd)))
  have hJh : J c.im = c.im⁻¹ := hJb (Metric.mem_ball_self (by positivity))
  have hk (z : ℂ) : k (0,z) = Q z := by
    simp [k, hJh, hc.ne']
  refine ⟨F, hF, fun z => by simp [F, hk], fun t =>
    (tsupport_scalar_mul_subset χ _).trans hχS, ?_, ?_⟩
  · intro z
    let A := (Q z).re - m
    have hloc : ∀ᶠ t : ℝ in 𝓝 0, c.im + t * A ∈ Metric.ball c.im (c.im / 4) :=
      (show ContinuousAt (fun t : ℝ => c.im + t * A) 0 by fun_prop)
        (by simpa using Metric.ball_mem_nhds c.im (by positivity : 0 < c.im / 4))
    have hscalar : HasDerivAt (fun t : ℝ => c.im * J (c.im + t * A)) (-(A / c.im)) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const A).const_add c.im
      have hi := (h.inv (by simpa using hc.ne')).const_mul c.im
      have he : (fun t : ℝ => c.im * J (c.im + t * A)) =ᶠ[𝓝 0]
          (fun t : ℝ => c.im * (c.im + t * A)⁻¹) := by
        filter_upwards [hloc] with t ht
        rw [hJb ht]
      have hval : c.im * (-A / c.im ^ 2) = -(A / c.im) := by
        field_simp [hc.ne'] <;> ring
      rw [← hval]
      simpa only [id_eq, zero_mul, add_zero, one_mul] using hi.congr_of_eventuallyEq he
    have hkd : HasDerivAt (fun t => k (t,z)) ((-(A / c.im)) • (Q z - c)) 0 :=
      (hscalar.smul_const (Q z - c)).const_add c
    have hP' := ((hP.differentiable (by norm_num) (k (0,z))).hasFDerivAt.comp_hasDerivAt 0 hkd)
    rw [hk] at hP'
    have h := ((hP'.sub_const (P (Q z))).const_smul (χ z))
    have hT := timeDerivative_hasDerivAt (hF.differentiable (by norm_num)) 0 z
    have he := hT.unique h
    rw [he]
    simp [tiltVelocity, A, Q, neg_smul]
  · have hb := tilt_vertices_eventually_inside hr hrR hc.ne' m
    have hden : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < c.im / (4 * (|m| + 1)) := by
      change {t : ℝ | |t| < c.im / (4 * (|m| + 1))} ∈ 𝓝 0
      rw [show {t : ℝ | |t| < c.im / (4 * (|m| + 1))} = Metric.ball 0 (c.im / (4 * (|m| + 1))) by
        ext t; simp [Metric.mem_ball, Real.dist_eq]]
      exact Metric.ball_mem_nhds (0 : ℝ) (by positivity)
    filter_upwards [hb, hden, tilt_denominators hr hc m] with t ht ht' htd
    rintro z ⟨u, hu, rfl⟩
    have hUb : ‖u‖ < R := by
      let M := max ‖fanLeft r c t m‖ (max ‖fanRight r c t m‖ ‖c‖)
      exact (kleinHull_norm_le (r := M) (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) hu).trans_lt (max_lt ht.1 (max_lt ht.2 hcR))
    have hU := hUb.trans hR
    let z := kleinToPoincare u
    have hQz : Q z = u := klein_inverse_left hU
    have hχz : χ z = 1 := hχR (by
      rw [Metric.mem_closedBall, dist_zero_right, show z = kleinToPoincare u from rfl, norm_kleinToPoincare]
      exact (div_le_self (norm_nonneg u) (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans hUb.le)
    have hd : c.im + t * (u.re - m) ∈ Metric.ball c.im (c.im / 4) := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul]
      have h₁ : |u.re - m| ≤ |m| + 1 := (abs_sub _ _).trans (by linarith [Complex.abs_re_le_norm u])
      have h₂ := (lt_div_iff₀ (by positivity : 0 < 4 * (|m| + 1))).mp ht'
      linarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg t)]
    have hK : k (t,z) = c + (c.im / (c.im + t * (u.re - m))) • (u - c) := by
      unfold k
      rw [hQz, hJb hd, div_eq_mul_inv]
    have hKu := inverse_fan_maps hr hc htd.1 htd.2 hu
    change c + (c.im / (c.im + t * (u.re - m))) • (u - c) ∈ _ at hKu
    rw [← hK] at hKu
    have hKUb : ‖k (t,z)‖ ≤ R :=
      kleinHull_norm_le
        (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hrR.le)
        (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hrR.le) hcR.le hKu
    refine ⟨k (t,z), hKu, ?_⟩
    change kleinToPoincare (k (t,z)) = z + χ z • (P (k (t,z)) - P (Q z))
    have hPn (x) (hx : ‖x‖ ≤ R) : P x = kleinToPoincare x :=
      hPR (by rwa [Metric.mem_closedBall, dist_zero_right])
    rw [hχz, one_smul, hQz, hPn _ hKUb, hPn _ hUb.le]
    change _ = z + (kleinToPoincare (k (t,z)) - z)
    abel


private theorem boundedKleinDensity_base_integral {r R : ℝ} (hr : 0 < r) (hR : r < R) (hR' : R < 1) :
    let w := fun x : ℝ => boundedKleinDensity R (x : ℂ)
    (0 < ∫ x in Icc (-r) r, w x) ∧ (∫ x in Icc (-r) r, x * w x) = 0 := by
  dsimp only
  let w := fun x : ℝ => boundedKleinDensity R (x : ℂ)
  have hRw : 0 < R := hr.trans hR
  have hC : Continuous w := (boundedKleinDensity_continuous hRw.le hR').comp Complex.continuous_ofReal
  have hI : IntegrableOn w (Icc (-r) r) := hC.continuousOn.integrableOn_compact isCompact_Icc
  have hEven (x : ℝ) : w (-x) = w x := by simp [w, boundedKleinDensity]
  constructor
  · have hL (x : ℝ) (hx : x ∈ Icc (-r) r) : 1 ≤ w x := by
      have hh : ‖(x : ℂ)‖ ≤ R := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_le.mpr hx).trans hR.le
      change 1 ≤ boundedKleinDensity R (x : ℂ)
      rw [boundedKleinDensity_eq hRw.le hh]
      exact kleinDensity_ge_one (hh.trans_lt hR')
    have hmi := setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne) hI measurableSet_Icc hL
    have hpos : 0 < ∫ x in Icc (-r) r, (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      linarith
    exact hpos.trans_le hmi
  · change (∫ x in Icc (-r) r, x * w x) = 0
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (show -r ≤ r by linarith)]
    have h := intervalIntegral.integral_comp_neg (f := fun x : ℝ => x * w x) (a := -r) (b := r)
    simp only [hEven, neg_mul, neg_neg, intervalIntegral.integral_neg] at h
    linarith

private noncomputable def areaAtTilt (r : ℝ) (c : ℂ) (m t : ℝ) : ℝ :=
  hypArea (hypTriangle (fanLeft r c t m) (fanRight r c t m) c)

private theorem areaAtTilt_first_order {r R : ℝ} (hr : 0 < r) (hR : r < R) (hR' : R < 1)
    {c : ℂ} (hc : 0 < c.im) (hcR : ‖c‖ < R) (m : ℝ) :
    ∃ Q : ℝ → ℝ, Continuous Q ∧ Q 0 = -m * (∫ x in Icc (-r) r, boundedKleinDensity R (x : ℂ)) ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), areaAtTilt r c m t = areaAtTilt r c m 0 + t * Q t := by
  let f := fun x s : ℝ => c.im * s * boundedKleinDensity R (fanPoint c x s)
  let G := fun p : ℝ × ℝ => (p.2 - m) / max (c.im / 2) (c.im - p.1 * (p.2 - c.re))
  let J := fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..1, f p.2 (1 + (p.1 * G p) * u)
  let Q := fun t : ℝ => ∫ x in Icc (-r) r, G (t, x) * J (t, x)
  have hf : Continuous (Function.uncurry f) := by
    have h := (boundedKleinDensity_continuous (hr.trans hR).le hR').comp
      (show Continuous (fun p : ℝ × ℝ => fanPoint c p.1 p.2) by unfold fanPoint; fun_prop)
    exact (continuous_const.mul continuous_snd).mul h
  have hG : Continuous G := by
    unfold G
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun p => ((half_pos hc).trans_le (le_max_left _ _)).ne'
  have hJ' : Continuous (Function.uncurry (fun (p : ℝ × ℝ) (u : ℝ) => f p.2 (1 + (p.1 * G p) * u))) :=
    hf.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.2, 1 + (p.1.1 * G p.1) * p.2)) by fun_prop)
  have hJ : Continuous J := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJ' 0 1
  have hGJ : Continuous (fun p : ℝ × ℝ => G p * J p) := hG.mul hJ
  have hQ : Continuous Q := continuous_parametric_integral_of_continuous hGJ isCompact_Icc
  have hQ₀ : Q 0 = -m * (∫ x in Icc (-r) r, boundedKleinDensity R (x : ℂ)) := by
    have he (x : ℝ) : G (0,x) * J (0,x) =
        x * boundedKleinDensity R (x : ℂ) - m * boundedKleinDensity R (x : ℂ) := by
      have hm : max (c.im / 2) c.im = c.im := max_eq_right (by linarith)
      simp only [G, zero_mul, sub_zero, hm, J, add_zero, zero_add, f, mul_one, fanPoint,
        one_smul, add_sub_cancel, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      field_simp [hc.ne'] <;> ring
    let w := fun x : ℝ => boundedKleinDensity R (x : ℂ)
    have hC : Continuous w := (boundedKleinDensity_continuous (hr.trans hR).le hR').comp Complex.continuous_ofReal
    have hI : IntegrableOn (fun x => x * w x) (Icc (-r) r) :=
      (continuous_id.mul hC).continuousOn.integrableOn_compact isCompact_Icc
    have hI' : IntegrableOn (fun x => m * w x) (Icc (-r) r) :=
      (continuous_const.mul hC).continuousOn.integrableOn_compact isCompact_Icc
    dsimp only [Q]
    simp_rw [he]
    rw [integral_sub hI hI', integral_const_mul, (boundedKleinDensity_base_integral hr hR hR').2, zero_sub, neg_mul]
  refine ⟨Q, hQ, hQ₀, ?_⟩
  have hvR := tilt_vertices_eventually_inside hr hR hc.ne' m
  have heq (t : ℝ) (hl : ‖fanLeft r c t m‖ < R) (hq : ‖fanRight r c t m‖ < R)
      (hN : 0 < c.im + t * (c.re - m))
      (hD : ∀ x ∈ Icc (-r) r, c.im / 2 < c.im - t * (x - c.re)) :
      areaAtTilt r c m t = ∫ x in Icc (-r) r, ∫ s in (0 : ℝ)..(1 + t * G (t,x)), f x s := by
    have hDp (x : ℝ) (hx : x ∈ Icc (-r) r) : 0 < c.im - t * (x - c.re) :=
      (half_pos hc).trans (hD x hx)
    unfold areaAtTilt
    rw [hypArea_tilted_fan hr hc t m hN hDp (hl.trans hR') (hq.trans hR') (hcR.trans hR')]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hS : tiltedScale c t m x = 1 + t * G (t,x) := by
      rw [tiltedScale_eq_one_add (hDp x hx).ne']
      simp [G, max_eq_right (hD x hx).le, mul_div_assoc]
    change (∫ s in (0 : ℝ)..tiltedScale c t m x, c.im * s * kleinDensity (fanPoint c x s)) =
      ∫ s in (0 : ℝ)..(1 + t * G (t,x)), f x s
    rw [← hS]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) (tiltedScale c t m x) := by
      have hSpos : 0 < tiltedScale c t m x := div_pos hN (hDp x hx)
      rwa [uIcc_of_le hSpos.le] at hs
    have hh : fanPoint c x s ∈ convexHull ℝ {fanLeft r c t m, fanRight r c t m, c} :=
      (mem_tilted_hull_iff hr c t m hN hDp).2 ⟨x, hx, s, hs', rfl⟩
    have hn := kleinHull_norm_le hl.le hq.le hcR.le hh
    simp only [f, boundedKleinDensity_eq (hr.trans hR).le hn]
  have heq₀ : areaAtTilt r c m 0 = ∫ x in Icc (-r) r, ∫ s in (0 : ℝ)..1, f x s := by
    have hd := (tilt_denominators_uniform hr hc m).self_of_nhds
    have h := heq 0 hvR.self_of_nhds.1 hvR.self_of_nhds.2 hd.1 hd.2
    simpa using h
  filter_upwards [hvR, tilt_denominators_uniform hr hc m] with t ht hd
  rw [heq t ht.1 ht.2 hd.1 hd.2, heq₀, ← integral_const_mul]
  have hx₀ : Continuous (fun x => ∫ s in (0 : ℝ)..1, f x s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1
  have hxQ : Continuous (fun x : ℝ => t * (G (t,x) * J (t,x))) :=
    continuous_const.mul (hGJ.comp (continuous_const.prodMk continuous_id))
  have hi₀ := hx₀.continuousOn.integrableOn_compact (μ := volume) (K := Icc (-r) r) isCompact_Icc
  have hiQ := hxQ.continuousOn.integrableOn_compact (μ := volume) (K := Icc (-r) r) isCompact_Icc
  dsimp only [Q] at *
  rw [← integral_add hi₀ hiQ]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  have hfx : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have hh := intervalIntegral.integral_add_adjacent_intervals
    (hfx.intervalIntegrable (μ := volume) 0 1) (hfx.intervalIntegrable (μ := volume) 1 (1 + t * G (t,x)))
  have hScale := intervalIntegral.smul_integral_comp_add_mul (f := f x) (a := 0) (b := 1) (t * G (t,x)) 1
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at hScale
  change (∫ s in (0 : ℝ)..(1 + t * G (t,x)), f x s) =
    (∫ s in (0 : ℝ)..1, f x s) + t * (G (t,x) * J (t,x))
  unfold J
  rw [← mul_assoc, hScale]
  exact hh.symm


section

open scoped Classical

private theorem triangle_rotate_vertices (a b c : ℂ) :
    hypTriangle a b c = hypTriangle b c a := by
  rw [triangle_swap_first_second a b c, triangle_swap_second_third b a c]

private theorem triangle_isTriangle_rotate {a b c : ℂ} (h : IsTriangle a b c) : IsTriangle b c a := by
  refine ⟨h.2.1, h.2.2.1, h.1, ?_⟩
  convert h.2.2.2 using 2
  ext z
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

private def triangleVertices (a b c : ℂ) : Set ℂ :=
  {kleinToPoincare a, kleinToPoincare b, kleinToPoincare c}

private theorem triangleInterior_or_edge_or_vertex {a b c : ℂ} (h : IsTriangle a b c)
    {z : ℂ} (hz : z ∈ hypTriangle a b c) :
    z ∈ interior (hypTriangle a b c) ∨ z ∈ triangleVertices a b c ∨
      (∃ t ∈ Ioo (0 : ℝ) 1, z = kleinToPoincare ((1 - t) • a + t • b)) ∨
      (∃ t ∈ Ioo (0 : ℝ) 1, z = kleinToPoincare ((1 - t) • b + t • c)) ∨
      (∃ t ∈ Ioo (0 : ℝ) 1, z = kleinToPoincare ((1 - t) • c + t • a)) := by
  let L := triangleLinear a b c
  have hL : L.det ≠ 0 := fun hx => h.2.2.2 ((triangleLinear_det_zero_iff a b c).mp hx)
  let E := L.toLinearMap.equivOfDetNeZero hL
  let B : ℂ → ℂ := fun x => E.symm (x - a)
  have hB : Continuous B := E.symm.toContinuousLinearEquiv.continuous.comp (continuous_id.sub continuous_const)
  have hBL (w : ℂ) : B (triangleAffine a b c w) = w := by
    change E.symm (a + E w - a) = w
    rw [add_sub_cancel_left, LinearEquiv.symm_apply_apply]
  have hLB (x : ℂ) : triangleAffine a b c (B x) = x := by
    change a + E (E.symm (x - a)) = x
    rw [LinearEquiv.apply_symm_apply, add_sub_cancel]
  obtain ⟨x, hx, rfl⟩ := hz
  have hxD := kleinHull_in_disk h.1 h.2.1 h.2.2.1 hx
  obtain ⟨w, hw, rfl⟩ := (show x ∈ triangleAffine a b c '' simplex by rwa [triangleAffine_image])
  let z := kleinToPoincare (triangleAffine a b c w)
  have he : B (poincareToKlein z) = w := by
    rw [show poincareToKlein z = triangleAffine a b c w from klein_inverse_left hxD, hBL]
  have hzD : z ∈ unitDisk := by simpa [Metric.mem_ball] using kleinToPoincare_in_disk hxD
  have h₁ : 0 ≤ w.re := hw.1
  have h₂ : 0 ≤ w.im := hw.2.1
  have h₃ : w.re + w.im ≤ 1 := hw.2.2
  have hEq := congrArg kleinToPoincare (triangleAffine_apply a b c w)
  by_cases hn : 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1
  · left
    rw [mem_interior_iff_mem_nhds]
    let D : Set ℂ := {x | 0 < x.re ∧ 0 < x.im ∧ x.re + x.im < 1}
    have hDo : IsOpen D := (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
    have hc : Continuous (B ∘ poincareToKlein) :=
      hB.comp (poincareToKlein_contDiff : ContDiff ℝ 1 poincareToKlein).continuous
    have hzDo : z ∈ (B ∘ poincareToKlein) ⁻¹' D := by
      change B (poincareToKlein z) ∈ D
      rwa [he]
    filter_upwards [(hDo.preimage hc).mem_nhds hzDo, Metric.isOpen_ball.mem_nhds hzD] with x hx hxD
    have hP : ‖x‖ < 1 := by simpa [Metric.mem_ball] using hxD
    have hw : B (poincareToKlein x) ∈ simplex :=
      ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
    refine ⟨poincareToKlein x, ?_, klein_inverse_right hP⟩
    rw [← triangleAffine_image]
    exact ⟨B (poincareToKlein x), hw, hLB _⟩
  · right
    by_cases hz₂ : w.im = 0
    · by_cases hz₁ : w.re = 0
      · left
        rw [hEq]
        simp [triangleVertices, hz₁, hz₂]
      · have hp : 0 < w.re := lt_of_le_of_ne h₁ (Ne.symm hz₁)
        by_cases ho : w.re = 1
        · left
          rw [hEq]
          simp [triangleVertices, ho, hz₂]
        · right
          left
          refine ⟨w.re, ⟨hp, lt_of_le_of_ne (by linarith) ho⟩, ?_⟩
          rw [hEq]
          simp [hz₂]
    · have hp : 0 < w.im := lt_of_le_of_ne h₂ (Ne.symm hz₂)
      by_cases hz₁ : w.re = 0
      · by_cases ho : w.im = 1
        · left
          rw [hEq]
          simp [triangleVertices, hz₁, ho]
        · right
          right
          right
          refine ⟨1 - w.im, ⟨by linarith [(lt_of_le_of_ne (by linarith) ho : w.im < 1)], by linarith⟩, ?_⟩
          rw [hEq]
          simp [hz₁, add_comm]
      · have hs : w.re + w.im = 1 := by
          by_contra hn'
          exact hn ⟨lt_of_le_of_ne h₁ (Ne.symm hz₁), hp, lt_of_le_of_ne h₃ hn'⟩
        right
        right
        left
        refine ⟨w.im, ⟨hp, by linarith [lt_of_le_of_ne h₁ (Ne.symm hz₁)]⟩, ?_⟩
        rw [hEq, show 1 - w.re - w.im = 0 by linarith, show 1 - w.im = w.re by linarith, zero_smul, zero_add]

private noncomputable def closedPotential (K : Set ℂ) (U : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z ∈ K then 1 else if z ∈ unitDisk then U z else 0

private theorem closedPotential_eqOn_exterior {K : Set ℂ} (U : ℂ → ℝ) :
    EqOn (closedPotential K U) U (exterior K) :=
  fun z hz => by rw [closedPotential, if_neg hz.2, if_pos (show z ∈ unitDisk from hz.1)]

private theorem closedPotential_harmonic {K : Set ℂ} (hK : IsClosed K) {U : ℂ → ℝ}
    (hU : HarmonicOnNhd U (exterior K)) : HarmonicOnNhd (closedPotential K U) (exterior K) := by
  intro z hz
  have he : closedPotential K U =ᶠ[𝓝 z] U := by
    filter_upwards [(Metric.isOpen_ball.sdiff hK).mem_nhds hz] with w hw
    exact closedPotential_eqOn_exterior U hw
  exact (harmonicAt_congr_nhds he).2 (hU z hz)

private theorem DirichletLimit.closedPotential_ae {K : Set ℂ} (p : DirichletLimit K) {U : ℂ → ℝ}
    (ha : U =ᵐ[(volume : Measure ℂ)] p.value) :
    closedPotential K U =ᵐ[(volume : Measure ℂ)] p.value := by
  filter_upwards [ha, p.value_ae] with z hz hv
  by_cases hK : z ∈ K
  · simp [closedPotential, hK, hv.2.1 hK]
  · by_cases hD : z ∈ unitDisk
    · simp [closedPotential, hK, hD, hz]
    · simp [closedPotential, hK, hD, hv.2.2 hD]

private theorem DirichletLimit.closedPotential_range {K : Set ℂ} (p : DirichletLimit K)
    (hK : IsClosed K) {U : ℂ → ℝ} (hU : HarmonicOnNhd U (exterior K))
    (ha : U =ᵐ[(volume : Measure ℂ)] p.value) (z : ℂ) :
    closedPotential K U z ∈ Icc 0 1 := by
  by_cases hz : z ∈ K
  · simp [closedPotential, hz]
  · by_cases hD : z ∈ unitDisk
    · simpa [closedPotential, hz, hD] using p.range_harmonic hK hU ha z ⟨hD, hz⟩
    · simp [closedPotential, hz, hD]

private theorem DirichletLimit.closedPotential_continuousAt_off_vertices {a b c : ℂ} (h : IsTriangle a b c)
    (p : DirichletLimit (hypTriangle a b c)) {U : ℂ → ℝ}
    (hU : HarmonicOnNhd U (exterior (hypTriangle a b c)))
    (ha : U =ᵐ[(volume : Measure ℂ)] p.value) :
    ∀ z ∉ triangleVertices a b c, ContinuousAt (closedPotential (hypTriangle a b c) U) z := by
  let K := hypTriangle a b c
  let V := closedPotential K U
  have hK : IsCompact K := hypTriangle_compact a b c
  have hKD : K ⊆ unitDisk := hypTriangle_in_disk h.1 h.2.1 h.2.2.1
  have htrace (z : ℂ) (hz : z ∈ K)
      (he : ∃ r > 0, ∃ T : ℂ → ℝ, HarmonicOnNhd T (Metric.ball z r) ∧ T z = 1 ∧
        EqOn T U (Metric.ball z r ∩ exterior K)) : ContinuousAt V z := by
    obtain ⟨r, hr, T, hT, hTz, hTV⟩ := he
    have hC : ContinuousAt T z := (hT z (Metric.mem_ball_self hr)).1.continuousAt
    have hzV : V z = 1 := if_pos hz
    apply Metric.continuousAt_iff.2
    intro ε hε
    obtain ⟨δ, hδ, hTε⟩ := Metric.continuousAt_iff.1 hC ε hε
    have hzD : ‖z‖ < 1 := mem_unitDisk.mp (hKD hz)
    refine ⟨min δ (min r (1 - ‖z‖)), lt_min hδ (lt_min hr (sub_pos.mpr hzD)), fun w hw => ?_⟩
    by_cases hwK : w ∈ K
    · rw [show V w = 1 from if_pos hwK, hzV, dist_self]
      exact hε
    · have hwD : w ∈ unitDisk := by
        rw [unitDisk, Metric.mem_ball, dist_zero_right]
        have hd := dist_triangle w z 0
        rw [dist_zero_right, dist_zero_right] at hd
        linarith [(lt_min_iff.mp (lt_min_iff.mp hw).2).2]
      have hT' := hTV (show w ∈ Metric.ball z r ∩ exterior K from
        ⟨(lt_min_iff.mp (lt_min_iff.mp hw).2).1, hwD, hwK⟩)
      rw [show V w = U w by simp [V, closedPotential, hwK, hwD], hzV, ← hT', ← hTz]
      exact hTε (lt_min_iff.mp hw).1
  intro z hzV
  by_cases hzK : z ∈ K
  · rcases triangleInterior_or_edge_or_vertex h hzK with hi | hv | he | he | he
    · have hz : V =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [mem_interior_iff_mem_nhds.mp hi] with w hw
        exact if_pos hw
      exact continuousAt_const.congr hz.symm
    · exact (hzV hv).elim
    · obtain ⟨t, ht, rfl⟩ := he
      exact htrace _ hzK (p.side_extension h hU ha ht)
    · obtain ⟨t, ht, rfl⟩ := he
      have hr := triangle_rotate_vertices a b c
      apply htrace _ hzK
      rw [show K = hypTriangle b c a from hr]
      exact (p.relabel hr).side_extension (triangle_isTriangle_rotate h) (hr ▸ hU)
        (by simpa only [DirichletLimit.relabel_value] using ha) ht
    · obtain ⟨t, ht, rfl⟩ := he
      have hr := (triangle_rotate_vertices a b c).trans (triangle_rotate_vertices b c a)
      apply htrace _ hzK
      rw [show K = hypTriangle c a b from hr]
      exact (p.relabel hr).side_extension (triangle_isTriangle_rotate (triangle_isTriangle_rotate h))
        (hr ▸ hU) (by simpa only [DirichletLimit.relabel_value] using ha) ht
  · by_cases hz : z ∈ unitDisk
    · apply (hU z ⟨hz, hzK⟩).1.continuousAt.congr
      filter_upwards [(Metric.isOpen_ball.sdiff hK.isClosed).mem_nhds ⟨hz,hzK⟩] with w hw
      exact (closedPotential_eqOn_exterior U hw).symm
    · obtain ⟨R, hR₀, hR₁, hRK⟩ := norm_outer_bound hK hKD
      have hN : 1 ≤ ‖z‖ := by simpa [unitDisk, Metric.mem_ball] using hz
      have hz₀ : V z = 0 := by simp [V, closedPotential, hzK, hz]
      apply Metric.continuousAt_iff.2
      intro ε hε
      obtain ⟨T, hT, hval⟩ := p.uniform_small_outer hK.isClosed hU ha hR₀ hR₁ hRK hε
      let S := max T R
      have hS : S < 1 := max_lt hT hR₁
      refine ⟨1 - S, sub_pos.mpr hS, fun w hw => ?_⟩
      change dist (V w) (V z) < ε
      have hw' : S < ‖w‖ := by
        have hd := dist_triangle z w 0
        rw [dist_zero_right, dist_zero_right, dist_comm z w] at hd
        linarith
      have hwK : w ∉ K := fun h => (max_lt_iff.mp hw').2.not_ge (hRK _ h)
      by_cases hwD : w ∈ unitDisk
      · rw [hz₀, show V w = U w by simp [V, closedPotential, hwK, hwD], Real.dist_eq, sub_zero]
        exact hval _ (max_lt_iff.mp hw').1 (mem_unitDisk.mp hwD)
      · simpa [V, closedPotential, hwK, hwD, hz₀] using hε

end

section

open Complex
open scoped Real

private theorem slit_angle_bound {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ M > 0, M < Real.pi ∧ ∀ z : ℂ, ‖z‖ = 1 → δ ≤ ‖z + 1‖ →
      z ∈ Complex.slitPlane ∧ |Complex.arg z| ≤ M := by
  let C : Set ℂ := {z | ‖z‖ = 1 ∧ δ ≤ ‖z + 1‖}
  have hCc : IsClosed C := (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_le continuous_const (continuous_id.add continuous_const).norm)
  have hC : IsCompact C := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hCc
    (fun z hz => by rw [Metric.mem_closedBall, dist_zero_right, hz.1])
  have hS : C ⊆ Complex.slitPlane := by
    intro z hz
    have hn : z ≠ 0 := fun h => by
      have hx := hz.1
      simp [h] at hx
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨fun hp => ?_, hn⟩
    obtain ⟨hRe, hIm⟩ := Complex.arg_eq_pi_iff.mp hp
    have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hIm)
    have hr : z.re = -1 := by
      have he := hz.1
      rw [hz', Complex.norm_real, Real.norm_eq_abs, abs_of_neg hRe] at he
      linarith
    rw [hr, Complex.ofReal_neg, Complex.ofReal_one] at hz'
    have he := hz.2
    change δ ≤ ‖z + 1‖ at he
    rw [hz', neg_add_cancel, norm_zero] at he
    exact hδ.not_ge he
  have hne : C.Nonempty := ⟨1, norm_one, hδ₁.trans (by norm_num)⟩
  obtain ⟨z, hz, hm⟩ := hC.exists_isMaxOn hne ((Complex.continuousOn_arg.mono hS).abs)
  have hA : |Complex.arg z| < Real.pi := abs_lt.mpr
    ⟨Complex.neg_pi_lt_arg z, (Complex.arg_le_pi z).lt_of_ne (Complex.slitPlane_arg_ne_pi (hS hz))⟩
  let M := (Real.pi + |Complex.arg z|) / 2
  have hM : 0 < M := by dsimp [M]; linarith [Real.pi_pos, abs_nonneg (Complex.arg z)]
  refine ⟨M, hM, by dsimp [M]; linarith, fun w h₁ h₂ => ⟨hS ⟨h₁,h₂⟩, ?_⟩⟩
  exact (hm (show w ∈ C from ⟨h₁,h₂⟩)).trans (by dsimp [M]; linarith)

private theorem wedge_barrier {a : ℂ} (ha : ‖a‖ = 1) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ α > (1 / 2 : ℝ), ∃ d > (0 : ℝ), ∃ B : ℂ → ℝ,
      ∀ z : ℂ, 0 < ‖z‖ → δ * ‖z‖ ≤ ‖a * z + (‖z‖ : ℂ)‖ →
        d * ‖z‖ ^ α ≤ B z ∧ B z ≤ ‖z‖ ^ α ∧ HarmonicAt B z ∧
        HarmonicAt (fun z : ℂ => Real.log ‖z‖) z := by
  obtain ⟨M, hM, hMπ, hA⟩ := slit_angle_bound hδ hδ₁
  let α := (1 / 2 + Real.pi / (2 * M)) / 2
  have hα : 1 / 2 < α := by
    have hh : 1 / 2 < Real.pi / (2 * M) :=
      (lt_div_iff₀ (by positivity : 0 < 2 * M)).2 (by linarith)
    dsimp [α]
    linarith
  have hα₀ : 0 < α := by linarith
  have hαM : α * M < Real.pi / 2 := by
    have he : α * M = (M + Real.pi) / 4 := by dsimp [α]; field_simp [hM.ne']; ring
    rw [he]
    linarith
  let I := Icc (-M) M
  obtain ⟨θ, hθ, hm⟩ := (isCompact_Icc (a := -M) (b := M)).exists_isMinOn
    ⟨0, by constructor <;> linarith⟩ ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
  let d := Real.cos (α * θ)
  have hd : 0 < d := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hθ.1 hα₀.le]
    · exact (mul_le_mul_of_nonneg_left hθ.2 hα₀.le).trans_lt hαM
  let B := fun z : ℂ => (Complex.exp ((α : ℂ) * Complex.log (a * z))).re
  refine ⟨α, hα, d, hd, B, fun z hz haZ => ?_⟩
  let w := a * z
  have hw : ‖w‖ = ‖z‖ := by simp [w, norm_mul, ha]
  let u : ℂ := (‖z‖⁻¹ : ℝ) * w
  have hu : ‖u‖ = 1 := by
    rw [show u = ((‖z‖⁻¹ : ℝ) : ℂ) * w from rfl, norm_mul, Complex.norm_real, hw,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz), inv_mul_cancel₀ hz.ne']
  have huDist : δ ≤ ‖u + 1‖ := by
    have he : u + 1 = ((‖z‖⁻¹ : ℝ) : ℂ) * (w + (‖z‖ : ℂ)) := by
      unfold u
      rw [mul_add, ← Complex.ofReal_mul, inv_mul_cancel₀ hz.ne', Complex.ofReal_one]
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz),
      ← div_eq_inv_mul]
    exact (le_div_iff₀ hz).mpr haZ
  have huArg : Complex.arg u = Complex.arg w := Complex.arg_real_mul w (inv_pos.mpr hz)
  have hSlit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
    ⟨fun hh => Complex.slitPlane_arg_ne_pi (hA u hu huDist).1 (huArg.trans hh),
      norm_ne_zero_iff.mp (hw ▸ hz.ne')⟩
  have hArg : Complex.arg w ∈ I := abs_le.mp (huArg ▸ (hA u hu huDist).2)
  have hb : B z = ‖z‖ ^ α * Real.cos (α * Complex.arg w) := by
    change (Complex.exp ((α : ℂ) * Complex.log w)).re = _
    rw [Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.log_re, Complex.log_im, zero_mul, sub_zero, zero_mul, add_zero, hw,
      Real.rpow_def_of_pos hz, mul_comm α (Real.log ‖z‖)]
  have hwA : AnalyticAt ℂ (fun x : ℂ => a * x) z := by fun_prop
  have hwLog : AnalyticAt ℂ Complex.log (a * z) := analyticAt_clog hSlit
  have hlog : AnalyticAt ℂ (fun x : ℂ => Complex.log (a * x)) z :=
    hwLog.comp hwA
  have hbA : AnalyticAt ℂ (fun x : ℂ => Complex.exp ((α : ℂ) * Complex.log (a * x))) z :=
    (analyticAt_const.mul hlog).cexp
  have hl : HarmonicAt (fun x : ℂ => Real.log ‖x‖) z := by
    convert hlog.harmonicAt_re using 1
    funext x
    rw [Complex.log_re, norm_mul, ha, one_mul]
  refine ⟨?_, ?_, hbA.harmonicAt_re, hl⟩
  · rw [hb, mul_comm d]
    exact mul_le_mul_of_nonneg_left (hm hArg) (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [hb]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) _) (Real.cos_le_one _)

private theorem corner_bound {K : Set ℂ} (hK : IsClosed K) {U : ℂ → ℝ}
    (hU : HarmonicOnNhd U (exterior K)) (hur : ∀ z, U z ∈ Icc 0 1) (hUK : ∀ z ∈ K, U z = 1)
    {R : ℝ} (hR : 0 < R) (hR₁ : R < 1)
    (hCont : ∀ z, 0 < ‖z‖ → ‖z‖ ≤ R → ContinuousAt U z)
    {a : ℂ} (ha : ‖a‖ = 1) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hCone : ∀ z ∉ K, 0 < ‖z‖ → ‖z‖ ≤ R → δ * ‖z‖ ≤ ‖a * z + (‖z‖ : ℂ)‖) :
    ∃ α > (1 / 2 : ℝ), ∃ A > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      1 - U z ≤ A * ‖z‖ ^ α := by
  obtain ⟨α, hα, d, hd, B, hB⟩ := wedge_barrier ha hδ hδ₁
  let A := (d * R ^ α)⁻¹
  have hA₀ : 0 < d * R ^ α := mul_pos hd (Real.rpow_pos_of_pos hR _)
  have hA : 0 < A := inv_pos.mpr hA₀
  refine ⟨α, hα, A, hA, fun z hz hzR => ?_⟩
  by_cases hzK : z ∈ K
  · rw [hUK _ hzK, sub_self]
    exact mul_nonneg hA.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hDiff (ρ : ℝ) (hρ : 0 < ρ) (hρz : ρ < ‖z‖) :
      1 - U z ≤ A * ‖z‖ ^ α + (Real.log R - Real.log ‖z‖) / (Real.log R - Real.log ρ) := by
    let D : Set ℂ := Kᶜ ∩ {w | ‖w‖ ∈ Ioo ρ R}
    have hDo : IsOpen D := hK.isOpen_compl.inter (isOpen_Ioo.preimage continuous_norm)
    have hC : closure D ⊆ {w : ℂ | ‖w‖ ∈ Icc ρ R ∧
        δ * ‖w‖ ≤ ‖a * w + (‖w‖ : ℂ)‖} := by
      have hc₁ : IsClosed {w : ℂ | δ * ‖w‖ ≤ ‖a * w + (‖w‖ : ℂ)‖} :=
        isClosed_le (by fun_prop) (by fun_prop)
      change closure D ⊆ ((fun w : ℂ => ‖w‖) ⁻¹' Icc ρ R) ∩ {w | δ * ‖w‖ ≤ ‖a * w + (‖w‖ : ℂ)‖}
      apply closure_minimal _ ((isClosed_Icc.preimage continuous_norm).inter hc₁)
      intro w hw
      exact ⟨⟨hw.2.1.le, hw.2.2.le⟩, hCone _ hw.1 (hρ.trans hw.2.1) hw.2.2.le⟩
    have hC' : closure D ⊆ Metric.closedBall 0 R := fun w hw => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hC hw).1.2
    have hc : IsCompact (closure D) := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hC'
    have hCl : closure D ≠ univ := fun hh => by
      have hp := (hC (show (0 : ℂ) ∈ closure D by rw [hh]; trivial)).1.1
      simp at hp
      linarith
    have hlog : 0 < Real.log R - Real.log ρ :=
      sub_pos.mpr (Real.strictMonoOn_log hρ hR (hρz.trans hzR))
    let J := fun w : ℂ => (Real.log R - Real.log ‖w‖) / (Real.log R - Real.log ρ)
    let F := fun w : ℂ => A * B w + J w - (1 - U w)
    have hdom (w : ℂ) (hw : w ∈ closure D) := hB w (hρ.trans_le (hC hw).1.1) (hC hw).2
    have hFc : ContinuousOn F (closure D) := by
      intro w hw
      have hH := hdom w hw
      exact ((continuousAt_const.mul hH.2.2.1.1.continuousAt).add
        ((continuousAt_const.sub hH.2.2.2.1.continuousAt).div_const _)).sub
        (continuousAt_const.sub (hCont _ (hρ.trans_le (hC hw).1.1) (hC hw).1.2)) |>.continuousWithinAt
    have hFH : HarmonicOnNhd F D := by
      intro w hw
      have hH := hdom w (subset_closure hw)
      have hwD : w ∈ exterior K := ⟨by simp [Metric.mem_ball]; exact hw.2.2.trans hR₁, hw.1⟩
      have h := ((hH.2.2.1.const_smul (c := A)).add
        (((harmonicAt_const (Real.log R)).sub hH.2.2.2).const_smul
          (c := (Real.log R - Real.log ρ)⁻¹))).sub ((harmonicAt_const (1 : ℝ)).sub (hU _ hwD))
      refine (harmonicAt_congr_nhds ?_).mp h
      exact Eventually.of_forall fun v => by simp [F, J, smul_eq_mul, div_eq_mul_inv, mul_comm]
    have hBoundary (w : ℂ) (hw : w ∈ frontier D) : 0 ≤ F w := by
      have hs := hC hw.1
      have hH := hdom w hw.1
      have hwp := hρ.trans_le hs.1.1
      have hBn : 0 ≤ B w := (mul_nonneg hd.le (Real.rpow_nonneg (norm_nonneg _) _)).trans hH.1
      have hJn : 0 ≤ J w := div_nonneg
        (sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn hwp hR hs.1.2)) hlog.le
      have hUn := (hur w).1
      by_cases hi : ‖w‖ = ρ
      · have hJ : J w = 1 := by dsimp [J]; rw [hi, div_self hlog.ne']
        dsimp only [F]
        rw [hJ]
        linarith [mul_nonneg hA.le hBn]
      · by_cases he : ‖w‖ = R
        · have hb : 1 ≤ A * B w := by
            have h := mul_le_mul_of_nonneg_left hH.1 hA.le
            rw [he, show A * (d * R ^ α) = 1 from inv_mul_cancel₀ hA₀.ne'] at h
            exact h
          dsimp only [F]
          linarith
        · have hwK : w ∈ K := by
            by_contra hn
            have hh : w ∈ D := ⟨hn, lt_of_le_of_ne hs.1.1 (Ne.symm hi), lt_of_le_of_ne hs.1.2 he⟩
            exact hw.2 (hDo.interior_eq.symm ▸ hh)
          dsimp only [F]
          rw [hUK _ hwK, sub_self, sub_zero]
          exact add_nonneg (mul_nonneg hA.le hBn) hJn
    have hzD : z ∈ D := ⟨hzK, hρz, hzR⟩
    have h := harmonic_nonneg_from_frontier hDo hc hCl hFc hFH hBoundary z (subset_closure hzD)
    have hq := mul_le_mul_of_nonneg_left (hdom z (subset_closure hzD)).2.1 hA.le
    dsimp only [F, J] at h
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  let N := Real.log R - Real.log ‖z‖
  have hN : 0 < N := sub_pos.mpr (Real.strictMonoOn_log hz hR hzR)
  let k := N + N / ε + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hkN : N < k := by dsimp [k]; linarith [div_nonneg hN.le hε.le]
  let ρ := R * Real.exp (-k)
  have hρ : 0 < ρ := mul_pos hR (Real.exp_pos _)
  have hρLog : Real.log ρ = Real.log R - k := by
    dsimp [ρ]
    rw [Real.log_mul hR.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hρz : ρ < ‖z‖ := by
    apply (Real.strictMonoOn_log.lt_iff_lt hρ hz).mp
    rw [hρLog]
    dsimp [N] at hkN
    linarith
  have h := hDiff ρ hρ hρz
  have hle : N / (Real.log R - Real.log ρ) ≤ ε := by
    rw [hρLog, sub_sub_cancel, div_le_iff₀ hk]
    have hq : N / ε * ε = N := div_mul_cancel₀ _ hε.ne'
    dsimp only [k]
    rw [mul_add, mul_add, mul_comm ε (N / ε), hq]
    nlinarith only [mul_nonneg hε.le hN.le, hε.le]
  exact h.trans (add_le_add_right hle _)

end

private theorem triangle_cone_at_zero {b c : ℂ} (h : IsTriangle 0 b c) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ R > (0 : ℝ), R < 1 ∧
      ∀ z ∉ hypTriangle 0 b c, 0 < ‖z‖ → ‖z‖ ≤ R → δ * ‖z‖ ≤ ‖a * z + (‖z‖ : ℂ)‖ := by
  let L := triangleLinear 0 b c
  have hL : L.det ≠ 0 := fun he => h.2.2.2 ((triangleLinear_det_zero_iff 0 b c).mp he)
  let E := (L.toLinearMap.equivOfDetNeZero hL).toContinuousLinearEquiv
  let B : ℂ →L[ℝ] ℂ := E.symm.toContinuousLinearMap
  let w : ℂ := 1 + Complex.I
  have hw : w ≠ 0 := fun he => by have hh := congrArg Complex.re he; norm_num [w] at hh
  let v := E w
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (fun he => hw (E.injective ((map_zero E).symm ▸ he)))
  let e : ℂ := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [show e = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le), inv_mul_cancel₀ hv.ne']
  have hBe : B e = ‖v‖⁻¹ • w := by
    change E.symm (‖v‖⁻¹ • E w) = _
    rw [map_smul, ContinuousLinearEquiv.symm_apply_apply]
  let D : Set ℂ := {x | 0 < (B x).re ∧ 0 < (B x).im}
  have hD : IsOpen D := (isOpen_lt continuous_const (Complex.continuous_re.comp B.continuous)).inter
    (isOpen_lt continuous_const (Complex.continuous_im.comp B.continuous))
  have heD : e ∈ D := by
    change 0 < (B e).re ∧ 0 < (B e).im
    rw [hBe]
    simp [w, Complex.smul_re, Complex.smul_im, smul_eq_mul, inv_pos.mpr hv]
  obtain ⟨d, hd, hDe⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds heD)
  let δ := min 1 d
  let R := 1 / (4 * (‖B‖ + 1))
  have hδ : 0 < δ := lt_min zero_lt_one hd
  have hR : 0 < R := by dsimp [R]; positivity
  have hR₁ : R < 1 := (div_lt_one (by positivity)).mpr (by linarith [norm_nonneg B])
  let a := -conj e
  have ha : ‖a‖ = 1 := by simp [a, he]
  have hae : a * e = -1 := by
    have hsq : Complex.normSq e = 1 := by rw [Complex.normSq_eq_norm_sq, he, one_pow]
    rw [show a = -conj e from rfl, neg_mul, mul_comm (conj e) e, Complex.mul_conj, hsq, Complex.ofReal_one]
  refine ⟨a, ha, δ, hδ, min_le_left .., R, hR, hR₁, fun z hzK hz hzR => ?_⟩
  by_contra! hn
  let x : ℂ := ‖z‖⁻¹ • z
  have hx : ‖x‖ = 1 := by
    rw [show x = ‖z‖⁻¹ • z from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne']
  have hzx : ‖z‖ • x = z := by
    rw [show x = ‖z‖⁻¹ • z from rfl, smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
  have hdist : ‖x - e‖ = ‖z‖⁻¹ * ‖a * z + (‖z‖ : ℂ)‖ := by
    have hf : a * (x - e) = ‖z‖⁻¹ • (a * z + (‖z‖ : ℂ)) := by
      rw [mul_sub, hae, sub_neg_eq_add, show x = ‖z‖⁻¹ • z from rfl, mul_smul_comm, smul_add,
        show ‖z‖⁻¹ • (‖z‖ : ℂ) = 1 by rw [Complex.real_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hz.ne', Complex.ofReal_one]]
    have hfan := congrArg norm hf
    rwa [norm_mul, ha, one_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz.le)] at hfan
  have hxD : x ∈ D := hDe (by
    rw [Metric.mem_ball, dist_eq_norm, hdist, ← div_eq_inv_mul]
    exact ((div_lt_iff₀ hz).mpr hn).trans_le (show δ ≤ d from min_le_right 1 d))
  let t := 2 / (1 + ‖z‖ ^ 2) * ‖z‖
  have ht₀ : 0 < t := mul_pos (by positivity) hz
  have ht : t ≤ 2 * ‖z‖ := by
    apply mul_le_mul_of_nonneg_right _ hz.le
    exact div_le_self (by norm_num) (le_add_of_nonneg_right (sq_nonneg _))
  have hP : poincareToKlein z = t • x := by
    rw [poincareToKlein_smul, Complex.normSq_eq_norm_sq]
    change (2 * (1 + ‖z‖ ^ 2)⁻¹ : ℝ) • z = t • x
    calc
      _ = (2 * (1 + ‖z‖ ^ 2)⁻¹ : ℝ) • (‖z‖ • x) :=
        congrArg ((2 * (1 + ‖z‖ ^ 2)⁻¹ : ℝ) • ·) hzx.symm
      _ = _ := by simp only [t, div_eq_mul_inv, smul_smul]
  let y := B (poincareToKlein z)
  have hy : y = t • B x := by
    change B (poincareToKlein z) = _
    rw [hP, map_smul]
  have hBx : ‖B x‖ ≤ ‖B‖ := by simpa only [hx, mul_one] using B.le_opNorm x
  have hxD' : 0 < (B x).re ∧ 0 < (B x).im := hxD
  have hyS : y ∈ simplex := by
    rw [hy]
    change 0 ≤ (t • B x).re ∧ 0 ≤ (t • B x).im ∧ (t • B x).re + (t • B x).im ≤ 1
    simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
    refine ⟨mul_nonneg ht₀.le hxD'.1.le, mul_nonneg ht₀.le hxD'.2.le, ?_⟩
    have hBx' : (B x).re + (B x).im ≤ 2 * ‖B‖ := by
      linarith [Complex.re_le_norm (B x), Complex.im_le_norm (B x)]
    rw [← mul_add]
    refine (mul_le_mul_of_nonneg_left hBx' ht₀.le).trans ?_
    have him := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2 * ‖B‖)
    have hrm := mul_le_mul_of_nonneg_right hzR (by positivity : 0 ≤ 4 * ‖B‖)
    have heR : R * (4 * (‖B‖ + 1)) = 1 := by dsimp [R]; field_simp
    nlinarith only [him, hrm, heR, hR.le]
  apply hzK
  refine ⟨poincareToKlein z, ?_, klein_inverse_right (hzR.trans_lt hR₁)⟩
  rw [← triangleAffine_image]
  refine ⟨y, hyS, ?_⟩
  change 0 + E (E.symm (poincareToKlein z)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply, zero_add]

private theorem diskMove_corner_dist {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖diskMove a z‖ ≤ (1 - ‖a‖)⁻¹ * ‖z - a‖ := by
  have hp : 0 < 1 - ‖a‖ := sub_pos.mpr ha
  have hd : 1 - ‖a‖ ≤ ‖1 - conj a * z‖ := by
    have h := norm_add_le (1 - conj a * z) (conj a * z)
    rw [sub_add_cancel, norm_one, norm_mul, Complex.norm_conj] at h
    have he := mul_le_of_le_one_right (norm_nonneg a) hz.le
    linarith
  unfold diskMove
  rw [norm_div, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hp hd

private theorem DirichletLimit.corner_power_bound {a b c : ℂ} (h : IsTriangle a b c)
    (p : DirichletLimit (hypTriangle a b c)) {U : ℂ → ℝ}
    (hU : HarmonicOnNhd U (exterior (hypTriangle a b c)))
    (ha : U =ᵐ[(volume : Measure ℂ)] p.value) :
    let v := kleinToPoincare a
    ∃ α > (1 / 2 : ℝ), ∃ A > (0 : ℝ), ∃ R > (0 : ℝ), Metric.closedBall v R ⊆ unitDisk ∧
      ∀ z ∈ Metric.closedBall v R, |1 - closedPotential (hypTriangle a b c) U z| ≤ A * ‖z - v‖ ^ α := by
  let v := kleinToPoincare a
  let K := hypTriangle a b c
  let V := closedPotential K U
  have hv : ‖v‖ < 1 := kleinToPoincare_in_disk h.1
  let g := DiskIso.translate v hv
  let f := DiskAut.translate v hv
  have hz0 : g.map a = 0 := kleinMove_to_zero h.1
  let b' := g.map b
  let c' := g.map c
  let K' := hypTriangle 0 b' c'
  have hTr := g.isTriangle h
  change IsTriangle (g.map a) b' c' at hTr
  rw [hz0] at hTr
  have hImg : f.forward '' K = K' := by
    change diskMove v '' hypTriangle a b c = _
    rw [diskMove_image_hypTriangle hv h.1 h.2.1 h.2.2.1]
    change hypTriangle (g.map a) b' c' = _
    rw [hz0]
  have hKD : K ⊆ unitDisk := hypTriangle_in_disk h.1 h.2.1 h.2.2.1
  have hTransport := p.harmonic_transport_image (hypTriangle_compact _ _ _) hKD f hU ha
  change ∃ q : DirichletLimit (f.forward '' K), ∃ U' : ℂ → ℝ,
    HarmonicOnNhd U' (exterior (f.forward '' K)) ∧ U' =ᵐ[(volume : Measure ℂ)] q.value ∧
    EqOn U' (U ∘ f.backward) (exterior (f.forward '' K)) at hTransport
  rw [hImg] at hTransport
  obtain ⟨q,U',hU',hUa',hUE⟩ := hTransport
  let V' := closedPotential K' U'
  have hK'c : IsClosed K' := (hypTriangle_compact _ _ _).isClosed
  have hVr (z : ℂ) : V' z ∈ Icc 0 1 := q.closedPotential_range hK'c hU' hUa' z
  have hV'1 (z : ℂ) (hz : z ∈ K') : V' z = 1 := if_pos hz
  have hH' : HarmonicOnNhd V' (exterior K') := closedPotential_harmonic hK'c hU'
  obtain ⟨A, hA, δ, hδ, hδ₁, R, hR, hR₁, hcone⟩ := triangle_cone_at_zero hTr
  have hb₀ : b' ≠ 0 := Ne.symm (triangle_vertex_ne hTr)
  have hc₀ : c' ≠ 0 := triangle_vertex_ne (triangle_isTriangle_rotate (triangle_isTriangle_rotate hTr))
  have hnorm {w : ℂ} (hw : ‖w‖ < 1) (hn : w ≠ 0) : 0 < ‖kleinToPoincare w‖ := by
    apply norm_pos_iff.mpr
    intro he
    apply hn
    have hh := klein_inverse_left hw
    simpa [he, poincareToKlein] using hh.symm
  have hvb := hnorm hTr.2.1 hb₀
  have hvc := hnorm hTr.2.2.1 hc₀
  let S := min R (min (‖kleinToPoincare b'‖ / 2) (‖kleinToPoincare c'‖ / 2))
  have hS : 0 < S := lt_min hR (lt_min (half_pos hvb) (half_pos hvc))
  have hSR : S ≤ R := min_le_left .. 
  have hS₁ : S < 1 := hSR.trans_lt hR₁
  have hVC (z : ℂ) (hz : 0 < ‖z‖) (hzS : ‖z‖ ≤ S) : ContinuousAt V' z := by
    apply q.closedPotential_continuousAt_off_vertices hTr hU' hUa'
    intro hZ
    simp only [triangleVertices, mem_insert_iff, mem_singleton_iff] at hZ
    rcases hZ with he | he | he
    · rw [he, show kleinToPoincare 0 = 0 by simp [kleinToPoincare], norm_zero] at hz
      linarith
    · rw [he] at hzS
      linarith [hzS.trans ((min_le_right ..).trans (min_le_left ..))]
    · rw [he] at hzS
      linarith [hzS.trans ((min_le_right ..).trans (min_le_right ..))]
  obtain ⟨α, hα, D, hD, hB⟩ := corner_bound (hypTriangle_compact _ _ _).isClosed hH' hVr hV'1
    hS hS₁ hVC hA hδ hδ₁ (fun z hz hn hs => hcone z hz hn (hs.trans hSR))
  let ρ := (1 - ‖v‖) * S / 2
  have hp : 0 < 1 - ‖v‖ := sub_pos.mpr hv
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρp : ρ < 1 - ‖v‖ := by
    dsimp [ρ]
    nlinarith [mul_pos hp (sub_pos.mpr hS₁)]
  have hρD : Metric.closedBall v ρ ⊆ unitDisk := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [unitDisk, Metric.mem_ball, dist_zero_right]
    have hh := norm_add_le v (z - v)
    rw [show v + (z - v) = z by abel] at hh
    linarith
  let C := D * ((1 - ‖v‖)⁻¹) ^ α
  have hα₀ : 0 < α := by linarith
  refine ⟨α, hα, C, mul_pos hD (Real.rpow_pos_of_pos (inv_pos.mpr hp) _), ρ, hρ, hρD, fun z hz => ?_⟩
  have hVr₀ := (p.closedPotential_range (hypTriangle_compact _ _ _).isClosed hU ha z).2
  rw [abs_of_nonneg (sub_nonneg.mpr hVr₀)]
  change 1 - V z ≤ C * ‖z - v‖ ^ α
  by_cases he : z = v
  · rw [he]
    have hvK : v ∈ K := ⟨a, subset_convexHull ℝ _ (by simp), rfl⟩
    change 1 - V v ≤ _
    rw [show V v = 1 from if_pos hvK, sub_self]
    positivity
  · have hzD : z ∈ unitDisk := hρD hz
    have hZn : ‖z‖ < 1 := mem_unitDisk.mp hzD
    have hp0 : 0 < ‖f.forward z‖ := by
      apply norm_pos_iff.mpr
      intro he0
      have hvD : v ∈ unitDisk := mem_unitDisk.mpr hv
      have hfv : f.forward v = 0 := show diskMove v v = 0 by simp [diskMove]
      exact he (f.bij.injOn hzD hvD (he0.trans hfv.symm))
    have hzρ : ‖z - v‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hDn : ‖f.forward z‖ ≤ (1 - ‖v‖)⁻¹ * ‖z - v‖ := diskMove_corner_dist hv hZn
    have hsmall : ‖f.forward z‖ < S := hDn.trans_lt
      ((mul_le_mul_of_nonneg_left hzρ (inv_nonneg.mpr hp.le)).trans_lt (by
        dsimp [ρ]; field_simp [hp.ne']; linarith))
    have hEq : V' (f.forward z) = V z := by
      by_cases hzK : z ∈ K
      · have hfw : f.forward z ∈ K' := hImg ▸ mem_image_of_mem _ hzK
        exact (hV'1 _ hfw).trans (show V z = 1 from if_pos hzK).symm
      · have hfw := f.maps_exterior_image hKD (show z ∈ exterior K from ⟨hzD,hzK⟩)
        rw [hImg] at hfw
        exact (closedPotential_eqOn_exterior U' hfw).trans
          ((hUE hfw).trans ((congrArg U (f.left_inv hzD)).trans
            (closedPotential_eqOn_exterior U (show z ∈ exterior K from ⟨hzD,hzK⟩)).symm))
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hDn hα₀.le
    rw [Real.mul_rpow (inv_nonneg.mpr hp.le) (norm_nonneg _)] at hpow
    change 1 - V z ≤ _
    rw [← hEq]
    exact (hB _ hp0 hsmall).trans (by
      simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hpow hD.le)


section

open scoped Classical

private noncomputable def cornerBump : ContDiffBump (0 : ℂ) :=
  ⟨1,2,by norm_num,by norm_num⟩

private noncomputable def vertexCut (v : ℂ) (ρ : ℝ) (z : ℂ) : ℝ :=
  1 - cornerBump (ρ⁻¹ • (z - v))

private theorem vertexCut_smooth (v : ℂ) (ρ : ℝ) : ContDiff ℝ 2 (vertexCut v ρ) := by
  have hc : ContDiff ℝ 2 (fun z : ℂ => ρ⁻¹ • (z - v)) :=
    (contDiff_const (c := ρ⁻¹)).smul (contDiff_id.sub (contDiff_const (c := v)))
  exact contDiff_const.sub (cornerBump.contDiff.comp hc)

private theorem vertexCut_range (v : ℂ) (ρ : ℝ) (z : ℂ) : vertexCut v ρ z ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr cornerBump.le_one, sub_le_self _ cornerBump.nonneg⟩

private theorem vertexCut_eq_one {ρ : ℝ} (hρ : 0 < ρ) {v z : ℂ} (hz : 2 * ρ ≤ ‖z - v‖) :
    vertexCut v ρ z = 1 := by
  have hb : cornerBump (ρ⁻¹ • (z - v)) = 0 := by
    apply cornerBump.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← div_eq_inv_mul]
    exact (le_div_iff₀ hρ).mpr hz
  rw [vertexCut, hb, sub_zero]

private theorem vertexCut_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {v z : ℂ} (hz : ‖z - v‖ ≤ ρ) :
    vertexCut v ρ z = 0 := by
  have h : cornerBump (ρ⁻¹ • (z - v)) = 1 := by
    apply cornerBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), ← div_eq_inv_mul]
    exact (div_le_one hρ).mpr hz
  rw [vertexCut, h, sub_self]

private theorem vertexCut_zero_nhds {ρ : ℝ} (hρ : 0 < ρ) (v : ℂ) :
    vertexCut v ρ =ᶠ[𝓝 v] 0 := by
  filter_upwards [Metric.ball_mem_nhds v hρ] with z hz
  change vertexCut v ρ z = 0
  exact vertexCut_eq_zero hρ (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hz).le)

private theorem vertexCut_neg (v z : ℂ) (ρ : ℝ) : vertexCut v ρ (-z) = vertexCut (-v) ρ z := by
  unfold vertexCut
  rw [show -z - v = -(z - -v) by abel, smul_neg, cornerBump.neg]

private theorem vertexCut_deriv_bound :
    ∃ B ≥ (0 : ℝ), ∀ (v z : ℂ) (ρ : ℝ), 0 < ρ → ‖fderiv ℝ (vertexCut v ρ) z‖ ≤ B / ρ := by
  obtain ⟨B,hB,hB'⟩ := global_fderiv_bound (cornerBump.contDiff : ContDiff ℝ 1 cornerBump)
    cornerBump.hasCompactSupport
  refine ⟨B,hB,fun v z ρ hρ => ?_⟩
  let N := fun z : ℂ => ρ⁻¹ • (z-v)
  have hN : HasFDerivAt N (ρ⁻¹ • (1 : ℂ →L[ℝ] ℂ)) z :=
    ((hasFDerivAt_id z).sub_const v).const_smul (ρ⁻¹ : ℝ)
  have h := ((((cornerBump.contDiff : ContDiff ℝ 1 cornerBump).differentiable one_ne_zero (N z)).hasFDerivAt.comp z hN).const_sub
    (1 : ℝ)).fderiv
  change ‖fderiv ℝ (fun x => 1 - (cornerBump ∘ N) x) z‖ ≤ _
  rw [h, norm_neg]
  refine (opNorm_comp_le _ _).trans ?_
  have h₁ : ‖(1 : ℂ →L[ℝ] ℂ)‖ ≤ 1 := opNorm_le_bound _ (by norm_num) (by simp)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), div_eq_mul_inv]
  exact mul_le_mul (hB' _) (mul_le_of_le_one_right (inv_nonneg.mpr hρ.le) h₁) (by positivity) hB

end

private theorem corner_cutoff_approximation {K : Set ℂ} (p : DirichletLimit K)
    {v : ℂ} {R A α : ℝ} (hR : 0 < R) (hRD : Metric.closedBall v R ⊆ unitDisk)
    (hA : 0 < A) (hα : 1 / 2 < α)
    (hval : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ Metric.closedBall v R →
      |1 - p.value z| ≤ A * ‖z - v‖ ^ α) :
    Tendsto (fun r : ℝ => (∫ z in Metric.ball v r, ‖p.grad z‖ ^ 2) / r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨B, hB, hB'⟩ := vertexCut_deriv_bound
  let M := 16 * Real.pi * A ^ 2 * B ^ 2 * (2 : ℝ) ^ (2 * α)
  have hα₀ : 0 < α := by linarith
  have hα₁ : 0 < 2 * α - 1 := by linarith
  have hm : Tendsto (fun r : ℝ => M * r ^ (2 * α - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (2 * α - 1) (Or.inr hα₁.le)).const_mul M
    simpa [Real.zero_rpow hα₁.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hI : Integrable (fun z => ‖p.grad z‖ ^ 2) :=
    gradientSpace_sq_integrable p.grad
  apply squeeze_zero' ?_ ?_ hm
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun _ _ => sq_nonneg _))
      (show 0 < r from hr).le
  · filter_upwards [Ioc_mem_nhdsGT (half_pos hR)] with r hr
    have hr₀ := hr.1
    have h2R : 2 * r ≤ R := by linarith [hr.2]
    let W := Metric.closedBall v (2 * r)
    let φ : ℂ → ℝ := fun z => 1 - vertexCut v r z
    have hf : ContDiff ℝ 1 (vertexCut v r) := (vertexCut_smooth v r).of_le (by norm_num)
    have hφ : ContDiff ℝ 1 φ := contDiff_const.sub hf
    have hφ₁ (z : ℂ) : ‖φ z‖ ≤ 1 := by
      have h := vertexCut_range v r z
      change ‖1 - vertexCut v r z‖ ≤ 1
      rw [Real.norm_of_nonneg (sub_nonneg.mpr h.2)]
      linarith [h.1]
    have hφS : tsupport φ ⊆ W := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro z hz
      by_contra hn
      have hd : 2 * r ≤ ‖z - v‖ := (show 2 * r < ‖z - v‖ by
        simpa [W, Metric.mem_closedBall, dist_eq_norm] using hn).le
      exact hz (by simp [φ, vertexCut_eq_one hr₀ hd])
    have hWR : W ⊆ Metric.closedBall v R := Metric.closedBall_subset_closedBall h2R
    have hφ₀ (z : ℂ) (hz : z ∈ Metric.ball v r) : φ z = 1 := by
      have hh : ‖z - v‖ ≤ r := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hz).le
      simp [φ, vertexCut_eq_zero hr₀ hh]
    have hgrad (z : ℂ) : ‖gradient φ z‖ ≤ B / r := by
      rw [gradient_norm_eq, ((hf.differentiable one_ne_zero z).hasFDerivAt.const_sub (1 : ℝ)).fderiv,
        norm_neg]
      exact hB' v z r hr₀
    let F := fun z : ℂ => φ z ^ 2 * ‖p.grad z‖ ^ 2
    let Q := fun z : ℂ => (p.value z - 1) ^ 2 * ‖gradient φ z‖ ^ 2
    have hE : (∫ z in Metric.ball v r, ‖p.grad z‖ ^ 2) ≤ ∫ z, F z := by
      have hFi : Integrable F := by
        apply hI.mono' ((hφ.continuous.pow 2).aestronglyMeasurable.mul hI.aestronglyMeasurable)
        apply Eventually.of_forall
        intro z
        change ‖φ z ^ 2 * ‖p.grad z‖ ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (sq_nonneg _) (by
          have hh := (sq_le_sq₀ (norm_nonneg (φ z)) zero_le_one).2 (hφ₁ z)
          simpa [Real.norm_eq_abs] using hh)
      calc
        _ = ∫ z in Metric.ball v r, F z := by
          apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
          intro z hz
          simp [F, hφ₀ z hz]
        _ ≤ _ := setIntegral_le_integral hFi (Eventually.of_forall fun z => by dsimp [F]; positivity)
    have he := p.local_energy hφ (hφS.trans (hWR.trans hRD)) hφ₁
    have hQ₀ (z : ℂ) (hz : z ∉ W) : Q z = 0 := by
      have hd : fderiv ℝ φ z = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hφS h))).fderiv_eq]
        simp
      simp [Q, gradient, hd]
    let C := A ^ 2 * (2 * r) ^ (2 * α) * (B / r) ^ 2
    have hQ' : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ W → Q z ≤ C := by
      filter_upwards [hval] with z hz hwz
      have hzR := hz (hWR hwz)
      have hzW : ‖z - v‖ ≤ 2 * r := by simpa [W, Metric.mem_closedBall, dist_eq_norm] using hwz
      have hb := (hzR.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hzW hα₀.le) hA.le))
      have hs : (p.value z - 1) ^ 2 ≤ (A * (2 * r) ^ α) ^ 2 := by
        rw [show p.value z - 1 = -(1 - p.value z) by ring, neg_sq, ← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hb
      have hp : ((2 * r) ^ α) ^ 2 = (2 * r) ^ (2 * α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2 * r)]
        norm_num [mul_comm]
      rw [mul_pow, hp] at hs
      exact mul_le_mul hs ((sq_le_sq₀ (norm_nonneg _) (div_nonneg hB hr₀.le)).mpr (hgrad z))
        (sq_nonneg _) (by positivity)
    have hvol : (volume : Measure ℂ).real W = Real.pi * (2 * r) ^ 2 := by
      rw [show W = Metric.closedBall v (2 * r) from rfl, Measure.real, Complex.volume_closedBall]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r)]
      simp [mul_comm]
    have hQi : IntegrableOn Q W := by
      apply (integrableOn_const (C := C) (μ := volume) (s := W) (isCompact_closedBall _ _).measure_lt_top.ne).mono'
      · have hval : AEStronglyMeasurable (fun z => p.value z - (1 : ℝ)) volume :=
          (Lp.aestronglyMeasurable p.value).sub aestronglyMeasurable_const
        simp only [Q, gradient_norm_eq]
        exact ((hval.pow 2).mul ((hφ.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable).restrict
      · filter_upwards [ae_restrict_of_ae hQ', ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz hwz
        rw [Real.norm_of_nonneg (by dsimp [Q]; positivity)]
        exact hz hwz
    have hQq : (∫ z, Q z) ≤ C * (Real.pi * (2 * r) ^ 2) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hQ₀]
      have hi := integral_mono_ae hQi (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
        ((ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).2 hQ')
      rwa [setIntegral_const, hvol, smul_eq_mul, mul_comm (Real.pi * (2 * r) ^ 2) C] at hi
    have hBound := hE.trans (he.trans (mul_le_mul_of_nonneg_left hQq (by norm_num)))
    have hh : 4 * (C * (Real.pi * (2 * r) ^ 2)) = M * r ^ (2 * α) := by
      dsimp [C, M]
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hr₀.le]
      field_simp [hr₀.ne']
      <;> ring
    rw [hh] at hBound
    apply (div_le_iff₀ hr₀).2
    rw [show 2 * α = (2 * α - 1) + 1 by ring, Real.rpow_add hr₀, Real.rpow_one, ← mul_assoc] at hBound
    exact hBound

private theorem DirichletLimit.corner_energy {a b c : ℂ} (h : IsTriangle a b c)
    (p : DirichletLimit (hypTriangle a b c)) {U : ℂ → ℝ}
    (hU : HarmonicOnNhd U (exterior (hypTriangle a b c)))
    (ha : U =ᵐ[(volume : Measure ℂ)] p.value) :
    Tendsto (fun r : ℝ => (∫ z in Metric.ball (kleinToPoincare a) r, ‖p.grad z‖ ^ 2) / r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨α, hα, A, hA, R, hR, hRD, h⟩ := p.corner_power_bound h hU ha
  apply corner_cutoff_approximation p hR hRD hA hα
  filter_upwards [p.closedPotential_ae ha] with z hz hzR
  rw [← hz]
  exact h z hzR

private theorem DirichletLimit.closedPotential_continuous {a b c : ℂ} (h : IsTriangle a b c)
    (p : DirichletLimit (hypTriangle a b c)) {U : ℂ → ℝ}
    (hU : HarmonicOnNhd U (exterior (hypTriangle a b c)))
    (ha : U =ᵐ[(volume : Measure ℂ)] p.value) :
    Continuous (closedPotential (hypTriangle a b c) U) := by
  apply continuous_iff_continuousAt.2
  intro z
  by_cases hz : z ∈ triangleVertices a b c
  · have ht {a b c : ℂ} (h : IsTriangle a b c) (p : DirichletLimit (hypTriangle a b c))
        (hU : HarmonicOnNhd U (exterior (hypTriangle a b c)))
        (ha : U =ᵐ[(volume : Measure ℂ)] p.value) :
        ContinuousAt (closedPotential (hypTriangle a b c) U) (kleinToPoincare a) := by
      let v := kleinToPoincare a
      let V := closedPotential (hypTriangle a b c) U
      have hvK : v ∈ hypTriangle a b c := ⟨a, subset_convexHull ℝ _ (by simp), rfl⟩
      have hv : V v = 1 := by simp [V, closedPotential, hvK]
      obtain ⟨α, hα, A, hA, R, hR, hRD, hB⟩ := p.corner_power_bound h hU ha
      have hα₀ : 0 < α := by linarith
      change Tendsto V (𝓝 v) (𝓝 (V v))
      rw [hv, tendsto_iff_norm_sub_tendsto_zero]
      have he : ContinuousAt (fun z : ℂ => A * ‖z - v‖ ^ α) v := by
        have hn : ContinuousAt (fun z : ℂ => ‖z - v‖) v :=
          (continuousAt_id.sub continuousAt_const).norm
        exact continuousAt_const.mul ((Real.continuousAt_rpow_const _ α (Or.inr hα₀.le)).comp hn)
      have hZero : Tendsto (fun z : ℂ => A * ‖z - v‖ ^ α) (𝓝 v) (𝓝 0) := by
        simpa [Real.zero_rpow hα₀.ne'] using he.tendsto
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hZero
      filter_upwards [Metric.closedBall_mem_nhds v hR] with w hw
      change ‖V w - 1‖ ≤ _
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hB w hw
    simp only [triangleVertices, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ht h p hU ha
    · have hh := triangle_rotate_vertices a b c
      rw [hh]
      exact ht (triangle_isTriangle_rotate h) (p.relabel hh) (hh ▸ hU)
        (by simpa only [DirichletLimit.relabel_value] using ha)
    · have hh := (triangle_rotate_vertices a b c).trans (triangle_rotate_vertices b c a)
      rw [hh]
      exact ht (triangle_isTriangle_rotate (triangle_isTriangle_rotate h)) (p.relabel hh) (hh ▸ hU)
        (by simpa only [DirichletLimit.relabel_value] using ha)
  · exact p.closedPotential_continuousAt_off_vertices h hU ha z hz


private theorem mirror_eq (z : ℂ) : mirror z = -conj z := by
  apply Complex.ext <;> simp [mirror]

private theorem mirror_continuous : Continuous mirror := by
  rw [show mirror = fun z : ℂ => -conj z from funext mirror_eq]
  exact Complex.conjCLE.continuous.neg

private theorem mirror_involutive : Function.Involutive mirror := by
  intro z
  apply Complex.ext <;> simp [mirror]

private theorem mirror_norm (z : ℂ) : ‖mirror z‖ = ‖z‖ := by simp [mirror_eq]

private theorem mirror_smul (t : ℝ) (z : ℂ) : mirror (t • z) = t • mirror z := by
  apply Complex.ext <;> simp [mirror, Complex.smul_re, Complex.smul_im]

private theorem mirror_klein (z : ℂ) : mirror (kleinToPoincare z) = kleinToPoincare (mirror z) := by
  simp [mirror_eq, kleinToPoincare, Complex.norm_conj, map_div₀, neg_div]

private theorem klein_mem_triangle_iff {a b c z : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1)
    (hz : ‖z‖ < 1) :
    kleinToPoincare z ∈ hypTriangle a b c ↔ z ∈ convexHull ℝ {a,b,c} := by
  constructor
  · rintro ⟨w, hw, hzw⟩
    have he := kleinToPoincare_injOn_disk
      (mem_unitDisk.mpr (kleinHull_in_disk ha hb hc hw))
      (mem_unitDisk.mpr hz) hzw
    exact he ▸ hw
  · exact fun h => ⟨z, h, rfl⟩

private theorem harmonicAt_comp_mirror {U : ℂ → ℝ} {z : ℂ}
    (hU : HarmonicAt U (mirror z)) : HarmonicAt (U ∘ mirror) z := by
  have hh : HarmonicAt (U ∘ fun w : ℂ => -w) (conj z) :=
    harmonic_comp_analytic (by simpa only [mirror_eq] using hU) (by fun_prop)
  let f := U ∘ fun w : ℂ => -w
  have h : HarmonicAt (f ∘ conj) z := by
    refine ⟨hh.1.comp z Complex.conjCLE.contDiff.contDiffAt, ?_⟩
    filter_upwards [Complex.conjCLE.continuous.continuousAt.eventually hh.2] with w hw
    rw [laplacian_conj_arg f w]
    exact hw
  simpa only [f, Function.comp_def, Complex.conjCLE_apply, mirror_eq] using h

private theorem harmonic_right_mirror_strict {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ unitDisk) (hstar : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K)
    {U : ℂ → ℝ} (hUc : Continuous U) (hU : HarmonicOnNhd U (exterior K))
    (hU₀ : ∀ z ∉ unitDisk, U z = 0) (hU₁ : ∀ z, U z ≤ 1) :
    ∀ z ∈ exterior K, z.re < 0 → U z < 1 := by
  let L := mirror '' K
  have hL : IsCompact L := hK.image mirror_continuous
  have hLD : L ⊆ unitDisk := by
    rintro _ ⟨w, hw, rfl⟩
    simpa [unitDisk, Metric.mem_ball, mirror_norm] using hKD hw
  have hLstar (w : ℂ) (hw : w ∈ L) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • w ∈ L := by
    obtain ⟨v, hv, rfl⟩ := hw
    rw [← mirror_smul]
    exact ⟨t • v, hstar v hv t ht, rfl⟩
  let D := rightExterior L
  let V := fun w => 1 - U (mirror w)
  have hV : HarmonicOnNhd V D := by
    intro w hw
    apply (harmonicAt_const (1 : ℝ)).sub
    apply harmonicAt_comp_mirror
    apply hU
    exact ⟨by simpa [unitDisk, Metric.mem_ball, mirror_norm] using hw.1.1, fun hk =>
      hw.1.2 ⟨mirror w, hk, mirror_involutive w⟩⟩
  have hN : ∀ w ∈ D, 0 ≤ V w := fun w _ => sub_nonneg.mpr (hU₁ (mirror w))
  obtain ⟨R, hR₀, hR₁, hRL⟩ := norm_outer_bound hL hLD
  have hP : ∃ w ∈ D, 0 < V w := by
    have h1 : V 1 = 1 := by
      have hz : mirror 1 ∉ unitDisk := by simp [unitDisk, Metric.mem_ball, mirror_norm]
      simp [V, hU₀ _ hz]
    have hc : Continuous V := continuous_const.sub (hUc.comp mirror_continuous)
    have hv : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < V (t : ℂ) :=
      ((hc.comp Complex.continuous_ofReal).continuousAt (x := (1 : ℝ))).continuousWithinAt
        (Ioi_mem_nhds (by simpa only [Function.comp_apply, Complex.ofReal_one, h1] using (zero_lt_one : (0 : ℝ) < 1)))
    have hh : ∀ᶠ t : ℝ in 𝓝[<] 1, R < t ∧ t < 1 := by
      filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ)),
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hR₁)] with t ht ht'
      exact ⟨ht',ht⟩
    obtain ⟨t, ht, hp⟩ := (hh.and hv).exists
    have ht₀ : 0 < t := hR₀.trans_lt ht.1
    refine ⟨(t : ℂ), ⟨⟨?_, ?_⟩, by simpa using ht₀⟩, hp⟩
    · simpa [unitDisk, Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht₀] using ht.2
    · intro h
      exact ht.1.not_ge (by simpa only [norm_realCast ht₀.le] using hRL _ h)
  have hpos := harmonic_strict_positive (rightExterior_open hL.isClosed)
    (rightExterior_preconnected hL hLD hLstar) hV hN hP
  intro z hz hzRe
  have hzL : mirror z ∈ D := by
    refine ⟨⟨by simpa [unitDisk, Metric.mem_ball, mirror_norm] using hz.1, ?_⟩, ?_⟩
    · rintro ⟨w, hw, he⟩
      exact hz.2 (mirror_involutive.injective he ▸ hw)
    · change 0 < -z.re
      exact neg_pos.mpr hzRe
  have hh := hpos (mirror z) hzL
  change 0 < 1 - U (mirror (mirror z)) at hh
  rw [mirror_involutive z] at hh
  exact sub_pos.mp hh

private theorem base_triangle_star {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {c : ℂ} (hc : ‖c‖ < 1) :
    ∀ z ∈ symmetricTriangle r c, ∀ t ∈ Icc (0 : ℝ) 1,
      t • z ∈ symmetricTriangle r c := by
  have h0 : (0 : ℂ) ∈ convexHull ℝ {((-r : ℝ) : ℂ), (r : ℂ), c} := by
    refine hull_three_mem.2 ⟨1/2, 1/2, 0, by norm_num, by norm_num, le_rfl, by norm_num, ?_⟩
    simp [Complex.real_smul]
  have hl : ‖((-r : ℝ) : ℂ)‖ < 1 := by
    simpa only [Complex.ofReal_neg, norm_neg, norm_realCast hr.le] using hr₁
  have hq : ‖(r : ℂ)‖ < 1 := by
    simpa only [norm_realCast hr.le] using hr₁
  exact fun z hz t ht => hypTriangle_star_zero hl hq hc h0 hz ht

private theorem reflection_strict {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {c : ℂ}
    (hc : ‖c‖ < 1) (hcim : 0 < c.im) (hcre : 0 < c.re)
    {U : ℂ → ℝ}
    (hUc : Continuous U) (hU : HarmonicOnNhd U (exterior (symmetricTriangle r c)))
    (hR : ∀ z, U z ∈ Icc 0 1)
    (hU₀ : ∀ z ∉ unitDisk, U z = 0)
    (hU₁ : ∀ z ∈ symmetricTriangle r c, U z = 1) :
    ∀ z ∈ rightExterior (symmetricTriangle r c), U (mirror z) < U z := by
  let K := symmetricTriangle r c
  let D := rightExterior K
  let W := fun z => U z - U (mirror z)
  have hl : ‖((-r : ℝ) : ℂ)‖ < 1 := by
    simpa only [Complex.ofReal_neg, norm_neg, norm_realCast hr.le] using hr₁
  have hq : ‖(r : ℂ)‖ < 1 := by
    simpa only [norm_realCast hr.le] using hr₁
  have hK : IsCompact K := hypTriangle_compact _ _ _
  have hKD : K ⊆ unitDisk := hypTriangle_in_disk hl hq hc
  have hStar := base_triangle_star hr hr₁ hc
  have hDo : IsOpen D := rightExterior_open hK.isClosed
  have hWc : Continuous W := hUc.sub (hUc.comp mirror_continuous)
  have hmir (z : ℂ) (hz : z ∈ D) : mirror z ∈ exterior K := by
    refine ⟨by simpa [unitDisk, Metric.mem_ball, mirror_norm] using hz.1.1, ?_⟩
    intro hm
    apply hz.1.2
    let w := poincareToKlein z
    have hz₁ : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz.1.1
    have hw : ‖w‖ < 1 := poincareToKlein_in_disk hz₁
    have hP : kleinToPoincare w = z := klein_inverse_right hz₁
    have hwR : 0 ≤ w.re := by
      unfold w
      rw [poincareToKlein_smul, Complex.smul_re, smul_eq_mul, Complex.normSq_eq_norm_sq]
      exact mul_nonneg (by positivity) (show 0 < z.re from hz.2).le
    have hmk : mirror w ∈ convexHull ℝ {((-r : ℝ) : ℂ),(r : ℂ),c} :=
      (klein_mem_triangle_iff hl hq hc (by simpa [mirror_norm] using hw)).1
        (by rw [← mirror_klein, hP]; exact hm)
    have hh := mirror_hull_subset_right hr hcre.le hwR (by simpa using hmk)
    rw [← hP]
    exact (klein_mem_triangle_iff hl hq hc hw).2 (by simpa using hh)
  have hWH : HarmonicOnNhd W D := fun z hz =>
    (hU _ hz.1).sub (harmonicAt_comp_mirror (hU _ (hmir z hz)))
  have hCL : closure D ⊆ {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.re} :=
    closure_minimal (fun z hz => ⟨(show ‖z‖ < 1 by simpa [Metric.mem_ball] using hz.1.1).le, hz.2.le⟩)
      ((isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const Complex.continuous_re))
  have hCl : IsCompact (closure D) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
    (fun z hz => by simpa [Metric.mem_closedBall] using (hCL hz).1)
  have hProper : closure D ≠ univ := fun he => by
    have hw := (hCL (show (-1 : ℂ) ∈ closure D by rw [he]; trivial)).2
    norm_num at hw
  have hB (z : ℂ) (hz : z ∈ frontier D) : 0 ≤ W z := by
    have hn : z ∉ D := fun hh => hz.2 (hDo.interior_eq.symm ▸ hh)
    have hw := hCL hz.1
    by_cases he : z.re = 0
    · have hm : mirror z = z := by apply Complex.ext <;> simp [mirror, he]
      simp [W, hm]
    · by_cases hE : ‖z‖ = 1
      · have h₁ : z ∉ unitDisk := by simp [unitDisk, Metric.mem_ball, hE]
        have h₂ : mirror z ∉ unitDisk := by simp [unitDisk, Metric.mem_ball, mirror_norm, hE]
        simp [W, hU₀ _ h₁, hU₀ _ h₂]
      · have hZ : z ∈ unitDisk := by
          exact mem_unitDisk.mpr (lt_of_le_of_ne hw.1 hE)
        have hZK : z ∈ K := by
          by_contra hk
          exact hn ⟨⟨hZ, hk⟩, lt_of_le_of_ne hw.2 (Ne.symm he)⟩
        exact sub_nonneg.mpr (hU₁ _ hZK ▸ (hR (mirror z)).2)
  have hnon := harmonic_nonneg_from_frontier hDo hCl hProper hWc.continuousOn hWH hB
  let g := fun t : ℝ => c + t • Complex.I
  let z₀ := kleinToPoincare c
  have hg₀ : g 0 = c := by simp [g]
  have hg_out (t : ℝ) (ht : 0 < t) :
      g t ∉ convexHull ℝ {((-r : ℝ) : ℂ), (r : ℂ), c} := by
    intro hh
    obtain ⟨a,b,d,ha,hb,hd,hs,he⟩ := hull_three_mem.mp hh
    have hi := congrArg Complex.im he
    simp only [g, Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul,
      Complex.ofReal_im, mul_zero, zero_add, mul_one] at hi
    linarith [mul_nonneg (show 0 ≤ 1 - d by linarith) hcim.le]
  have hgm_out : mirror c ∉ convexHull ℝ {((-r : ℝ) : ℂ), (r : ℂ), c} := by
    intro hh
    obtain ⟨a,b,d,ha,hb,hd,hs,he⟩ := hull_three_mem.mp hh
    have hi := congrArg Complex.im he
    simp only [Complex.add_im, Complex.smul_im, Complex.ofReal_im, smul_eq_mul, mirror, mul_zero, zero_add] at hi
    have h₁ : d = 1 := (mul_right_cancel₀ hcim.ne')
      (by simpa only [one_mul] using hi)
    have h₂ : a = 0 := by linarith
    have h₃ : b = 0 := by linarith
    have hre := congrArg Complex.re he
    simp [h₁,h₂,h₃,mirror] at hre
    linarith
  have hP_re (w : ℂ) : (kleinToPoincare w).re = w.re / (1 + Real.sqrt (1 - ‖w‖^2)) := by
    rw [kleinToPoincare, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, div_eq_mul_inv]
  have hZ0m : mirror z₀ ∈ exterior K := by
    have hm := kleinToPoincare_in_disk hc
    refine ⟨by simpa [unitDisk, Metric.mem_ball, mirror_norm, z₀] using hm, ?_⟩
    rw [show mirror z₀ = kleinToPoincare (mirror c) from mirror_klein c,
      klein_mem_triangle_iff hl hq hc (by simpa [mirror_norm] using hc)]
    exact hgm_out
  have hZ0mRe : (mirror z₀).re < 0 := by
    change -(kleinToPoincare c).re < 0
    rw [neg_lt_zero, hP_re]
    positivity
  have hseed : 0 < W z₀ := by
    have hlt := harmonic_right_mirror_strict hK hKD hStar hUc hU hU₀ (fun z => (hR z).2)
      _ hZ0m hZ0mRe
    change 0 < U z₀ - U (mirror z₀)
    rw [hU₁ _ (show z₀ ∈ K from ⟨c, subset_convexHull ℝ _ (by simp), rfl⟩)]
    linarith
  have hGc : Continuous g := by unfold g; fun_prop
  have hPcont : Continuous kleinToPoincare := by
    unfold kleinToPoincare
    exact continuous_id.div (Complex.continuous_ofReal.comp (by fun_prop))
      (fun z => by exact_mod_cast (show 1 + Real.sqrt (1 - ‖z‖ ^ 2) ≠ 0 by positivity))
  have hWP : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < W (kleinToPoincare (g t)) :=
    ((hWc.comp (hPcont.comp hGc)).continuousAt (x := (0 : ℝ))).continuousWithinAt
      (Ioi_mem_nhds (by simpa only [Function.comp_apply, hg₀] using hseed))
  have hGK : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖g t‖ < 1 :=
    hGc.continuousAt.norm.continuousWithinAt (Iio_mem_nhds (show ‖g 0‖ < 1 by rwa [hg₀]))
  have hWitness : ∃ z ∈ D, 0 < W z := by
    have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨t, ht, hg, hp⟩ := (hn.and (hGK.and hWP)).exists
    have ht' : 0 < t := ht
    refine ⟨kleinToPoincare (g t), ⟨⟨?_, ?_⟩, ?_⟩, hp⟩
    · exact mem_unitDisk.mpr (kleinToPoincare_in_disk hg)
    · exact fun hh => hg_out t ht' ((klein_mem_triangle_iff hl hq hc hg).1 hh)
    · change 0 < (kleinToPoincare (g t)).re
      rw [hP_re]
      exact div_pos (by simpa [g, Complex.smul_re] using hcre) (by positivity)
  exact fun z hz => sub_pos.mp (harmonic_strict_positive hDo
    (rightExterior_preconnected hK hKD hStar) hWH (fun w hw => hnon _ (subset_closure hw)) hWitness z hz)


private noncomputable def baseRadius (r : ℝ) : ℝ := r / (1 + Real.sqrt (1 - r ^ 2))

private theorem strictMono_realKlein :
    StrictMonoOn (fun y : ℝ => 2 * y / (1 + y ^ 2)) (Ioo (-1) 1) := by
  intro x hx y hy h
  have hx' : |x| < 1 := abs_lt.mpr hx
  have hy' : |y| < 1 := abs_lt.mpr hy
  have hxy : x * y < 1 := by
    have hb := (mul_le_of_le_one_left (abs_nonneg y) hx'.le).trans_lt hy'
    exact (le_abs_self (x * y)).trans_lt (by simpa only [abs_mul] using hb)
  apply (div_lt_div_iff₀ (by positivity : 0 < 1 + x ^ 2) (by positivity : 0 < 1 + y ^ 2)).mpr
  nlinarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy)]

private theorem baseRadius_properties {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    0 < baseRadius r ∧ baseRadius r < 1 ∧
      2 * baseRadius r / (1 + baseRadius r ^ 2) = r := by
  have hrn : ‖(r : ℂ)‖ < 1 := by
    simpa only [norm_realCast hr.le] using hr₁
  have hp : 0 < baseRadius r := by unfold baseRadius; positivity
  have hp₁ := kleinToPoincare_in_disk hrn
  rw [kleinToPoincare_real, Complex.norm_real, Real.norm_eq_abs, ← baseRadius, abs_of_pos hp] at hp₁
  have he := klein_inverse_left hrn
  rw [kleinToPoincare_real, ← baseRadius, poincareToKlein_real] at he
  exact ⟨hp, hp₁, Complex.ofReal_injective he⟩

private theorem baseRadius_coordinate {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    {x : ℝ} (hx : x ∈ Ioo (-baseRadius r) (baseRadius r)) :
    ∃ y ∈ Ioo (-r) r, kleinToPoincare (y : ℂ) = (x : ℂ) := by
  let s := baseRadius r
  have hs := baseRadius_properties hr hr₁
  have hS : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2.1⟩
  have hS' : -s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.2.1], by linarith [hs.1]⟩
  have hx₁ : x ∈ Ioo (-1 : ℝ) 1 := ⟨hS'.1.trans hx.1, hx.2.trans hS.2⟩
  let y := 2 * x / (1 + x ^ 2)
  have hyl := strictMono_realKlein hS' hx₁ hx.1
  have hyr := strictMono_realKlein hx₁ hS hx.2
  have he : 2 * -s / (1 + (-s) ^ 2) = -r := by rw [neg_sq, mul_neg, neg_div, hs.2.2]
  change 2 * -s / (1 + (-s)^2) < y at hyl
  change y < 2 * s / (1 + s^2) at hyr
  rw [he] at hyl
  rw [show 2 * s / (1 + s ^ 2) = r from hs.2.2] at hyr
  refine ⟨y, ⟨hyl,hyr⟩, ?_⟩
  rw [show (y : ℂ) = poincareToKlein (x : ℂ) by rw [poincareToKlein_real]]
  exact klein_inverse_right (by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hx₁)

private structure BaseChart (K : Set ℂ) (U : ℂ → ℝ) (x : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  patch : ℂ → ℝ
  harmonic : HarmonicOnNhd patch (Metric.ball (x : ℂ) radius)
  half : ∀ z ∈ Metric.ball (x : ℂ) radius, z ∈ unitDisk ∧ (z ∈ K ↔ 0 ≤ z.im)
  match_exterior : EqOn patch U (Metric.ball (x : ℂ) radius ∩ exterior K)
  level : ∀ z ∈ Metric.ball (x : ℂ) radius, z.im = 0 → patch z = 1

private theorem DirichletLimit.base_chart {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {c : ℂ}
    (hc : ‖c‖ < 1) (hci : 0 < c.im) (p : DirichletLimit (symmetricTriangle r c))
    {U : ℂ → ℝ} (hU : HarmonicOnNhd U (exterior (symmetricTriangle r c)))
    (ha : U =ᵐ[(volume : Measure ℂ)] p.value)
    {x : ℝ} (hx : x ∈ Ioo (-baseRadius r) (baseRadius r)) :
    Nonempty (BaseChart (symmetricTriangle r c) U x) := by
  obtain ⟨y, hy, hey⟩ := baseRadius_coordinate hr hr₁ hx
  have hl : |-r| < 1 := by simpa [abs_of_pos hr] using hr₁
  have hq : |r| < 1 := by simpa [abs_of_pos hr] using hr₁
  obtain ⟨u, hu, s, hs, hS⟩ := local_poincare_base hl hq hy.1 hy.2 c hc hci.ne'
  have he : u = x := Complex.ofReal_injective (hu.symm.trans hey)
  subst u
  obtain ⟨s', hs', V, hV, hVE, hVL⟩ := p.straight_side_extension hl hq hy.1 hy.2 hc hci.ne' hU ha
  rw [hey] at hV hVE hVL
  let d := min s s'
  refine ⟨⟨d, lt_min hs hs', V, fun z hz => hV _ ((Metric.ball_subset_ball (min_le_right ..)) hz),
    ?_, ?_, fun z hz => hVL z ((Metric.ball_subset_ball (min_le_right ..)) hz)⟩⟩
  · intro z hz
    have hh := hS _ ((Metric.ball_subset_ball (min_le_left ..)) hz)
    refine ⟨hh.1, hh.2.trans ?_⟩
    rw [le_div_iff₀ hci, zero_mul]
  · intro z hz
    exact hVE z ((Metric.ball_subset_ball (min_le_right ..)) hz.1) hz.2

private theorem derivative_along_line {U : ℂ → ℝ} {z v : ℂ} (hU : DifferentiableAt ℝ U z) :
    HasDerivAt (fun t : ℝ => U (z + t • v)) (fderiv ℝ U z v) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h' : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by simpa using h
  have hUd : HasFDerivAt U (fderiv ℝ U z) (z + (0 : ℝ) • v) := by simpa using hU.hasFDerivAt
  have hd := hUd.comp_hasDerivAt 0 h'
  exact hd

private noncomputable def BaseChart.normal {K : Set ℂ} {U : ℂ → ℝ} {x : ℝ}
    (B : BaseChart K U x) : ℝ := fderiv ℝ B.patch (x : ℂ) Complex.I

private theorem BaseChart.value {K : Set ℂ} {U : ℂ → ℝ} {x : ℝ} (B : BaseChart K U x) :
    B.patch (x : ℂ) = 1 :=
  B.level _ (Metric.mem_ball_self B.radius_pos) (by simp)

private theorem BaseChart.differentiableAt {K : Set ℂ} {U : ℂ → ℝ} {x : ℝ} (B : BaseChart K U x) :
    DifferentiableAt ℝ B.patch (x : ℂ) :=
  (B.harmonic _ (Metric.mem_ball_self B.radius_pos)).1.differentiableAt (by norm_num)

private theorem BaseChart.lower_mem {K : Set ℂ} {U : ℂ → ℝ} {x : ℝ} (B : BaseChart K U x)
    {z : ℂ} (hz : z ∈ Metric.ball (x : ℂ) B.radius) (hi : z.im < 0) : z ∈ exterior K :=
  ⟨(B.half _ hz).1, fun h => hi.not_ge ((B.half _ hz).2.mp h)⟩

private theorem BaseChart.positive_normal {K : Set ℂ} {U : ℂ → ℝ} {x : ℝ} (B : BaseChart K U x)
    (hU : ∀ z ∈ exterior K, U z ≤ 1) : 0 ≤ B.normal := by
  let F := fun t : ℝ => B.patch ((x : ℂ) + t • (-Complex.I))
  have hD : HasDerivAt F (-B.normal) 0 := by
    unfold F BaseChart.normal
    rw [← map_neg]
    exact derivative_along_line B.differentiableAt
  have h := hD.tendsto_slope_zero_right
  have hlim : Tendsto (fun t : ℝ => (F t - 1) / t) (𝓝[>] 0) (𝓝 (-B.normal)) := by
    simpa only [F, zero_smul, zero_add, add_zero, B.value, smul_eq_mul, div_eq_inv_mul] using h
  have hneg : ∀ᶠ t : ℝ in 𝓝[>] 0, (F t - 1) / t ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT B.radius_pos] with t ht
    let z := (x : ℂ) + t • (-Complex.I)
    have hz : z ∈ Metric.ball (x : ℂ) B.radius := by
      rw [Metric.mem_ball, dist_eq_norm, show z - (x : ℂ) = t • (-Complex.I) by dsimp [z]; abel,
        norm_smul, norm_neg, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2
    have hz' : z.im < 0 := by simpa [z, Complex.smul_im, smul_eq_mul] using ht.1
    have hE := B.lower_mem hz hz'
    apply div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) ht.1.le
    change B.patch z ≤ 1
    rw [B.match_exterior ⟨hz,hE⟩]
    exact hU _ hE
  exact neg_nonpos.mp (le_of_tendsto hlim hneg)

private theorem BaseChart.gradient_at_base {K : Set ℂ} {U : ℂ → ℝ} {x : ℝ} (B : BaseChart K U x) :
    gradient B.patch (x : ℂ) = B.normal • Complex.I := by
  have hP := derivative_along_line (v := 1) B.differentiableAt
  have hEq : (fun t : ℝ => B.patch ((x : ℂ) + t • (1 : ℂ))) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) B.radius_pos] with t ht
    apply B.level
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_one, mul_one]
      simpa [Metric.mem_ball, Real.dist_eq, Real.norm_eq_abs] using ht
    · simp [Complex.smul_im]
  have hRe : fderiv ℝ B.patch (x : ℂ) 1 = 0 :=
    (hP.congr_of_eventuallyEq hEq.symm).unique (hasDerivAt_const _ _)
  have hIR (z : ℂ) : ⟪z, (1 : ℂ)⟫_ℝ = z.re := by simp
  have hII (z : ℂ) : ⟪z, Complex.I⟫_ℝ = z.im := by simp [Complex.mul_re]
  apply Complex.ext
  · rw [← hIR, inner_gradient_left, hRe]
    simp [Complex.smul_re]
  · rw [← hII, inner_gradient_left]
    simp [BaseChart.normal, Complex.smul_im]

private theorem BaseChart.normal_comparison {K : Set ℂ} {U : ℂ → ℝ} {x : ℝ} (hx : 0 < x)
    (B₁ : BaseChart K U x) (B₂ : BaseChart K U (-x))
    (hW : ∀ z ∈ rightExterior K, U (mirror z) < U z) :
    B₁.normal < B₂.normal := by
  let d := min (x / 2) (min (B₁.radius / 3) (B₂.radius / 3))
  have hd : 0 < d := lt_min (half_pos hx)
    (lt_min (div_pos B₁.radius_pos (by norm_num)) (div_pos B₂.radius_pos (by norm_num)))
  let z₁ := fun w : ℂ => (x : ℂ) - w
  let z₂ := fun w : ℂ => mirror (z₁ w)
  let V := fun w : ℂ => B₁.patch (z₁ w) - B₂.patch (z₂ w)
  have hball (w : ℂ) (hw : w ∈ upperRectangleClosed d) :
      z₁ w ∈ Metric.ball (x : ℂ) B₁.radius ∧ z₂ w ∈ Metric.ball ((-x : ℝ) : ℂ) B₂.radius := by
    have hn : ‖w‖ ≤ 2*d := by
      have hh := norm_add_le (w.re : ℂ) ((w.im : ℂ) * Complex.I)
      rw [show (w.re : ℂ) + (w.im : ℂ) * Complex.I = w by apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im],
        Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hw.2.1] at hh
      linarith [hw.1, hw.2.2]
    have hn₁ : 2 * d < B₁.radius := by
      have ht : d ≤ B₁.radius / 3 := (min_le_right ..).trans (min_le_left ..)
      linarith [B₁.radius_pos]
    have hn₂ : 2 * d < B₂.radius := by
      have ht : d ≤ B₂.radius / 3 := (min_le_right ..).trans (min_le_right ..)
      linarith [B₂.radius_pos]
    have hM : z₂ w - ((-x : ℝ) : ℂ) = mirror (-w) := by
      apply Complex.ext <;> simp [z₂, z₁, mirror] <;> ring
    exact ⟨by rw [Metric.mem_ball, dist_eq_norm]; simp [z₁, norm_neg]; linarith,
      by rw [Metric.mem_ball, dist_eq_norm, hM, mirror_norm, norm_neg]; linarith⟩
  have hpositive (w : ℂ) (hw : w ∈ upperRectangleClosed d) (hwi : 0 < w.im) : 0 < V w := by
    have hballs := hball w hw
    have hI₁ : (z₁ w).im < 0 := by simpa [z₁] using hwi
    have hI₂ : (z₂ w).im < 0 := hI₁
    have hE₁ := B₁.lower_mem hballs.1 hI₁
    have hE₂ := B₂.lower_mem hballs.2 hI₂
    have hRp : 0 < (z₁ w).re := by
      have h := (le_abs_self w.re).trans hw.1
      change 0 < (x : ℂ).re - w.re
      simp only [Complex.ofReal_re]
      linarith [show d ≤ x / 2 from min_le_left ..]
    change 0 < B₁.patch (z₁ w) - B₂.patch (z₂ w)
    rw [B₁.match_exterior ⟨hballs.1,hE₁⟩, B₂.match_exterior ⟨hballs.2,hE₂⟩]
    exact sub_pos.mpr (hW _ ⟨hE₁, hRp⟩)
  have hCo : ContinuousOn V (upperRectangleClosed d) := by
    have hC₁ := B₁.harmonic.contDiffOn.continuousOn
    have hC₂ := B₂.harmonic.contDiffOn.continuousOn
    have hZ₁ : Continuous z₁ := by unfold z₁; fun_prop
    have hZ₂ : Continuous z₂ := mirror_continuous.comp hZ₁
    exact (hC₁.comp hZ₁.continuousOn (fun w hw => (hball _ hw).1)).sub
      (hC₂.comp hZ₂.continuousOn (fun w hw => (hball _ hw).2))
  have hH : HarmonicOnNhd V (upperRectangle d) := by
    intro w hw
    have hballs := hball _ (rectangle_closure_subset _ (subset_closure hw))
    have hAnal : AnalyticAt ℂ z₁ w := by unfold z₁; fun_prop
    have h₁ := harmonic_comp_analytic (B₁.harmonic _ hballs.1) hAnal
    have h₂ := harmonic_comp_analytic (harmonicAt_comp_mirror (B₂.harmonic _ hballs.2)) hAnal
    exact h₁.sub h₂
  have hN : ∀ w ∈ upperRectangleClosed d, 0 ≤ V w := by
    intro w hw
    rcases hw.2.1.eq_or_lt with he | hp
    · have hb := hball w hw
      unfold V
      rw [B₁.level _ hb.1 (by simp [z₁, ← he]), B₂.level _ hb.2 (by simp [z₂, z₁, mirror, ← he]), sub_self]
    · exact (hpositive _ hw hp).le
  have ht : ∀ y ∈ Icc (-d) d, 0 < V ((y : ℂ) + (d : ℂ) * Complex.I) := by
    intro y hy
    apply hpositive
    · exact ⟨by simpa [Complex.mul_re] using abs_le.mpr hy,
        by simpa [Complex.mul_im] using (show d ∈ Icc (0 : ℝ) d from ⟨hd.le, le_rfl⟩)⟩
    · simpa [Complex.mul_im] using hd
  have hV₀ : V 0 = 0 := by
    have e₁ : z₁ 0 = (x : ℂ) := by simp [z₁]
    have e₂ : z₂ 0 = ((-x : ℝ) : ℂ) := by rw [show z₂ 0 = mirror (z₁ 0) from rfl,e₁]; simp [mirror_eq]
    unfold V
    rw [e₁,e₂,B₁.value,B₂.value,sub_self]
  have hD : HasDerivAt (fun t : ℝ => V ((t : ℂ) * Complex.I)) (B₂.normal - B₁.normal) 0 := by
    have h₁ := derivative_along_line (v := -Complex.I) B₁.differentiableAt
    have h₂ := derivative_along_line (v := -Complex.I) B₂.differentiableAt
    have h := h₁.sub h₂
    have e₁ (t : ℝ) : z₁ ((t : ℂ) * Complex.I) = (x : ℂ) + t • (-Complex.I) := by
      simp [z₁, Complex.real_smul, sub_eq_add_neg]
    have e₂ (t : ℝ) : z₂ ((t : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) + t • (-Complex.I) := by
      apply Complex.ext <;> simp [z₂, z₁, mirror, Complex.real_smul, Complex.mul_re, Complex.mul_im]
    have he : (fun t : ℝ => V ((t : ℂ) * Complex.I)) =
        (fun t : ℝ => B₁.patch ((x : ℂ) + t • (-Complex.I))) -
          (fun t : ℝ => B₂.patch (((-x : ℝ) : ℂ) + t • (-Complex.I))) := by
      funext t
      simp only [V, e₁, e₂, Pi.sub_apply]
    rw [he]
    rw [map_neg, map_neg, neg_sub_neg] at h
    exact h
  exact sub_pos.mp (hopf_derivative hd hCo hH hN ht hV₀ hD)


private theorem energy_integrand_integrable {K : Set ℂ} (p : DirichletLimit K) {V : ℂ → ℂ}
    (hV : ContDiff ℝ 1 V) (hS : tsupport V ⊆ unitDisk) :
    Integrable (fun z => quadraticVariation (fderiv ℝ V z) (p.grad z)) := by
  obtain ⟨B, _, hB⟩ := variationMatrix_bounded hV hS
  simp_rw [← variationMatrix_inner]
  exact weighted_inner_integrable (variationMatrix_continuous hV).aestronglyMeasurable hB p.grad p.grad

private theorem energyVariation_smul {K : Set ℂ} (p : DirichletLimit K) {V : ℂ → ℂ}
    (hV : Differentiable ℝ V) (t : ℝ) : energyVariation p (t • V) = t * energyVariation p V := by
  have he (z : ℂ) : fderiv ℝ (t • V) z = t • fderiv ℝ V z :=
    ((hV z).hasFDerivAt.const_smul t).fderiv
  simp only [energyVariation, he, quadraticVariation_smul, integral_const_mul]

private theorem energyVariation_add {K : Set ℂ} (p : DirichletLimit K) {V W : ℂ → ℂ}
    (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W)
    (hVS : tsupport V ⊆ unitDisk) (hWS : tsupport W ⊆ unitDisk) :
    energyVariation p (V + W) = energyVariation p V + energyVariation p W := by
  have he (z : ℂ) : fderiv ℝ (V + W) z = fderiv ℝ V z + fderiv ℝ W z :=
    (((hV.differentiable one_ne_zero z).hasFDerivAt).add
      (hW.differentiable one_ne_zero z).hasFDerivAt).fderiv
  simp only [energyVariation, he, quadraticVariation_add,
    integral_add (energy_integrand_integrable p hV hVS) (energy_integrand_integrable p hW hWS)]

private theorem energyVariation_neg {K : Set ℂ} (p : DirichletLimit K) {V : ℂ → ℂ}
    (hV : Differentiable ℝ V) : energyVariation p (-V) = -energyVariation p V := by
  simpa only [neg_one_smul, neg_one_mul] using energyVariation_smul p hV (-1)

private noncomputable def baseKleinSides (r : ℝ) (c : ℂ) : Fin 3 → AffineSide :=
  ![⟨Complex.imCLM, 0, Complex.I, by simp⟩,
    ⟨Complex.reCLM - ((c.re + r) / c.im) • Complex.imCLM, r, 1, by simp⟩,
    ⟨-Complex.reCLM + ((c.re - r) / c.im) • Complex.imCLM, r, -1, by simp⟩]

private theorem baseKleinSides_eval (r : ℝ) (c z : ℂ) :
    (baseKleinSides r c 0).eval z = z.im ∧
    (baseKleinSides r c 1).eval z = z.re + r - ((c.re + r) / c.im) * z.im ∧
    (baseKleinSides r c 2).eval z = r - z.re + ((c.re - r) / c.im) * z.im := by
  change z.im + 0 = z.im ∧
    (Complex.reCLM - ((c.re + r) / c.im) • Complex.imCLM) z + r = _ ∧
    (-Complex.reCLM + ((c.re - r) / c.im) • Complex.imCLM) z + r = _
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, add_apply, sub_apply,
    neg_apply, smul_apply, smul_eq_mul, add_zero, true_and]
  constructor <;> ring

private theorem baseKleinSides_hull {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : 0 < c.im) :
    convexHull ℝ {((-r : ℝ) : ℂ), (r : ℂ), c} =
      {z : ℂ | ∀ i : Fin 3, 0 ≤ (baseKleinSides r c i).eval z} := by
  ext z
  have H := baseKleinSides_eval r c z
  constructor
  · intro hz i
    obtain ⟨a,b,d,ha,hb,hd,hs,he⟩ := hull_three_mem.mp hz
    have hRe := congrArg Complex.re he
    have hIm := congrArg Complex.im he
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hRe hIm
    have h₁ : (baseKleinSides r c 1).eval z = 2 * r * b := by
      rw [H.2.1, ← hIm, ← mul_assoc, mul_comm ((c.re + r) / c.im) d, mul_assoc,
        div_mul_cancel₀ _ hc.ne']
      nlinarith only [hRe, congrArg (fun x : ℝ => x * r) hs]
    have h₂ : (baseKleinSides r c 2).eval z = 2 * r * a := by
      rw [H.2.2, ← hIm, ← mul_assoc, mul_comm ((c.re - r) / c.im) d, mul_assoc,
        div_mul_cancel₀ _ hc.ne']
      nlinarith only [hRe, congrArg (fun x : ℝ => x * r) hs]
    fin_cases i
    · change 0 ≤ (baseKleinSides r c 0).eval z
      rw [H.1, ← hIm]
      positivity
    · change 0 ≤ (baseKleinSides r c 1).eval z
      rw [h₁]
      positivity
    · change 0 ≤ (baseKleinSides r c 2).eval z
      rw [h₂]
      positivity
  · intro hz
    let d := z.im / c.im
    let a := (baseKleinSides r c 2).eval z / (2 * r)
    let b := (baseKleinSides r c 1).eval z / (2 * r)
    have hz₀ := hz 0
    rw [H.1] at hz₀
    have hd := div_mul_cancel₀ z.im hc.ne'
    have ha := div_mul_cancel₀ ((baseKleinSides r c 2).eval z) (by positivity : 2 * r ≠ 0)
    have hb := div_mul_cancel₀ ((baseKleinSides r c 1).eval z) (by positivity : 2 * r ≠ 0)
    change d * c.im = _ at hd
    change a * (2 * r) = _ at ha
    change b * (2 * r) = _ at hb
    have he (s : ℝ) : s / c.im * z.im = s * d := by dsimp [d]; ring
    rw [H.2.2, he] at ha
    rw [H.2.1, he] at hb
    refine hull_three_mem.mpr ⟨a, b, d, div_nonneg (hz 2) (by positivity),
      div_nonneg (hz 1) (by positivity), div_nonneg hz₀ hc.le, ?_, ?_⟩
    · have h := (mul_right_cancel₀ hr.ne' :
        (a + b + d) * r = 1 * r → a + b + d = 1)
      apply h
      nlinarith only [ha, hb]
    · apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
        nlinarith only [ha, hb]
      · simpa only [Complex.add_im, Complex.smul_im, Complex.ofReal_im, smul_eq_mul, mul_zero, zero_add] using hd

private theorem tangent_small_maps {S : Fin 3 → AffineSide} {V : ℂ → ℂ} {C : ℝ≥0}
    (hL : LipschitzWith C V) (hV : ∀ i z, (S i).eval z = 0 → (S i).linear (V z) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), MapsTo (fun z : ℂ => z + t • V z) {z | ∀ i, 0 ≤ (S i).eval z}
      {z | ∀ i, 0 ≤ (S i).eval z} := by
  have h (i : Fin 3) : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), |t| * (‖(S i).linear‖ * (C : ℝ) * ‖(S i).transverse‖) < 1 :=
    (show ContinuousAt (fun t : ℝ => |t| * (‖(S i).linear‖ * (C : ℝ) * ‖(S i).transverse‖)) 0 by fun_prop)
      (Iio_mem_nhds (by simp))
  filter_upwards [h 0,h 1,h 2] with t h₀ h₁ h₂
  have ht : ∀ i : Fin 3, |t| * (‖(S i).linear‖ * (C : ℝ) * ‖(S i).transverse‖) < 1 := by
    intro i
    fin_cases i <;> assumption
  exact fun z hz i => ((S i).tangent_sign hL (hV i) (ht i) z).2 (hz i)

private theorem stationary_energy_nonneg {H : Set ℂ} (hH : H ⊆ unitDisk)
    (p : DirichletLimit (kleinToPoincare '' H))
    {P R : ℂ → ℂ} (hP : ContDiff ℝ 2 P) (hPR : EqOn P kleinToPoincare H)
    (hR : ContDiff ℝ 2 R)
    (hM : ∀ᶠ t in 𝓝 (0 : ℝ), MapsTo (fun z : ℂ => z + (-t) • R z) H H)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχS : tsupport χ ⊆ unitDisk)
    (hχH : EqOn χ (fun _ => 1) (kleinToPoincare '' H)) :
    0 ≤ energyVariation p (fun z => χ z • fderiv ℝ P (poincareToKlein z) (R (poincareToKlein z))) := by
  let Q := poincareToKlein
  let K := kleinToPoincare '' H
  let W := fun z => χ z • fderiv ℝ P (Q z) (R (Q z))
  let f := fun q : ℝ × ℂ => Q q.2 + (-q.1) • R (Q q.2)
  let F := fun q : ℝ × ℂ => χ q.2 • (P (f q) - P (Q q.2))
  have hQ : ContDiff ℝ 2 Q := poincareToKlein_contDiff
  have hQ' : ContDiff ℝ 2 (fun q : ℝ × ℂ => Q q.2) := hQ.comp contDiff_snd
  have hF : ContDiff ℝ 2 F := by
    have hf : ContDiff ℝ 2 f := hQ'.add (contDiff_fst.neg.smul (hR.comp hQ'))
    exact (hχ.comp contDiff_snd).smul ((hP.comp hf).sub (hP.comp hQ'))
  have hF0 (z : ℂ) : F (0,z) = 0 := by simp [F, f]
  have hFS (t : ℝ) : tsupport (fun z => F (t,z)) ⊆ unitDisk :=
    (tsupport_scalar_mul_subset χ _).trans hχS
  have hW : ContDiff ℝ 1 W := by
    have hDP : ContDiff ℝ 1 (fderiv ℝ P) :=
      (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) P from hP)).2.2
    exact (hχ.of_le (by norm_num)).smul
      ((hDP.comp (hQ.of_le (by norm_num))).clm_apply ((hR.comp hQ).of_le (by norm_num)))
  have hWS : tsupport W ⊆ unitDisk := (tsupport_scalar_mul_subset χ _).trans hχS
  have hTime (z : ℂ) : timeDerivative F (0,z) = -W z := by
    have hf : HasDerivAt (fun t => f (t,z)) (-R (Q z)) 0 := by
      have hh := (((hasDerivAt_id (0 : ℝ)).neg).smul_const (R (Q z))).const_add (Q z)
      simpa [f] using hh
    have hp := (hP.differentiable (by norm_num) (f (0,z))).hasFDerivAt.comp_hasDerivAt 0 hf
    have hPF := (hp.sub_const (P (Q z))).const_smul (χ z)
    have hT := timeDerivative_hasDerivAt (hF.differentiable (by norm_num)) 0 z
    have he := hT.unique hPF
    simpa [W, f] using he
  have hMaps : ∀ᶠ t in 𝓝[>] (0 : ℝ), MapsTo (perturb (fun z => F (t,z))) K K := by
    filter_upwards [nhdsWithin_le_nhds hM] with t ht
    rintro z ⟨w, hw, rfl⟩
    let v := kleinToPoincare w
    have hwD : ‖w‖ < 1 := mem_unitDisk.mp (hH hw)
    have hQv : Q v = w := klein_inverse_left hwD
    have hχv : χ v = 1 := hχH (mem_image_of_mem _ hw)
    have hf : f (t,v) ∈ H := by
      change Q v + (-t) • R (Q v) ∈ H
      rw [hQv]
      exact ht hw
    refine ⟨f (t,v), hf, ?_⟩
    change kleinToPoincare (f (t,v)) = v + χ v • (P (f (t,v)) - P (Q v))
    rw [hχv, one_smul, hPR hf, hQv, hPR hw]
    change _ = v + (_ - v)
    abel
  by_contra! hn
  have h := eventual_capacity_lt p hF hF0 hFS hW hWS hTime hMaps hn
  obtain ⟨t, ht⟩ := h.exists
  exact lt_irrefl (cap K) ht

private theorem stationary_energy_zero {H : Set ℂ} (hH : H ⊆ unitDisk)
    (p : DirichletLimit (kleinToPoincare '' H))
    {P R : ℂ → ℂ} (hP : ContDiff ℝ 2 P) (hPR : EqOn P kleinToPoincare H)
    (hR : ContDiff ℝ 2 R)
    (hM : ∀ᶠ t in 𝓝 (0 : ℝ), MapsTo (fun z : ℂ => z + t • R z) H H)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ 2 χ) (hχS : tsupport χ ⊆ unitDisk)
    (hχH : EqOn χ (fun _ => 1) (kleinToPoincare '' H)) :
    energyVariation p (fun z => χ z • fderiv ℝ P (poincareToKlein z) (R (poincareToKlein z))) = 0 := by
  let V := fun z => χ z • fderiv ℝ P (poincareToKlein z) (R (poincareToKlein z))
  have hM₁ : ∀ᶠ t in 𝓝 (0 : ℝ), MapsTo (fun z : ℂ => z + (-t) • R z) H H :=
    (continuous_neg.continuousAt (x := (0 : ℝ))).eventually (by simpa using hM)
  have hM₂ : ∀ᶠ t in 𝓝 (0 : ℝ), MapsTo (fun z : ℂ => z + (-t) • (-R) z) H H := by
    simpa only [Pi.neg_apply, neg_smul, smul_neg, neg_neg] using hM
  have hn₁ := stationary_energy_nonneg hH p hP hPR hR hM₁ hχ hχS hχH
  have hn₂ := stationary_energy_nonneg hH p hP hPR hR.neg hM₂ hχ hχS hχH
  have he : (fun z => χ z • fderiv ℝ P (poincareToKlein z) ((-R) (poincareToKlein z))) = -V := by
    funext z
    simp [V]
  change 0 ≤ energyVariation p (fun z => χ z • fderiv ℝ P (poincareToKlein z) ((-R) (poincareToKlein z))) at hn₂
  rw [he, energyVariation_neg] at hn₂
  · exact le_antisymm (neg_nonneg.mp hn₂) hn₁
  · have hDP : ContDiff ℝ 1 (fderiv ℝ P) :=
      (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ (1 + 1) P from hP)).2.2
    have hQ : ContDiff ℝ 1 poincareToKlein := poincareToKlein_contDiff
    exact ((hχ.of_le (by norm_num)).smul
      ((hDP.comp hQ).clm_apply ((hR.of_le (by norm_num)).comp hQ))).differentiable one_ne_zero


private structure TiltChart (r : ℝ) (c : ℂ) where
  lowerRadius : ℝ
  upperRadius : ℝ
  base_small : r < lowerRadius
  apex_small : ‖c‖ < lowerRadius
  lower_upper : lowerRadius < upperRadius
  upper_one : upperRadius < 1
  P : ℂ → ℂ
  P_smooth : ContDiff ℝ 3 P
  P_eq : EqOn P kleinToPoincare (Metric.closedBall 0 upperRadius)
  χ : ℂ → ℝ
  χ_smooth : ContDiff ℝ 2 χ
  χ_support : tsupport χ ⊆ unitDisk
  χ_one : EqOn χ (fun _ => 1) (Metric.closedBall 0 lowerRadius)
  χ₀ : ℂ → ℝ
  χ₀_smooth : ContDiff ℝ 2 χ₀
  χ₀_support : tsupport χ₀ ⊆ unitDisk
  χ₀_one : EqOn χ₀ (fun _ => 1)
    (tsupport χ ∪ symmetricTriangle r c)
  β : ℂ → ℝ
  β_smooth : ContDiff ℝ 2 β
  β_support : tsupport β ⊆ Metric.ball 0 upperRadius
  β_one : EqOn β (fun _ => 1) (poincareToKlein '' tsupport χ₀)

private theorem TiltChart.exists {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {c : ℂ} (hc : ‖c‖ < 1) :
    Nonempty (TiltChart r c) := by
  let l := (max r ‖c‖ + 1) / 2
  have hl : max r ‖c‖ < l := by dsimp [l]; linarith [max_lt hr₁ hc]
  have hl₀ : 0 < l := (hr.trans_le (le_max_left ..)).trans hl
  have hl₁ : l < 1 := by dsimp [l]; linarith [max_lt hr₁ hc]
  have hlr := (le_max_left r ‖c‖).trans_lt hl
  have hlc := (le_max_right r ‖c‖).trans_lt hl
  let K := symmetricTriangle r c
  obtain ⟨χ, hχ, hχS, hχone⟩ := compact_disk_bump (isCompact_closedBall (0 : ℂ) l)
    (Metric.closedBall_subset_ball hl₁)
  have hKc : IsCompact K := hypTriangle_compact _ _ _
  have hKn : K ⊆ unitDisk := hypTriangle_in_disk
    (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hr₁)
    (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hr₁) hc
  obtain ⟨χ₀,hχ₀,hχ₀S,hχ₀one⟩ := compact_disk_bump ((compact_support_in_disk hχS).union hKc)
    (union_subset hχS hKn)
  let C := poincareToKlein '' tsupport χ₀
  have hCc : IsCompact C := (compact_support_in_disk hχ₀S).image (poincareToKlein_contDiff (n := 1)).continuous
  have hCD : C ⊆ unitDisk := by
    rintro _ ⟨z,hz,rfl⟩
    have hh : ‖z‖ < 1 := mem_unitDisk.mp (hχ₀S hz)
    exact mem_unitDisk.mpr (poincareToKlein_in_disk hh)
  obtain ⟨β,hβ,hβS,hβone⟩ := compact_disk_bump hCc hCD
  obtain ⟨b, hb, hb₁, hbR⟩ := norm_outer_bound (compact_support_in_disk hβS) hβS
  let R := (max l b + 1) / 2
  have hRL : max l b < R := by dsimp [R]; linarith [max_lt hl₁ hb₁]
  have hRl := (le_max_left l b).trans_lt hRL
  have hR : R < 1 := by dsimp [R]; linarith [max_lt hl₁ hb₁]
  obtain ⟨P,hP,hPR⟩ := smoothKleinChart (n := 3) (hl₀.trans hRl) hR
  have hβR : tsupport β ⊆ Metric.ball 0 R := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    exact (hbR _ hz).trans_lt ((le_max_right l b).trans_lt hRL)
  exact ⟨⟨l,R,hlr,hlc,hRl,hR,P,hP,hPR,χ,hχ,hχS,hχone,χ₀,hχ₀,hχ₀S,hχ₀one,β,hβ,hβR,hβone⟩⟩

private theorem TiltChart.Klein_eq_on_outer {r : ℝ} {c : ℂ} (T : TiltChart r c) {z : ℂ}
    (hz : z ∈ tsupport T.χ₀) : T.P (poincareToKlein z) = z := by
  have he := T.β_one (mem_image_of_mem _ hz)
  have hS : poincareToKlein z ∈ tsupport T.β := subset_tsupport T.β (by simp [he])
  rw [T.P_eq (Metric.ball_subset_closedBall (T.β_support hS))]
  exact klein_inverse_right (mem_unitDisk.mp (T.χ₀_support hz))

private theorem TiltChart.residual_tangent {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : 0 < c.im)
    (T : TiltChart r c)
    (p : DirichletLimit (symmetricTriangle r c))
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ₀ : ∀ x : ℝ, ψ (x : ℂ) = 0) :
    energyVariation p (fun z => ψ z • tiltVelocity T.P T.χ c 0 z) = 0 := by
  let H : Set ℂ := convexHull ℝ {((-r : ℝ) : ℂ),(r : ℂ),c}
  let K := symmetricTriangle r c
  let P := T.P
  let A := fun k : ℂ => (T.β k * ψ (P k) * T.χ (P k) * (k.re / c.im))
  let R := fun k : ℂ => A k • (k - c)
  have hP : ContDiff ℝ 2 P := T.P_smooth.of_le (by norm_num)
  have hR : ContDiff ℝ 2 R := by
    have hA : ContDiff ℝ 2 A := (T.β_smooth.mul (hψ.comp hP)).mul (T.χ_smooth.comp hP)
      |>.mul ((Complex.reCLM.contDiff : ContDiff ℝ 2 Complex.re).div_const _)
    exact hA.smul (contDiff_id.sub contDiff_const)
  have hRS : tsupport R ⊆ tsupport T.β := by
    apply closure_mono
    intro z hz he
    exact hz (by simp [R, A, he])
  obtain ⟨M, hM, hMB⟩ := global_fderiv_bound (hR.of_le (by norm_num))
    (compact_support_in_disk (hRS.trans (T.β_support.trans (Metric.ball_subset_ball T.upper_one.le))))
  let C : ℝ≥0 := ⟨M,hM⟩
  have hL : LipschitzWith C R := lipschitzWith_of_nnnorm_fderiv_le (hR.differentiable (by norm_num)) hMB
  let S := baseKleinSides r c
  have htangent (i : Fin 3) (k : ℂ) (hk : (S i).eval k = 0) : (S i).linear (R k) = 0 := by
    fin_cases i
    · change (S 0).eval k = 0 at hk
      have hkIm : k.im = 0 := (baseKleinSides_eval r c k).1 ▸ hk
      have hA₀ : A k = 0 := by
        by_cases hβ : T.β k = 0
        · simp [A, hβ]
        · have hP' : P k = kleinToPoincare k :=
            T.P_eq (Metric.ball_subset_closedBall (T.β_support (subset_tsupport _ hβ)))
          have hkReal : k = (k.re : ℂ) := Complex.ext rfl (by simpa using hkIm)
          have hψ' : ψ (P k) = 0 := by
            rw [hP', hkReal, kleinToPoincare_real]
            exact hψ₀ _
          simp [A, hψ']
      simp [R, hA₀]
    · change (S 1).eval k = 0 at hk
      have hEq : (S 1).eval c = 0 := by
        rw [(baseKleinSides_eval r c c).2.1, div_mul_cancel₀ _ hc.ne', sub_self]
      have hl : (S 1).linear (k-c) = 0 := by
        unfold AffineSide.eval at hk hEq
        rw [map_sub]
        linarith
      show (S 1).linear (A k • (k - c)) = 0
      rw [map_smul, hl, smul_zero]
    · change (S 2).eval k = 0 at hk
      have hEq : (S 2).eval c = 0 := by
        rw [(baseKleinSides_eval r c c).2.2, div_mul_cancel₀ _ hc.ne']
        ring
      have hl : (S 2).linear (k-c) = 0 := by
        unfold AffineSide.eval at hk hEq
        rw [map_sub]
        linarith
      show (S 2).linear (A k • (k - c)) = 0
      rw [map_smul, hl, smul_zero]
  have hM : ∀ᶠ t in 𝓝 (0 : ℝ), MapsTo (fun z : ℂ => z + t • R z) H H := by
    rw [show H = _ from baseKleinSides_hull hr hc]
    exact tangent_small_maps hL htangent
  have hHP : H ⊆ Metric.closedBall 0 T.lowerRadius := by
    intro k hk
    have hh : k ∈ triangleAffine ((-r : ℝ) : ℂ) (r : ℂ) c '' simplex := by rwa [triangleAffine_image]
    obtain ⟨w, hw, rfl⟩ := hh
    rw [Metric.mem_closedBall, dist_zero_right]
    exact simplex_image_norm_le
      (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using T.base_small.le)
      (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using T.base_small.le)
      T.apex_small.le hw
  have hHD : H ⊆ unitDisk := hHP.trans (Metric.closedBall_subset_ball (T.lower_upper.trans T.upper_one))
  have hKχ₀ : EqOn T.χ₀ (fun _ => 1) K := fun z hz => T.χ₀_one (Or.inr hz)
  have hEq := stationary_energy_zero hHD p hP
    (T.P_eq.mono (hHP.trans (Metric.closedBall_subset_closedBall T.lower_upper.le)))
    hR hM T.χ₀_smooth T.χ₀_support hKχ₀
  have hh : (fun z => T.χ₀ z • fderiv ℝ P (poincareToKlein z) (R (poincareToKlein z))) =
      (fun z => ψ z • tiltVelocity T.P T.χ c 0 z) := by
    funext z
    by_cases hz : z ∈ tsupport T.χ₀
    · have hPz : P (poincareToKlein z) = z := T.Klein_eq_on_outer hz
      have hβz : T.β (poincareToKlein z) = 1 := T.β_one (mem_image_of_mem _ hz)
      by_cases hχz : T.χ z = 0
      · simp [R, A, hPz, hχz, tiltVelocity]
      · have hχ₀z : T.χ₀ z = 1 := T.χ₀_one (Or.inl (subset_tsupport _ hχz))
        simp only [R, A, hPz, hβz, hχ₀z, tiltVelocity, one_mul, one_smul, sub_zero]
        rw [map_smul, map_smul, smul_smul, smul_smul, mul_assoc]
    · have hχ₀z : T.χ₀ z = 0 := by_contra fun h => hz (subset_tsupport _ h)
      have hχz : T.χ z = 0 := by
        by_contra h
        have he := T.χ₀_one (Or.inl (subset_tsupport _ h))
        rw [hχ₀z] at he
        exact zero_ne_one he
      simp [hχ₀z, hχz, tiltVelocity]
  rwa [hh] at hEq


section

open scoped Classical

private noncomputable def actualGradient (K : Set ℂ) (U : ℂ → ℝ) : ℂ → ℂ :=
  (exterior K).indicator (gradient U)

private theorem gradient_continuousOn {D : Set ℂ} (hD : IsOpen D) {U : ℂ → ℝ}
    (hU : HarmonicOnNhd U D) : ContinuousOn (gradient U) D :=
  (toDual ℝ ℂ).symm.continuous.comp_continuousOn
    (hU.contDiffOn.continuousOn_fderiv_of_isOpen hD (by norm_num))

private theorem actualGradient_measurable {K : Set ℂ} (hK : IsClosed K) {U : ℂ → ℝ}
    (hU : HarmonicOnNhd U (exterior K)) : Measurable (actualGradient K U) := by
  have hD : IsOpen (exterior K) := Metric.isOpen_ball.sdiff hK
  exact (gradient_continuousOn hD hU).measurable_piecewise continuousOn_const hD.measurableSet

private theorem DirichletLimit.actualGradient_ae {K : Set ℂ} (p : DirichletLimit K)
    (hK : IsClosed K) {U : ℂ → ℝ} (hU : HarmonicOnNhd U (exterior K))
    (ha : U =ᵐ[(volume : Measure ℂ)] p.value) :
    actualGradient K U =ᵐ[(volume : Measure ℂ)] p.grad := by
  filter_upwards [p.grad_eq_ae hK hU ha, p.grad_ae] with z hz h0
  by_cases he : z ∈ exterior K
  · simp [actualGradient, he, hz he]
  · simp [actualGradient, he, h0 he]

private noncomputable def normalStress (W G : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖G z‖ ^ 2 * (W z).im - 2 * (G z).im * ⟪G z, W z⟫_ℝ

private theorem normalStress_measurable {W G : ℂ → ℂ} (hW : Measurable W) (hG : Measurable G) :
    Measurable (normalStress W G) :=
  ((hG.norm.pow_const 2).mul (Complex.continuous_im.measurable.comp hW)).sub
    ((measurable_const.mul (Complex.continuous_im.measurable.comp hG)).mul (hG.inner hW))

private theorem normalStress_continuousAt {W G : ℂ → ℂ} {z : ℂ}
    (hW : ContinuousAt W z) (hG : ContinuousAt G z) :
    ContinuousAt (normalStress W G) z :=
  ((hG.norm.pow 2).mul (Complex.continuous_im.continuousAt.comp hW)).sub
    ((continuousAt_const.mul (Complex.continuous_im.continuousAt.comp hG)).mul (hG.inner hW))

private theorem normalStress_pure (W : ℂ → ℂ) (a : ℝ) (z : ℂ) :
    normalStress W (fun _ => a • Complex.I) z = -((W z).im * a ^ 2) := by
  have he : ⟪Complex.I, W z⟫_ℝ = (W z).im := by simp [Complex.mul_re]
  simp only [normalStress, norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs,
    Complex.smul_im, Complex.I_im, smul_eq_mul, real_inner_smul_left, he]
  ring

private theorem real_mem_base_triangle {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {c : ℂ}
    (hc : ‖c‖ < 1) (hci : 0 < c.im) {x : ℝ}
    (hx : (x : ℂ) ∈ symmetricTriangle r c) :
    x ∈ Icc (-baseRadius r) (baseRadius r) := by
  have hl : ‖((-r : ℝ) : ℂ)‖ < 1 := by
    simpa only [Complex.ofReal_neg, norm_neg, norm_realCast hr.le] using hr₁
  have hq : ‖(r : ℂ)‖ < 1 := by
    simpa only [norm_realCast hr.le] using hr₁
  have hxD : ‖(x : ℂ)‖ < 1 := by simpa [Metric.mem_ball] using hypTriangle_in_disk hl hq hc hx
  have hp : poincareToKlein (x : ℂ) ∈ convexHull ℝ {((-r : ℝ) : ℂ),(r : ℂ),c} :=
    (klein_mem_triangle_iff hl hq hc (poincareToKlein_in_disk hxD)).1
      ((klein_inverse_right hxD).symm ▸ hx)
  rw [poincareToKlein_real] at hp
  obtain ⟨a,b,d,ha,hb,hd,hs,he⟩ := hull_three_mem.mp hp
  have hi := congrArg Complex.im he
  simp only [Complex.add_im, Complex.smul_im, Complex.ofReal_im, smul_eq_mul, mul_zero, zero_add] at hi
  have hd₀ : d = 0 := (mul_eq_zero.mp hi).resolve_right hci.ne'
  have hh := congrArg Complex.re he
  simp only [Complex.add_re, Complex.smul_re, Complex.ofReal_re, smul_eq_mul, hd₀, zero_mul, add_zero] at hh
  have hy : 2 * x / (1 + x ^ 2) ∈ Icc (-r) r := by
    constructor <;> nlinarith only [hh, hs, hd₀, mul_nonneg ha hr.le, mul_nonneg hb hr.le,
      congrArg (fun y : ℝ => y * r) hs]
  have hn : x ∈ Ioo (-1 : ℝ) 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs] at hxD
    exact abs_lt.mp hxD
  have hB := baseRadius_properties hr hr₁
  have hB' : baseRadius r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hB.1], hB.2.1⟩
  have hB'' : -baseRadius r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hB.2.1], by linarith [hB.1]⟩
  constructor
  · by_contra! h
    have hlt := strictMono_realKlein hn hB'' h
    change 2 * x / (1 + x ^ 2) < 2 * -baseRadius r / (1 + (-baseRadius r)^2) at hlt
    rw [neg_sq, mul_neg, neg_div, hB.2.2] at hlt
    exact hlt.not_ge hy.1
  · by_contra! h
    have hlt := strictMono_realKlein hB' hn h
    change 2 * baseRadius r / (1 + baseRadius r^2) < 2 * x / (1 + x^2) at hlt
    rw [hB.2.2] at hlt
    exact hlt.not_ge hy.2

private noncomputable def verticalPoint (x y : ℝ) : ℂ := ⟨x, y⟩

private theorem verticalPoint_zero (x : ℝ) : verticalPoint x 0 = (x : ℂ) := rfl

private theorem verticalPoint_continuous (x : ℝ) : Continuous (verticalPoint x) := by
  have h (y : ℝ) : verticalPoint x y = (x : ℂ) + (y : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [verticalPoint, Complex.mul_im, Complex.mul_re]
  rw [funext h]
  fun_prop

private theorem stress_limits {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {c : ℂ} (hc : ‖c‖ < 1)
    (hci : 0 < c.im)
    {U : ℂ → ℝ} (hU : HarmonicOnNhd U (exterior (symmetricTriangle r c)))
    {W : ℂ → ℂ} (hW : Continuous W) (hWS : tsupport W ⊆ unitDisk)
    (hWl : W =ᶠ[𝓝 ((-baseRadius r : ℝ) : ℂ)] 0) (hWr : W =ᶠ[𝓝 (baseRadius r : ℂ)] 0)
    (charts : ∀ x ∈ Ioo (-baseRadius r) (baseRadius r),
      BaseChart (symmetricTriangle r c) U x) :
    let K := symmetricTriangle r c
    let F := normalStress W (actualGradient K U)
    let A := fun x : ℝ => F (x : ℂ)
    let B := fun x : ℝ => if h : x ∈ Ioo (-baseRadius r) (baseRadius r)
      then -((W (x : ℂ)).im * (charts x h).normal ^ 2) else A x
    ∀ x : ℝ,
      (∃ M ≥ (0 : ℝ), ∀ᶠ z in 𝓝 (x : ℂ), ‖F z‖ ≤ M) ∧
      Tendsto (fun y : ℝ => F (verticalPoint x y)) (𝓝[>] (0 : ℝ)) (𝓝 (A x)) ∧
      Tendsto (fun y : ℝ => F (verticalPoint x (-y))) (𝓝[>] (0 : ℝ)) (𝓝 (B x)) := by
  dsimp only
  let K := symmetricTriangle r c
  let F := normalStress W (actualGradient K U)
  let A := fun x : ℝ => F (x : ℂ)
  let B := fun x : ℝ => if h : x ∈ Ioo (-baseRadius r) (baseRadius r)
      then -((W (x : ℂ)).im * (charts x h).normal ^ 2) else A x
  have hK : IsClosed K := (hypTriangle_compact _ _ _).isClosed
  intro x
  change (∃ M ≥ (0 : ℝ), ∀ᶠ z in 𝓝 (x : ℂ), ‖F z‖ ≤ M) ∧
    Tendsto (fun y : ℝ => F (verticalPoint x y)) (𝓝[>] (0 : ℝ)) (𝓝 (A x)) ∧
    Tendsto (fun y : ℝ => F (verticalPoint x (-y))) (𝓝[>] (0 : ℝ)) (𝓝 (B x))
  have hC' (y : ℝ) : Tendsto (fun t : ℝ => verticalPoint x (y * t)) (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) := by
    have hCont : Continuous (fun t : ℝ => verticalPoint x (y * t)) :=
      (verticalPoint_continuous x).comp (continuous_const.mul continuous_id)
    have hT := (hCont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [mul_zero, verticalPoint_zero] using hT
  have hcU (h : ContinuousAt F (x : ℂ)) : (∃ M ≥ (0 : ℝ), ∀ᶠ z in 𝓝 (x : ℂ), ‖F z‖ ≤ M) ∧
      Tendsto (fun y : ℝ => F (verticalPoint x y)) (𝓝[>] (0 : ℝ)) (𝓝 (A x)) ∧
      Tendsto (fun y : ℝ => F (verticalPoint x (-y))) (𝓝[>] (0 : ℝ)) (𝓝 (A x)) := by
    refine ⟨⟨‖A x‖ + 1, by positivity, ?_⟩, ?_, ?_⟩
    · have he : ∀ᶠ z in 𝓝 (x : ℂ), ‖F z‖ < ‖A x‖ + 1 := h.norm (Iio_mem_nhds (lt_add_one _))
      exact he.mono fun _ h' => h'.le
    · simpa only [A, Function.comp_def, one_mul] using h.tendsto.comp (hC' 1)
    · simpa only [A, Function.comp_def, neg_one_mul] using h.tendsto.comp (hC' (-1))
  have hZero (h : W =ᶠ[𝓝 (x : ℂ)] 0) : ContinuousAt F (x : ℂ) := by
    have he : F =ᶠ[𝓝 (x : ℂ)] fun _ => 0 := h.mono (fun z hz => by simp [F, normalStress, hz])
    exact continuousAt_const.congr he.symm
  by_cases hx : x ∈ Ioo (-baseRadius r) (baseRadius r)
  · let C := charts x hx
    have hn : (x : ℂ) ∈ K := (C.half _ (Metric.mem_ball_self C.radius_pos)).2.mpr (by simp)
    have hA : A x = 0 := by
      simp [A, F, normalStress, actualGradient, show (x : ℂ) ∉ exterior K from fun h => h.2 hn]
    let G := normalStress W (gradient C.patch)
    have hG : ContinuousAt G (x : ℂ) := normalStress_continuousAt hW.continuousAt
      ((gradient_continuousOn Metric.isOpen_ball C.harmonic _ (Metric.mem_ball_self C.radius_pos)).continuousAt
        (Metric.ball_mem_nhds _ C.radius_pos))
    have hGval : G (x : ℂ) = B x := by
      simpa only [B, dif_pos hx, G, normalStress, C.gradient_at_base] using
        normalStress_pure W C.normal (x : ℂ)
    have hFbelow (z : ℂ) (hz : z ∈ Metric.ball (x : ℂ) C.radius) (hZ : z.im < 0) : F z = G z := by
      have hE : z ∈ exterior K := C.lower_mem hz hZ
      have hEq : C.patch =ᶠ[𝓝 z] U := by
        filter_upwards [(Metric.isOpen_ball.inter (Metric.isOpen_ball.sdiff hK)).mem_nhds ⟨hz,hE⟩] with w hw
        exact C.match_exterior hw
      have hg : gradient C.patch z = gradient U z := hEq.gradient_eq
      simp only [F, G, normalStress, actualGradient, indicator_of_mem hE, hg]
    have hFabove (z : ℂ) (hz : z ∈ Metric.ball (x : ℂ) C.radius) (hZ : 0 ≤ z.im) : F z = 0 := by
      have hE : z ∉ exterior K := fun hh => hh.2 ((C.half z hz).2.mpr hZ)
      simp [F, normalStress, actualGradient, hE]
    refine ⟨⟨‖G (x : ℂ)‖ + 1, by positivity, ?_⟩, ?_, ?_⟩
    · filter_upwards [Metric.ball_mem_nhds (x : ℂ) C.radius_pos,
        hG.norm (Iio_mem_nhds (lt_add_one _))] with z hz hZ
      rcases le_or_gt 0 z.im with hz' | hz'
      · rw [hFabove z hz hz', norm_zero]
        positivity
      · rw [hFbelow z hz hz']
        exact hZ.le
    · rw [hA]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
        (hC' 1).eventually (Metric.ball_mem_nhds (x : ℂ) C.radius_pos)] with y hy hY
      exact (hFabove _ (by simpa using hY) (show 0 ≤ y from (show 0 < y from hy).le)).symm
    · rw [← hGval]
      have hleft : Tendsto (fun y : ℝ => G (verticalPoint x (-y))) (𝓝[>] (0 : ℝ)) (𝓝 (G (x : ℂ))) := by
        simpa only [Function.comp_def, neg_one_mul] using hG.tendsto.comp (hC' (-1))
      apply hleft.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
        (hC' (-1)).eventually (Metric.ball_mem_nhds (x : ℂ) C.radius_pos)] with y hy hY
      have hY' : verticalPoint x (-y) ∈ Metric.ball (x : ℂ) C.radius := by simpa using hY
      simpa using (hFbelow _ hY' (show -y < 0 from neg_neg_of_pos hy)).symm
  · have hBA : B x = A x := dif_neg hx
    rw [hBA]
    by_cases hZ : (x : ℂ) ∈ tsupport W
    · have hxD : (x : ℂ) ∈ unitDisk := hWS hZ
      by_cases hxK : (x : ℂ) ∈ K
      · have hh := real_mem_base_triangle hr hr₁ hc hci hxK
        rcases hh.1.eq_or_lt with hxl | hxl
        · exact hcU (hZero (hxl ▸ hWl))
        · have hxr : x = baseRadius r := le_antisymm hh.2 (le_of_not_gt fun ht => hx ⟨hxl,ht⟩)
          exact hcU (hZero (hxr.symm ▸ hWr))
      · have hD : IsOpen (exterior K) := Metric.isOpen_ball.sdiff hK
        have hG := (gradient_continuousOn hD hU _ ⟨hxD,hxK⟩).continuousAt (hD.mem_nhds ⟨hxD,hxK⟩)
        have he : actualGradient K U =ᶠ[𝓝 (x : ℂ)] gradient U := by
          filter_upwards [hD.mem_nhds ⟨hxD,hxK⟩] with z hz
          exact indicator_of_mem hz _
        exact hcU (normalStress_continuousAt hW.continuousAt (hG.congr he.symm))
    · exact hcU (hZero (notMem_tsupport_iff_eventuallyEq.mp hZ))

end

section

open scoped Classical

private noncomputable def layerBump : ContDiffBump (0 : ℝ) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

private theorem layerBump_zero {y : ℝ} (hy : 1 ≤ |y|) : layerBump y = 0 :=
  layerBump.zero_of_le_dist (by simpa [layerBump, Real.dist_eq] using hy)

private theorem layerBump_one : layerBump 0 = 1 :=
  layerBump.one_of_mem_closedBall (by simp [layerBump, Metric.mem_closedBall])

private theorem layerBump_deriv_zero {y : ℝ} (hy : 1 < |y|) : deriv layerBump y = 0 := by
  have ht : y ∉ tsupport layerBump := by
    rw [layerBump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hy.not_ge
  rw [(notMem_tsupport_iff_eventuallyEq.mp ht).deriv_eq]
  simp

private theorem layerBump_integrals :
    (∫ y in Ico (-1 : ℝ) 0, deriv layerBump y) = 1 ∧
      (∫ y in Icc (0 : ℝ) 1, deriv layerBump y) = -1 := by
  have hc := (layerBump.contDiff : ContDiff ℝ 1 layerBump).continuous_deriv le_rfl
  have hd := (layerBump.contDiff : ContDiff ℝ 1 layerBump).differentiable one_ne_zero
  have h₁ := intervalIntegral.integral_deriv_eq_sub (a := (-1 : ℝ)) (b := 0)
    (fun x _ => hd x) (hc.intervalIntegrable (-1) 0)
  have h₂ := intervalIntegral.integral_deriv_eq_sub (a := (0 : ℝ)) (b := 1)
    (fun x _ => hd x) (hc.intervalIntegrable 0 1)
  rw [layerBump_one, layerBump_zero (y := -1) (by norm_num), sub_zero,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at h₁
  rw [layerBump_one, layerBump_zero (y := 1) (by norm_num), zero_sub,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h₂
  exact ⟨integral_Ico_eq_integral_Ioc.trans h₁, integral_Icc_eq_integral_Ioc.trans h₂⟩

private noncomputable def stretchVertical (t : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight 1 + Complex.imCLM.smulRight ((t : ℂ) * Complex.I)

private theorem stretchVertical_eq (t : ℝ) (z : ℂ) :
    stretchVertical t z = verticalPoint z.re (t * z.im) := by
  apply Complex.ext <;>
    simp [stretchVertical, verticalPoint, Complex.smul_re, Complex.smul_im, Complex.mul_re, Complex.mul_im,
      smul_eq_mul, mul_comm]

private theorem stretchVertical_det (t : ℝ) : (stretchVertical t).det = t := by
  rw [realDet_formula, stretchVertical_eq, stretchVertical_eq]
  simp [verticalPoint]

private theorem stretchVertical_bijective {t : ℝ} (ht : t ≠ 0) :
    Function.Bijective (stretchVertical t) := by
  constructor
  · intro a b h
    simp only [stretchVertical_eq] at h
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    exact Complex.ext h₁ (mul_left_cancel₀ ht h₂)
  · intro z
    refine ⟨verticalPoint z.re (z.im / t), ?_⟩
    rw [stretchVertical_eq]
    exact Complex.ext rfl (by change t * (z.im / t) = z.im; field_simp)

private theorem layer_scale {F : ℂ → ℝ} {t : ℝ} (ht : 0 < t) :
    (∫ z, (t⁻¹ * deriv layerBump (z.im / t)) * F z) =
      ∫ z, deriv layerBump z.im * F (stretchVertical t z) := by
  let E := stretchVertical t
  let Q := fun z : ℂ => (t⁻¹ * deriv layerBump (z.im / t)) * F z
  have hB := stretchVertical_bijective ht.ne'
  have hu : E '' (univ : Set ℂ) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨w, hw⟩ := hB.surjective z
    exact ⟨w,mem_univ _,hw⟩
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
    MeasurableSet.univ (f' := fun _ => E) (fun z _ => E.hasFDerivAt.hasFDerivWithinAt)
    hB.injective.injOn Q
  rw [hu, setIntegral_univ, setIntegral_univ] at h
  refine h.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
  dsimp only [E, Q, smul_eq_mul]
  rw [stretchVertical_det, abs_of_pos ht, show (stretchVertical t z).im = t * z.im by rw [stretchVertical_eq]; rfl,
    mul_div_cancel_left₀ _ ht.ne']
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

private theorem near_line_uniform_bound {F : ℂ → ℝ}
    (hF : ∀ x : ℝ, ∃ M ≥ (0 : ℝ), ∀ᶠ z in 𝓝 (x : ℂ), ‖F z‖ ≤ M) :
    ∃ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y : ℝ, |y| < δ →
      ‖F (verticalPoint x y)‖ ≤ M := by
  let C : Set ℂ := Complex.ofReal '' Icc (-1 : ℝ) 1
  have hC : IsCompact C := isCompact_Icc.image Complex.continuous_ofReal
  let U := fun n : ℕ => interior {z : ℂ | ‖F z‖ ≤ (n : ℝ)}
  have hCov : C ⊆ ⋃ n, U n := by
    rintro z ⟨x,hx,rfl⟩
    obtain ⟨M, _, hM⟩ := hF x
    obtain ⟨n, hn⟩ := exists_nat_ge M
    exact mem_iUnion.2 ⟨n, mem_interior_iff_mem_nhds.2 (hM.mono fun _ hw => hw.trans hn)⟩
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover U (fun _ => isOpen_interior) hCov
  let M : ℝ := ∑ n ∈ s, (n : ℝ)
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let O := interior {z : ℂ | ‖F z‖ ≤ M}
  have hCO : C ⊆ O := by
    intro z hz
    obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 (hs hz)
    exact interior_mono (fun w hw => hw.trans
      (Finset.single_le_sum (f := fun n : ℕ => (n : ℝ)) (fun _ _ => Nat.cast_nonneg _) hn)) hzn
  obtain ⟨δ, hδ, hT⟩ := hC.exists_thickening_subset_open isOpen_interior hCO
  refine ⟨δ, hδ, M, hM, fun x hx y hy => ?_⟩
  have hD : dist (verticalPoint x y) (x : ℂ) = |y| := by
    have he : verticalPoint x y - (x : ℂ) = (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [verticalPoint, Complex.mul_re, Complex.mul_im]
    rw [dist_eq_norm, he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have he := hT (Metric.mem_thickening_iff.2 ⟨(x : ℂ), ⟨x,hx,rfl⟩, hD ▸ hy⟩)
  exact (interior_subset he : verticalPoint x y ∈ {z : ℂ | ‖F z‖ ≤ M})

private theorem tendsto_from_above_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => a * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun t : ℝ => a * t) 0 := continuousAt_const.mul continuousAt_id
    simpa only [mul_zero] using (hc.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto (fun t : ℝ => a * t) (𝓝[>] 0) (𝓝 (a * 0)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos ha ht

private theorem layer_integral_limit {F A B : ℂ → ℝ} (hF : Measurable F)
    (hFoff : ∀ z : ℂ, 1 < |z.re| → F z = 0)
    (hloc : ∀ x : ℝ, ∃ M ≥ (0 : ℝ), ∀ᶠ z in 𝓝 (x : ℂ), ‖F z‖ ≤ M)
    (hA₀ : ∀ x : ℝ, A (x : ℂ) = F (x : ℂ))
    (hA : ∀ x : ℝ, Tendsto (fun y : ℝ => F (verticalPoint x y)) (𝓝[>] (0 : ℝ)) (𝓝 (A (x : ℂ))))
    (hB : ∀ x : ℝ, Tendsto (fun y : ℝ => F (verticalPoint x (-y))) (𝓝[>] (0 : ℝ)) (𝓝 (B (x : ℂ)))) :
    Tendsto (fun t : ℝ => ∫ z, (t⁻¹ * deriv layerBump (z.im / t)) * F z)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : ℝ in Icc (-1) 1, B (x : ℂ) - A (x : ℂ))) ∧
      IntegrableOn (fun x : ℝ => B (x : ℂ) - A (x : ℂ)) (Icc (-1) 1) := by
  let J := Icc (-1 : ℝ) 1
  let C : Set ℂ := {z | z.re ∈ J ∧ z.im ∈ J}
  let L := fun z : ℂ => deriv layerBump z.im * (if z.im < 0 then B (z.re : ℂ) else A (z.re : ℂ))
  let G := fun t : ℝ => fun z : ℂ => deriv layerBump z.im * F (stretchVertical t z)
  have hCc : IsCompact C := by
    let e := Complex.measurableEquivRealProd.symm
    have he : e '' (J ×ˢ J) = C := by
      ext z
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact hp
      · intro hz
        exact ⟨(z.re,z.im),hz,Complex.ext rfl rfl⟩
    rw [← he]
    exact (isCompact_Icc.prod isCompact_Icc).image
      (Complex.equivRealProdCLM.symm.continuous : Continuous e)
  have hm : MeasurableSet C := hCc.isClosed.measurableSet
  have hder : Continuous (deriv layerBump) :=
    (layerBump.contDiff : ContDiff ℝ 1 layerBump).continuous_deriv le_rfl
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.image hder).isBounded.exists_norm_le
  obtain ⟨δ, hδ, M, hM, hM₁⟩ := near_line_uniform_bound hloc
  let μ := (volume : Measure ℂ).restrict C
  have hGm (t : ℝ) : Measurable (G t) :=
    (hder.measurable.comp Complex.continuous_im.measurable).mul (hF.comp (stretchVertical t).continuous.measurable)
  have hDom (t : ℝ) (ht : t ∈ Ioo 0 δ) (z : ℂ) (hz : z ∈ C) :
      ‖G t z‖ ≤ max 0 B₀ * M := by
    have hX : |t * z.im| < δ := by
      rw [abs_mul, abs_of_pos ht.1]
      exact (mul_le_of_le_one_right ht.1.le (abs_le.mpr hz.2)).trans_lt ht.2
    dsimp only [G]
    rw [norm_mul, stretchVertical_eq]
    exact mul_le_mul ((hB₀ _ (mem_image_of_mem _ hz.2)).trans (le_max_right ..))
      (hM₁ _ hz.1 _ hX) (norm_nonneg _) (le_max_left ..)
  have hLi (z : ℂ) : Tendsto (fun t : ℝ => G t z) (𝓝[>] (0 : ℝ)) (𝓝 (L z)) := by
    rcases lt_trichotomy z.im 0 with hz | hz | hz
    · have hh := (hB z.re).comp (tendsto_from_above_mul (neg_pos.mpr hz))
      have he (t : ℝ) : G t z = deriv layerBump z.im * F (verticalPoint z.re (-(-z.im * t))) := by
        dsimp [G]
        rw [stretchVertical_eq, neg_mul, neg_neg, mul_comm z.im t]
      simp_rw [he, show L z = deriv layerBump z.im * B (z.re : ℂ) by simp only [L, if_pos hz]]
      exact hh.const_mul _
    · have he (t : ℝ) : G t z = L z := by
        dsimp [G,L]
        simp [stretchVertical_eq, hz, hA₀, verticalPoint_zero]
      simp_rw [he]
      exact tendsto_const_nhds
    · have hh := (hA z.re).comp (tendsto_from_above_mul hz)
      have he (t : ℝ) : G t z = deriv layerBump z.im * F (verticalPoint z.re (z.im*t)) := by
        dsimp [G]
        rw [stretchVertical_eq, mul_comm t]
      simp_rw [he, show L z = deriv layerBump z.im * A (z.re : ℂ) by simp only [L, if_neg hz.not_gt]]
      exact hh.const_mul _
  have hL : Tendsto (fun t : ℝ => ∫ z, G t z ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, L z ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => max 0 B₀ * M)
      (Eventually.of_forall fun t => (hGm t).aestronglyMeasurable) _
      (integrableOn_const hCc.measure_lt_top.ne) (Eventually.of_forall hLi)
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact (ae_restrict_mem hm).mono (hDom t ht)
  have hmA : Measurable (fun x : ℝ => A (x : ℂ)) := by simp_rw [hA₀]; exact hF.comp Complex.continuous_ofReal.measurable
  have hmB : Measurable (fun x : ℝ => B (x : ℂ)) := by
    apply measurable_of_tendsto_metrizable' (𝓝[>] (0 : ℝ))
      (fun t => hF.comp (show Measurable (fun x : ℝ => verticalPoint x (-t)) by
        have he (x : ℝ) : verticalPoint x (-t) = (x : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [verticalPoint, Complex.mul_re, Complex.mul_im]
        simp_rw [he]
        fun_prop))
    exact tendsto_pi_nhds.2 hB
  have hPair : (∫ z, L z ∂μ) = (∫ x in J, B (x : ℂ) - A (x : ℂ)) ∧
      IntegrableOn (fun x : ℝ => B (x : ℂ) - A (x : ℂ)) J := by
    let e := Complex.measurableEquivRealProd.symm
    let l := fun p : ℝ × ℝ => deriv layerBump p.2 * (if p.2 < 0 then B (p.1 : ℂ) else A (p.1 : ℂ))
    have he : e ⁻¹' C = J ×ˢ J := rfl
    have hEpres := Complex.volume_preserving_equiv_real_prod.symm
    have hset := hEpres.setIntegral_preimage_emb e.measurableEmbedding L C
    have hBoundLimit : ∀ᵐ z ∂μ, ‖L z‖ ≤ max 0 B₀ * M := by
      filter_upwards [ae_restrict_mem hm] with z hz
      apply le_of_tendsto (hLi z).norm
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht using hDom t ht z hz
    have hLm : Measurable L :=
      (hder.measurable.comp Complex.continuous_im.measurable).mul
        ((hmB.comp Complex.continuous_re.measurable).piecewise
          (isOpen_lt Complex.continuous_im continuous_const).measurableSet
          (hmA.comp Complex.continuous_re.measurable))
    have hLI : IntegrableOn L C := (integrableOn_const hCc.measure_lt_top.ne).mono'
      hLm.aestronglyMeasurable hBoundLimit
    have hL' : IntegrableOn l (J ×ˢ J) ((volume : Measure ℝ).prod volume) := by
      rw [← Measure.volume_eq_prod, ← he]
      have hpres := hEpres.restrict_preimage_emb e.measurableEmbedding C
      exact (hpres.integrable_comp hLm.aestronglyMeasurable).mpr hLI
    have hEq (x : ℝ) : (∫ y in J, l (x, y)) = B (x : ℂ) - A (x : ℂ) := by
      change (∫ y in Icc (-1 : ℝ) 1, deriv layerBump y * (if y < 0 then B (x : ℂ) else A (x : ℂ))) = _
      have h1 : Ico (-1 : ℝ) 0 ∪ Icc 0 1 = Icc (-1) 1 := by ext y; simp
      have hdis : Disjoint (Ico (-1 : ℝ) 0) (Icc 0 1) := disjoint_left.2 fun y h₁ h₂ => h₁.2.not_ge h₂.1
      have hiB := (hder.mul_const (B (x : ℂ))).continuousOn.integrableOn_compact
        (μ := volume) (K := Icc (-1 : ℝ) 0) isCompact_Icc |>.mono_set Ico_subset_Icc_self
      have hiA := (hder.mul_const (A (x : ℂ))).continuousOn.integrableOn_compact
        (μ := volume) (K := Icc (0 : ℝ) 1) isCompact_Icc
      have hEqB : EqOn (fun y => deriv layerBump y * (if y < 0 then B (x : ℂ) else A (x : ℂ)))
          (fun y => deriv layerBump y * B (x : ℂ)) (Ico (-1 : ℝ) 0) :=
        fun y hy => by simp only [if_pos hy.2]
      have hEqA : EqOn (fun y => deriv layerBump y * (if y < 0 then B (x : ℂ) else A (x : ℂ)))
          (fun y => deriv layerBump y * A (x : ℂ)) (Icc (0 : ℝ) 1) :=
        fun y hy => by simp only [if_neg hy.1.not_gt]
      rw [← h1, setIntegral_union hdis measurableSet_Icc (hiB.congr_fun hEqB.symm measurableSet_Ico)
        (hiA.congr_fun hEqA.symm measurableSet_Icc),
        setIntegral_congr_fun measurableSet_Ico hEqB, setIntegral_congr_fun measurableSet_Icc hEqA,
        integral_mul_const, integral_mul_const, layerBump_integrals.1, layerBump_integrals.2]
      ring
    refine ⟨?_, ?_⟩
    · change (∫ z in C, L z) = _
      rw [← hset, he, Measure.volume_eq_prod]
      change (∫ p in J ×ˢ J, l p ∂((volume : Measure ℝ).prod volume)) = _
      rw [setIntegral_prod l hL']
      simp_rw [hEq]
    · rw [IntegrableOn, ← Measure.prod_restrict] at hL'
      change Integrable _ (volume.restrict J)
      simpa only [hEq] using hL'.integral_prod_left
  rw [hPair.1] at hL
  refine ⟨hL.congr' ?_, hPair.2⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  have he : ∫ z in C, G t z = ∫ z, G t z := setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    by_cases hZ : z.re ∈ J
    · have h : z.im ∉ J := fun h => hz ⟨hZ,h⟩
      have hh : 1 < |z.im| := lt_of_not_ge (fun h' => h (abs_le.mp h'))
      simp [G, layerBump_deriv_zero hh]
    · have hh : 1 < |z.re| := lt_of_not_ge (fun h' => hZ (abs_le.mp h'))
      have he : F (stretchVertical t z) = 0 := by
        apply hFoff
        rw [stretchVertical_eq]
        exact hh
      simp [G, he])
  exact he.trans (layer_scale (show 0 < t from ht)).symm

end

section

open scoped Classical

private noncomputable def layerCut (t : ℝ) (z : ℂ) : ℝ := layerBump (z.im / t)

private theorem layerCut_smooth (t : ℝ) : ContDiff ℝ 2 (layerCut t) :=
  layerBump.contDiff.comp (Complex.imCLM.contDiff.div_const _)

private theorem variation_cut_product {W : ℂ → ℂ} (hW : Differentiable ℝ W) (t : ℝ) (z g : ℂ) :
    quadraticVariation (fderiv ℝ (fun y => layerCut t y • W y) z) g =
      layerCut t z * quadraticVariation (fderiv ℝ W z) g +
      (t⁻¹ * deriv layerBump (z.im / t)) *
        normalStress W (fun _ => g) z := by
  let A := fderiv ℝ W z
  let c := t⁻¹ * deriv layerBump (z.im / t)
  have hd : HasFDerivAt (layerCut t) (c • Complex.imCLM) z := by
    have h : HasDerivAt layerBump (deriv layerBump (z.im / t)) (z.im / t) :=
      ((layerBump.contDiff : ContDiff ℝ 1 layerBump).differentiable one_ne_zero (z.im / t)).hasDerivAt
    have hZ : HasFDerivAt (fun u : ℂ => u.im / t) (t⁻¹ • Complex.imCLM) z := by
      rw [show (fun u : ℂ => u.im / t) = ⇑(t⁻¹ • Complex.imCLM) by funext u; simp [div_eq_inv_mul]]
      exact (t⁻¹ • Complex.imCLM).hasFDerivAt
    have hh := h.comp_hasFDerivAt z hZ
    rw [smul_smul, mul_comm (deriv layerBump (z.im / t))] at hh
    exact hh
  have hD := (hd.smul (hW z).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => layerCut t y • W y) z = layerCut t z • A + (c • Complex.imCLM).smulRight (W z) at hD
  rw [hD, quadraticVariation_add, quadraticVariation_smul]
  congr 1
  have he : ⟪g, (c • Complex.imCLM).smulRight (W z) g⟫_ℝ =
      c * g.im * ⟪g, W z⟫_ℝ := by
    rw [smulRight_apply, real_inner_smul_right, smul_apply, smul_eq_mul, Complex.imCLM_apply]
  unfold quadraticVariation normalStress
  rw [realTrace_smulRight, he]
  simp only [smul_apply, Complex.imCLM_apply, smul_eq_mul]
  simp only [c]
  ring

private theorem real_axis_ae_off : ∀ᵐ z ∂(volume : Measure ℂ), z.im ≠ 0 := by
  let L : ℂ →ₗ[ℝ] ℝ := Complex.imCLM.toLinearMap
  have h : L.ker ≠ ⊤ := by
    intro he
    have hz : Complex.I ∈ L.ker := he.symm ▸ Submodule.mem_top
    simpa [L] using hz
  rw [ae_iff]
  have he : {z : ℂ | ¬z.im ≠ 0} = L.ker := by
    ext z
    simp [L, LinearMap.mem_ker]
  rw [he]
  exact Measure.addHaar_submodule (volume : Measure ℂ) L.ker h

private theorem cutoff_volume_tendsto_zero {J : ℂ → ℝ} (hJ : Integrable J) :
    Tendsto (fun t : ℝ => ∫ z, layerCut t z * J z) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  suffices h : Tendsto (fun t : ℝ => ∫ z, layerCut t z * J z) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ _ : ℂ, (0 : ℝ))) by simpa only [integral_zero] using h
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖J z‖) ?_ ?_ hJ.norm ?_
  · exact Eventually.of_forall fun t => (layerCut_smooth t).continuous.aestronglyMeasurable.mul hJ.aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    apply Eventually.of_forall
    intro z
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      unfold layerCut
      rw [Real.norm_of_nonneg layerBump.nonneg]
      exact layerBump.le_one)
  · filter_upwards [real_axis_ae_off] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 hz)] with t ht
    have hZ : 1 ≤ |z.im / t| := by
      rw [abs_div, abs_of_pos ht.1, le_div_iff₀ ht.1, one_mul]
      exact ht.2.le
    simp [layerCut, layerBump_zero hZ]

private noncomputable def baseFlux {K : Set ℂ} {U : ℂ → ℝ} (s : ℝ)
    (charts : ∀ x ∈ Ioo (-s) s, BaseChart K U x) (W : ℂ → ℂ) (x : ℝ) : ℝ :=
  if h : x ∈ Ioo (-s) s then -((W (x : ℂ)).im * (charts x h).normal ^ 2) else 0

private theorem layer_energy_limit {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) {c : ℂ}
    (hc : ‖c‖ < 1) (hci : 0 < c.im)
    (p : DirichletLimit (symmetricTriangle r c))
    {U : ℂ → ℝ} (hU : HarmonicOnNhd U (exterior (symmetricTriangle r c)))
    (ha : U =ᵐ[(volume : Measure ℂ)] p.value)
    {W : ℂ → ℂ} (hW : ContDiff ℝ 1 W) (hWS : tsupport W ⊆ unitDisk)
    (hWl : W =ᶠ[𝓝 ((-baseRadius r : ℝ) : ℂ)] 0) (hWr : W =ᶠ[𝓝 (baseRadius r : ℂ)] 0)
    (charts : ∀ x ∈ Ioo (-baseRadius r) (baseRadius r),
      BaseChart (symmetricTriangle r c) U x) :
    Tendsto (fun t : ℝ => energyVariation p (fun z => layerCut t z • W z)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x in Icc (-1 : ℝ) 1, baseFlux (baseRadius r) charts W x)) ∧
      IntegrableOn (baseFlux (baseRadius r) charts W) (Icc (-1 : ℝ) 1) := by
  let K := symmetricTriangle r c
  have hK : IsClosed K := (hypTriangle_compact _ _ _).isClosed
  let G := actualGradient K U
  let F := normalStress W G
  let A := fun z : ℂ => F z
  let B := fun z : ℂ => if h : z.re ∈ Ioo (-baseRadius r) (baseRadius r)
    then -((W (z.re : ℂ)).im * (charts z.re h).normal ^ 2) else F (z.re : ℂ)
  have hf := normalStress_measurable hW.continuous.measurable (actualGradient_measurable hK hU)
  have hfOff (z : ℂ) (hz : 1 < |z.re|) : F z = 0 := by
    have hn : z ∉ tsupport W := fun h =>
      ((hz.trans_le (Complex.abs_re_le_norm _)).not_gt) (mem_unitDisk.mp (hWS h))
    have hWz := (notMem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds
    simp [F, normalStress, hWz]
  have h := stress_limits hr hr₁ hc hci hU hW.continuous hWS hWl hWr charts
  obtain ⟨hT, hI⟩ := layer_integral_limit (A := A) (B := B) hf hfOff (fun x => (h x).1)
    (fun _ => rfl) (fun x => (h x).2.1) (fun x => by simpa only [B, Complex.ofReal_re] using (h x).2.2)
  have heq (x : ℝ) : B (x : ℂ) - A (x : ℂ) = baseFlux (baseRadius r) charts W x := by
    by_cases hx : x ∈ Ioo (-baseRadius r) (baseRadius r)
    · have hKx : (x : ℂ) ∈ K := ((charts x hx).half _ (Metric.mem_ball_self (charts x hx).radius_pos)).2.2 (by simp)
      have hEx : (x : ℂ) ∉ exterior K := fun hh => hh.2 hKx
      have hF₀ : F (x : ℂ) = 0 := by simp [F,G,normalStress,actualGradient,hEx]
      simp only [A, B, baseFlux, Complex.ofReal_re, dif_pos hx, hF₀, sub_zero]
    · simp only [A, B, baseFlux, Complex.ofReal_re, dif_neg hx, sub_self]
  simp_rw [heq] at hT hI
  refine ⟨?_, hI⟩
  let J := fun z => quadraticVariation (fderiv ℝ W z) (p.grad z)
  have hJ : Integrable J := energy_integrand_integrable p hW hWS
  have hJ₀ := cutoff_volume_tendsto_zero hJ
  have hJK : Tendsto (fun t : ℝ => (∫ z, layerCut t z * J z) + ∫ z, (t⁻¹ * deriv layerBump (z.im / t)) * F z)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Icc (-1 : ℝ) 1, baseFlux (baseRadius r) charts W x)) := by
    simpa only [zero_add] using hJ₀.add hT
  apply hJK.congr'
  apply Eventually.of_forall
  intro t
  let V := fun z => layerCut t z • W z
  let J' := fun z => quadraticVariation (fderiv ℝ V z) (p.grad z)
  let A' := fun z => layerCut t z * J z
  let B' := fun z => (t⁻¹ * deriv layerBump (z.im / t)) * F z
  have hV : ContDiff ℝ 1 V := ((layerCut_smooth t).of_le (by norm_num)).smul hW
  have hVS : tsupport V ⊆ unitDisk := (tsupport_scalar_mul_subset_right _ _).trans hWS
  have hJ' : Integrable J' := energy_integrand_integrable p hV hVS
  have hA' : Integrable A' := by
    apply hJ.norm.mono' ((layerCut_smooth t).continuous.aestronglyMeasurable.mul hJ.aestronglyMeasurable)
    apply Eventually.of_forall
    intro z
    change ‖layerCut t z * J z‖ ≤ ‖J z‖
    rw [norm_mul, layerCut, Real.norm_of_nonneg layerBump.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) layerBump.le_one
  have hAE : J' =ᵐ[(volume : Measure ℂ)] A' + B' := by
    filter_upwards [p.actualGradient_ae hK hU ha] with z hz
    change J' z = A' z + B' z
    simp only [J', V, A', J, B', F, normalStress, G]
    rw [hz]
    exact variation_cut_product (hW.differentiable one_ne_zero) t z (p.grad z)
  have hB' : Integrable B' := by
    apply (hJ'.sub hA').congr
    filter_upwards [hAE] with z hz
    change J' z = A' z + B' z at hz
    change J' z - A' z = B' z
    linarith
  change (∫ z, A' z) + (∫ z, B' z) = ∫ z, J' z
  rw [← integral_add' hA' hB']
  exact (integral_congr_ae hAE).symm

end

section

open scoped Classical

private noncomputable def baseVertexCut (a b : ℂ) (ρ : ℝ) : ℂ → ℝ :=
  vertexCut a ρ * vertexCut b ρ

private theorem baseVertexCut_smooth (a b : ℂ) (ρ : ℝ) : ContDiff ℝ 2 (baseVertexCut a b ρ) :=
  (vertexCut_smooth a ρ).mul (vertexCut_smooth b ρ)

private theorem baseVertexCut_range (a b : ℂ) (ρ : ℝ) (z : ℂ) : baseVertexCut a b ρ z ∈ Icc 0 1 := by
  have ha := vertexCut_range a ρ z
  have hb := vertexCut_range b ρ z
  exact ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩

private theorem fderiv_mul_norm_bound {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (hf₁ : ‖f z‖ ≤ 1) (hg₁ : ‖g z‖ ≤ 1) :
    ‖fderiv ℝ (fun w => f w * g w) z‖ ≤ ‖fderiv ℝ f z‖ + ‖fderiv ℝ g z‖ := by
  change ‖fderiv ℝ (f * g) z‖ ≤ _
  rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  refine (norm_add_le ..).trans ?_
  simp only [norm_smul]
  have h₁ := mul_le_of_le_one_left (norm_nonneg (fderiv ℝ f z)) hg₁
  have h₂ := mul_le_of_le_one_left (norm_nonneg (fderiv ℝ g z)) hf₁
  linarith

private theorem baseVertexCut_bound :
    ∃ B ≥ (0 : ℝ), ∀ a b z : ℂ, ∀ ρ > (0 : ℝ), ‖fderiv ℝ (baseVertexCut a b ρ) z‖ ≤ B / ρ := by
  obtain ⟨B,hB,hB'⟩ := vertexCut_deriv_bound
  refine ⟨2 * B, by positivity, fun a b z ρ hρ => ?_⟩
  have hn (v : ℂ) : ‖vertexCut v ρ z‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (vertexCut_range v ρ z).1]
    exact (vertexCut_range v ρ z).2
  have hf (v : ℂ) := (vertexCut_smooth v ρ).differentiable (by norm_num) z
  exact (fderiv_mul_norm_bound (hf a) (hf b) (hn a) (hn b)).trans
    ((add_le_add (hB' a z ρ hρ) (hB' b z ρ hρ)).trans_eq (by ring))

private theorem vertex_cut_variations_tendsto {K : Set ℂ} (p : DirichletLimit K)
    {V : ℂ → ℂ} (hV : ContDiff ℝ 1 V) (hVS : tsupport V ⊆ unitDisk)
    {a b : ℂ}
    (ha : Tendsto (fun ρ : ℝ => (∫ z in Metric.ball a ρ, ‖p.grad z‖ ^ 2) / ρ) (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (fun ρ : ℝ => (∫ z in Metric.ball b ρ, ‖p.grad z‖ ^ 2) / ρ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ρ : ℝ => energyVariation p (fun z => baseVertexCut a b ρ z • V z))
      (𝓝[>] (0 : ℝ)) (𝓝 (energyVariation p V)) := by
  obtain ⟨A,hA,hA'⟩ := global_fderiv_bound hV (compact_support_in_disk hVS)
  obtain ⟨B,hB,hB'⟩ := baseVertexCut_bound
  obtain ⟨D₀,hD₀⟩ := ((compact_support_in_disk hVS).image hV.continuous).isBounded.exists_norm_le
  let D := max 0 D₀
  have hD : 0 ≤ D := le_max_left ..
  have hDV (z : ℂ) : ‖V z‖ ≤ D := by
    by_cases hz : z ∈ tsupport V
    · exact (hD₀ _ (mem_image_of_mem V hz)).trans (le_max_right ..)
    · simpa only [(notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds, Pi.zero_apply, norm_zero] using hD
  let q := fun (v : ℂ) (ρ : ℝ) => (∫ z in Metric.ball v (3 * ρ), ‖p.grad z‖ ^ 2) / (3 * ρ)
  have hha : Tendsto (q a) (𝓝[>] (0 : ℝ)) (𝓝 0) := ha.comp (tendsto_from_above_mul (by norm_num))
  have hhb : Tendsto (q b) (𝓝[>] (0 : ℝ)) (𝓝 0) := hb.comp (tendsto_from_above_mul (by norm_num))
  have hLim : Tendsto (fun ρ : ℝ => (12 * (A + B * D)) * (q a ρ + q b ρ)) (𝓝[>] 0) (𝓝 0) :=
    by simpa only [zero_add, mul_zero] using (hha.add hhb).const_mul (12 * (A + B*D))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hLim
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
  let φ := baseVertexCut a b ρ
  let W := fun z => φ z • V z
  let E := fun z => (φ z - 1) • V z
  have hφ : ContDiff ℝ 1 φ := (baseVertexCut_smooth a b ρ).of_le (by norm_num)
  have hE : ContDiff ℝ 1 E := (hφ.sub contDiff_const).smul hV
  have hES : tsupport E ⊆ unitDisk := (tsupport_scalar_mul_subset_right _ _).trans hVS
  have heSum : W = V + E := by funext z; simp only [W,E,Pi.add_apply,sub_smul,one_smul]; abel
  rw [show (fun z => baseVertexCut a b ρ z • V z) = W from rfl, heSum,
    energyVariation_add p hV hE hVS hES, add_sub_cancel_left]
  have hEB (z : ℂ) : ‖fderiv ℝ E z‖ ≤ (A + B * D) / ρ := by
    have h := (((hφ.differentiable one_ne_zero z).hasFDerivAt.sub_const (1 : ℝ)).smul
      (hV.differentiable one_ne_zero z).hasFDerivAt).fderiv
    rw [show E = (fun x => φ x - (1 : ℝ)) • V from rfl, h]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul]
    have hProd : ‖(fderiv ℝ φ z).smulRight (V z)‖ ≤ ‖fderiv ℝ φ z‖ * ‖V z‖ := by
      apply opNorm_le_bound _ (by positivity)
      intro w
      rw [smulRight_apply, norm_smul]
      exact (mul_le_mul_of_nonneg_right ((fderiv ℝ φ z).le_opNorm w) (norm_nonneg _)).trans_eq (by ring)
    have hφ₁ : ‖(φ z - 1 : ℝ)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (baseVertexCut_range a b ρ z).2)]
      linarith [(baseVertexCut_range a b ρ z).1]
    have hAρ : A ≤ A / ρ := (le_div_iff₀ hρ.1).mpr
      (mul_le_of_le_one_right hA hρ.2.le)
    have ht := mul_le_mul (hB' a b z ρ hρ.1) (hDV z) (norm_nonneg _) (div_nonneg hB hρ.1.le)
    rw [add_div, mul_comm B D, mul_div_assoc]
    linarith [mul_le_of_le_one_left (norm_nonneg (fderiv ℝ V z)) hφ₁, hA' z, hAρ, hProd, ht]
  have hEZ (z : ℂ) (hz₁ : z ∉ Metric.ball a (3*ρ)) (hz₂ : z ∉ Metric.ball b (3*ρ)) : fderiv ℝ E z = 0 := by
    have he (v : ℂ) (hv : z ∉ Metric.ball v (3*ρ)) : vertexCut v ρ =ᶠ[𝓝 z] fun _ => 1 := by
      have hv' : 2*ρ < ‖z - v‖ := by
        have h : 3*ρ ≤ ‖z-v‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hv
        linarith [hρ.1]
      have hO : IsOpen {w : ℂ | 2*ρ < ‖w-v‖} := isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)
      filter_upwards [hO.mem_nhds hv'] with w hw
      exact vertexCut_eq_one hρ.1 (le_of_lt hw)
    have h : E =ᶠ[𝓝 z] (0 : ℂ → ℂ) := by
      filter_upwards [he a hz₁, he b hz₂] with w h₁ h₂
      simp [E,φ,baseVertexCut,h₁,h₂]
    rw [h.fderiv_eq]
    simp
  let f := fun z : ℂ => ‖p.grad z‖ ^ 2
  let Q := fun z : ℂ => quadraticVariation (fderiv ℝ E z) (p.grad z)
  have hI : Integrable f := gradientSpace_sq_integrable p.grad
  have hQi : Integrable Q := energy_integrand_integrable p hE hES
  let D' := 4 * ((A + B*D) / ρ)
  let f₁ := (Metric.ball a (3*ρ)).indicator f
  let f₂ := (Metric.ball b (3*ρ)).indicator f
  have hfi (v : ℂ) : Integrable ((Metric.ball v (3*ρ)).indicator f) := hI.indicator Metric.isOpen_ball.measurableSet
  have hF1 : Integrable f₁ := hfi a
  have hF2 : Integrable f₂ := hfi b
  have hpoint (z : ℂ) : ‖Q z‖ ≤ D' * (f₁ z + f₂ z) := by
    have hn : 0 ≤ D' :=
      mul_nonneg (by norm_num) (div_nonneg (add_nonneg hA (mul_nonneg hB hD)) hρ.1.le)
    have ht : ‖Q z‖ ≤ D' * f z :=
      (quadraticVariation_bound _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hEB z) (by norm_num)) (sq_nonneg _))
    have hf₁ : 0 ≤ f₁ z := indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hf₂ : 0 ≤ f₂ z := indicator_nonneg (fun _ _ => sq_nonneg _) _
    by_cases h₁ : z ∈ Metric.ball a (3*ρ)
    · have he : f₁ z = f z := indicator_of_mem h₁ _
      exact ht.trans (mul_le_mul_of_nonneg_left (by linarith) hn)
    by_cases h₂ : z ∈ Metric.ball b (3*ρ)
    · have he : f₂ z = f z := indicator_of_mem h₂ _
      exact ht.trans (mul_le_mul_of_nonneg_left (by linarith) hn)
    · have he : Q z = 0 := by simp [Q, hEZ z h₁ h₂, quadraticVariation, realTrace]
      rw [he, norm_zero]
      exact mul_nonneg hn (add_nonneg hf₁ hf₂)
  refine (norm_integral_le_integral_norm Q).trans ((integral_mono hQi.norm
      ((hF1.add hF2).const_mul _) hpoint).trans ?_)
  rw [integral_const_mul, integral_add' hF1 hF2]
  have h₁ (v : ℂ) : (∫ z, (Metric.ball v (3*ρ)).indicator f z) = q v ρ * (3*ρ) := by
    rw [integral_indicator Metric.isOpen_ball.measurableSet]
    exact (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hρ.1.ne')).symm
  rw [h₁ a, h₁ b]
  apply le_of_eq
  dsimp only [D']
  field_simp [hρ.1.ne']
  ring

end

private noncomputable def kleinRadial (z : ℂ) : ℝ :=
  (1 + Real.sqrt (1 - ‖z‖ ^ 2))⁻¹

private theorem klein_radial_eq (z : ℂ) : kleinToPoincare z = kleinRadial z • z := by
  simp only [kleinToPoincare, kleinRadial, Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

private theorem kleinRadial_contDiffAt {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℝ 1 kleinRadial z := by
  have hN : ContDiff ℝ 1 (fun z : ℂ => 1 - Complex.normSq z) :=
    contDiff_const.sub contDiff_normSq_complex
  have hp : 0 < 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    have h := (sq_lt_sq₀ (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 1)).2 hz
    linarith
  unfold kleinRadial
  simp_rw [← Complex.normSq_eq_norm_sq]
  exact (contDiffAt_const.add (hN.contDiffAt.sqrt hp.ne')).inv (by positivity)

private theorem klein_vertical_derivative {P : ℂ → ℂ} {x : ℝ} (hP : DifferentiableAt ℝ P (x := (x : ℂ)))
    (hE : P =ᶠ[𝓝 (x : ℂ)] kleinToPoincare) (hx : ‖(x : ℂ)‖ < 1) (v : ℂ) :
    (fderiv ℝ P (x : ℂ) v).im = kleinRadial (x : ℂ) * v.im := by
  let q : ℂ := x
  let F := fun z : ℂ => (P z).im
  let G := fun z : ℂ => kleinRadial z * z.im
  have hFG : F =ᶠ[𝓝 q] G := hE.mono fun z hz => by
    change (P z).im = _
    rw [hz, klein_radial_eq, Complex.smul_im, smul_eq_mul]
  have hF := (Complex.imCLM.hasFDerivAt.comp q hP.hasFDerivAt).fderiv
  change fderiv ℝ F q = Complex.imCLM.comp (fderiv ℝ P q) at hF
  have hG := (((kleinRadial_contDiffAt hx).differentiableAt one_ne_zero).hasFDerivAt.mul
    (Complex.imCLM.hasFDerivAt (x := q))).fderiv
  change fderiv ℝ G q = _ at hG
  have he := congrArg (fun A : ℂ →L[ℝ] ℝ => A v) (hF.symm.trans (hFG.fderiv_eq.trans hG))
  simpa [q] using he

private theorem TiltChart.tilt_im {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : 0 < c.im)
    (T : TiltChart r c) {x : ℝ} (hx : (x : ℂ) ∈ symmetricTriangle r c) :
    (tiltVelocity T.P T.χ c 0 (x : ℂ)).im = -x := by
  let k := poincareToKlein (x : ℂ)
  obtain ⟨w, hw, he⟩ := hx
  have hwL : ‖w‖ ≤ T.lowerRadius :=
    kleinHull_norm_le
      (by simpa only [Complex.ofReal_neg, norm_neg, norm_realCast hr.le] using T.base_small.le)
      (by simpa only [norm_realCast hr.le] using T.base_small.le) T.apex_small.le hw
  have hw₁ : ‖w‖ < 1 := hwL.trans_lt (T.lower_upper.trans T.upper_one)
  have hwk : k = w := by change poincareToKlein (x : ℂ) = w; rw [← he, klein_inverse_left hw₁]
  have hkL : ‖k‖ ≤ T.lowerRadius := hwk ▸ hwL
  have hk : ‖k‖ < T.upperRadius := hkL.trans_lt T.lower_upper
  have hk₁ : ‖k‖ < 1 := hk.trans T.upper_one
  have hkReal : k = (k.re : ℂ) := by unfold k; rw [poincareToKlein_real, Complex.ofReal_re]
  have hkIm : k.im = 0 := by rw [hkReal, Complex.ofReal_im]
  have hPk : kleinToPoincare k = (x : ℂ) := hwk ▸ he
  have hEq : T.P =ᶠ[𝓝 k] kleinToPoincare := by
    have hm : ∀ᶠ y in 𝓝 k, y ∈ Metric.ball (0 : ℂ) T.upperRadius :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball] using hk)
    exact hm.mono fun y hy => T.P_eq (Metric.ball_subset_closedBall hy)
  have hxL : (x : ℂ) ∈ Metric.closedBall 0 T.lowerRadius := by
    rw [← hPk, Metric.mem_closedBall, dist_zero_right, norm_kleinToPoincare]
    exact (div_le_self (norm_nonneg _) (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans hkL
  have hχ := T.χ_one hxL
  have hxCoord : kleinRadial k * k.re = x := by
    have h := congrArg Complex.re hPk
    rwa [klein_radial_eq, Complex.smul_re, smul_eq_mul, Complex.ofReal_re] at h
  let v := (k.re / c.im) • (k - c)
  have hv : v.im = -k.re := by
    unfold v
    rw [Complex.smul_im, smul_eq_mul, Complex.sub_im, hkIm, zero_sub, mul_neg, div_mul_cancel₀ _ hc.ne']
  have hd := klein_vertical_derivative (x := k.re)
    (by rw [← hkReal]; exact T.P_smooth.differentiable (by norm_num) k)
    (by rw [← hkReal]; exact hEq) (by rwa [← hkReal]) v
  rw [← hkReal] at hd
  unfold tiltVelocity
  change (T.χ (x : ℂ) • fderiv ℝ T.P k ((((k.re - 0) / c.im) : ℝ) • (k-c))).im = -x
  rw [hχ, one_smul, sub_zero]
  change (fderiv ℝ T.P k v).im = -x
  rw [hd, hv, mul_neg, hxCoord]


section

open scoped Classical

private theorem integral_pair_reflection {f : ℝ → ℝ} (hf : IntegrableOn f (Icc (-1 : ℝ) 1)) :
    IntegrableOn (fun x => f x + f (-x)) (Icc (0 : ℝ) 1) ∧
      (∫ x in Icc (-1 : ℝ) 1, f x) = ∫ x in Icc (0 : ℝ) 1, f x + f (-x) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.neg ℝ).toMeasurableEquiv
  have he : e ⁻¹' Icc (-1 : ℝ) 0 = Icc 0 1 := by
    ext x
    change -x ∈ Icc (-1 : ℝ) 0 ↔ x ∈ Icc 0 1
    simp only [mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hpres : MeasurePreserving e (volume : Measure ℝ) volume := by
    change MeasurePreserving (fun x : ℝ => -x) volume volume
    simpa only [zero_sub] using Measure.measurePreserving_sub_left (volume : Measure ℝ) 0
  have hf₀ := hf.mono_set (Icc_subset_Icc_right (by norm_num : (0 : ℝ) ≤ 1))
  have hf₁ := hf.mono_set (Icc_subset_Icc_left (by norm_num : (-1 : ℝ) ≤ 0))
  have hpm := hpres.restrict_preimage_emb e.measurableEmbedding (Icc (-1 : ℝ) 0)
  have hf' := (hpm.integrable_comp hf₀.aestronglyMeasurable).mpr hf₀
  rw [he] at hf'
  have hEq := hpres.setIntegral_preimage_emb e.measurableEmbedding f (Icc (-1 : ℝ) 0)
  rw [he] at hEq
  change IntegrableOn (fun x : ℝ => f (-x)) (Icc 0 1) at hf'
  change (∫ x in Icc (0 : ℝ) 1, f (-x)) = _ at hEq
  refine ⟨hf₁.add hf', ?_⟩
  rw [integral_add hf₁ hf', hEq,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num),
    ← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 0 by norm_num),
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), add_comm]
  have h' (u v : ℝ) (huv : u ≤ v) (hU : Icc u v ⊆ Icc (-1 : ℝ) 1) :
      IntervalIntegrable f volume u v := by
    rw [intervalIntegrable_iff, uIoc_of_le huv]
    exact hf.mono_set (Ioc_subset_Icc_self.trans hU)
  exact (intervalIntegral.integral_add_adjacent_intervals
    (h' (-1) 0 (by norm_num) (by intro x hx; exact ⟨hx.1, hx.2.trans (by norm_num)⟩))
    (h' 0 1 (by norm_num) (by intro x hx; exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hx.1, hx.2⟩))).symm

private theorem tilt_energy_negative {r : ℝ} (hr : 0 < r) {c : ℂ}
    (h : IsTriangle ((-r : ℝ) : ℂ) (r : ℂ) c) (hci : 0 < c.im) (hcr : 0 < c.re)
    (T : TiltChart r c) (p : DirichletLimit (symmetricTriangle r c)) :
    energyVariation p (tiltVelocity T.P T.χ c 0) < 0 := by
  let s := baseRadius r
  let a : ℂ := (-s : ℝ)
  let b : ℂ := s
  let K := symmetricTriangle r c
  let V := tiltVelocity T.P T.χ c 0
  have hV : ContDiff ℝ 1 V := tiltVelocity_smooth (T.P_smooth.of_le (by norm_num)) T.χ_smooth c 0
  have hVS : tsupport V ⊆ unitDisk := (tsupport_scalar_mul_subset T.χ _).trans T.χ_support
  have hr₁ : r < 1 := T.base_small.trans (T.lower_upper.trans T.upper_one)
  have hs := baseRadius_properties hr hr₁
  have hs₀ : 0 < s := hs.1
  have hs₁ : s < 1 := hs.2.1
  have hK := (hypTriangle_compact ((-r : ℝ) : ℂ) (r : ℂ) c).isClosed
  obtain ⟨U, hU, ha⟩ := p.harmonic_representative hK
  let Y := closedPotential K U
  have hYc : Continuous Y := p.closedPotential_continuous h hU ha
  have hYh : HarmonicOnNhd Y (exterior K) := closedPotential_harmonic hK hU
  have hYa : Y =ᵐ[(volume : Measure ℂ)] p.value := p.closedPotential_ae ha
  have hYR (z : ℂ) : Y z ∈ Icc 0 1 := p.closedPotential_range hK hU ha _
  have hYD (z : ℂ) (hz : z ∉ unitDisk) : Y z = 0 := by
    have hzK : z ∉ K := fun he => hz (hypTriangle_in_disk h.1 h.2.1 h.2.2.1 he)
    simp only [Y, closedPotential, if_neg hz, if_neg hzK]
  have hYK (z : ℂ) (hz : z ∈ K) : Y z = 1 := by simp [Y, closedPotential, hz]
  let chart := fun x (hx : x ∈ Ioo (-s) s) =>
    Classical.choice (p.base_chart hr hr₁ h.2.2.1 hci hYh hYa hx)
  have hRef := reflection_strict hr hr₁ h.2.2.1 hci hcr hYc hYh hYR hYD hYK
  have hNorm (x : ℝ) (hx : x ∈ Ioo (-s) s) : 0 ≤ (chart x hx).normal :=
    (chart x hx).positive_normal (fun z _ => (hYR z).2)
  have hNstrict (x : ℝ) (hx₀ : 0 < x) (hx : x ∈ Ioo (-s) s) :
      (chart x hx).normal ^ 2 < (chart (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).normal ^ 2 := by
    let hx' : -x ∈ Ioo (-s) s := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hh := (chart x hx).normal_comparison hx₀ (chart (-x) hx') hRef
    exact (sq_lt_sq₀ (hNorm x hx) (hNorm (-x) hx')).mpr hh
  let φ := baseVertexCut a b
  let W := fun ρ : ℝ => fun z => φ ρ z • V z
  let f := fun ρ => baseFlux s chart (W ρ)
  let F := fun ρ => fun x : ℝ => f ρ x + f ρ (-x)
  have hW (ρ : ℝ) : ContDiff ℝ 1 (W ρ) :=
    ((baseVertexCut_smooth a b ρ).of_le (by norm_num)).smul hV
  have hWS (ρ : ℝ) : tsupport (W ρ) ⊆ unitDisk := by
    exact (tsupport_scalar_mul_subset_right _ _).trans hVS
  have hFlux (ρ : ℝ) (hρ : 0 < ρ) :
      energyVariation p (W ρ) = ∫ x in Icc (-1 : ℝ) 1, f ρ x ∧
        IntegrableOn (f ρ) (Icc (-1 : ℝ) 1) := by
    have hWl : W ρ =ᶠ[𝓝 a] 0 := (vertexCut_zero_nhds hρ a).mono (fun z hz => by simp [W,φ,baseVertexCut,hz])
    have hWr : W ρ =ᶠ[𝓝 b] 0 := (vertexCut_zero_nhds hρ b).mono (fun z hz => by simp [W,φ,baseVertexCut,hz])
    obtain ⟨hlt, hI⟩ := layer_energy_limit hr hr₁ h.2.2.1 hci p hYh hYa (hW ρ) (hWS ρ)
      hWl hWr chart
    have he (t : ℝ) : energyVariation p (fun z => layerCut t z • W ρ z) = energyVariation p (W ρ) := by
      let ψ := fun z => (1 - layerCut t z) * φ ρ z
      let R := fun z => ψ z • V z
      let L := fun z => layerCut t z • W ρ z
      have hψ : ContDiff ℝ 2 ψ :=
        (contDiff_const.sub (layerCut_smooth t)).mul (baseVertexCut_smooth a b ρ)
      have hψ0 (x : ℝ) : ψ (x : ℂ) = 0 := by simp [ψ, layerCut, layerBump_one]
      have hR := T.residual_tangent hr hci p hψ hψ0
      have hRc : ContDiff ℝ 1 R := (hψ.of_le (by norm_num)).smul hV
      have hLc : ContDiff ℝ 1 L := ((layerCut_smooth t).of_le (by norm_num)).smul (hW ρ)
      have hRs : tsupport R ⊆ unitDisk := (tsupport_scalar_mul_subset_right ψ _).trans hVS
      have hLs : tsupport L ⊆ unitDisk := (tsupport_scalar_mul_subset_right (layerCut t) _).trans (hWS ρ)
      have hEq : W ρ = L + R := by
        funext z
        change φ ρ z • V z = layerCut t z • (φ ρ z • V z) + ((1 - layerCut t z) * φ ρ z) • V z
        rw [smul_smul, ← add_smul, sub_mul, one_mul, add_sub_cancel]
      change energyVariation p L = energyVariation p (W ρ)
      rw [hEq, energyVariation_add p hLc hRc hLs hRs, hR, add_zero]
    simp_rw [he] at hlt
    exact ⟨tendsto_nhds_unique tendsto_const_nhds hlt, hI⟩
  have hφ_sym (ρ x : ℝ) : φ ρ (-(x : ℂ)) = φ ρ (x : ℂ) := by
    change vertexCut a ρ (-(x : ℂ)) * vertexCut b ρ (-(x : ℂ)) =
      vertexCut a ρ (x : ℂ) * vertexCut b ρ (x : ℂ)
    rw [vertexCut_neg, vertexCut_neg, show -a = b by simp [a,b], show -b = a by simp [a,b]]
    exact mul_comm _ _
  have hf_pair (ρ x : ℝ) (hx : x ∈ Ioo (-s) s) :
      F ρ x = x * φ ρ (x : ℂ) * ((chart x hx).normal ^ 2 -
        (chart (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).normal ^ 2) := by
    have hx' : -x ∈ Ioo (-s) s := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hX (y : ℝ) (hy : y ∈ Ioo (-s) s) : (y : ℂ) ∈ K :=
      ((chart y hy).half _ (Metric.mem_ball_self (chart y hy).radius_pos)).2.mpr (by simp)
    have him (y : ℝ) (hy : y ∈ Ioo (-s) s) : (W ρ (y : ℂ)).im = -y * φ ρ (y : ℂ) := by
      change (φ ρ (y : ℂ) • V (y : ℂ)).im = _
      rw [Complex.smul_im, smul_eq_mul, T.tilt_im hr hci (hX y hy), mul_comm]
    simp only [F,f,baseFlux,dif_pos hx,dif_pos hx',him x hx,him (-x) hx']
    simp only [Complex.ofReal_neg, hφ_sym ρ]
    ring
  have hFle (ρ x : ℝ) (hx : 0 ≤ x) : F ρ x ≤ 0 := by
    by_cases hxs : x ∈ Ioo (-s) s
    · rw [hf_pair ρ x hxs]
      rcases hx.eq_or_lt with h | h
      · simp [← h]
      · exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hx (baseVertexCut_range _ _ _ _).1)
          (sub_nonpos.mpr (hNstrict x h hxs).le)
    · have hxs' : -x ∉ Ioo (-s) s := fun hx' => hxs ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
      simp only [F,f,baseFlux,dif_neg hxs,dif_neg hxs',add_zero,le_refl]
  let J := Icc (s/4) (s/2)
  have hJ : J ⊆ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨(by positivity : 0 ≤ s/4).trans hx.1, hx.2.trans (by linarith [hs₁])⟩
  let ρ₀ := s / 8
  have hρ₀ : 0 < ρ₀ := div_pos hs₀ (by norm_num)
  have hφone (ρ : ℝ) (hρ : 0 < ρ) (ht : ρ ≤ ρ₀) (x : ℝ) (hx : x ∈ J) : φ ρ (x : ℂ) = 1 := by
    have hf (v : ℂ) (hv : 2*ρ ≤ ‖(x : ℂ)-v‖) : vertexCut v ρ (x : ℂ) = 1 := vertexCut_eq_one hρ hv
    have h₂ : 2 * ρ ≤ s / 2 := by dsimp [ρ₀] at ht; linarith
    have ha' : 2 * ρ ≤ ‖(x : ℂ)-a‖ := by
      rw [show a = ((-s : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith [le_abs_self (x - -s), hx.1]
    have hb' : 2 * ρ ≤ ‖(x : ℂ)-b‖ := by
      rw [show b = (s : ℂ) from rfl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith [neg_le_abs (x - s), hx.2]
    simp [φ, baseVertexCut, hf a ha', hf b hb']
  have hEqJ (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ ρ₀) (x : ℝ) (hx : x ∈ J) : F ρ x = F ρ₀ x := by
    have hx' : x ∈ Ioo (-s) s := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hf_pair ρ x hx', hf_pair ρ₀ x hx',
      hφone ρ hρ hρ' x hx, hφone ρ₀ hρ₀ le_rfl x hx]
  have hFI (ρ : ℝ) (hρ : 0 < ρ) : IntegrableOn (F ρ) (Icc (0 : ℝ) 1) :=
    (integral_pair_reflection (hFlux ρ hρ).2).1
  let C := ∫ x in J, F ρ₀ x
  have hC : C < 0 := by
    have hfi := (hFI ρ₀ hρ₀).mono_set hJ
    have hxneg (x : ℝ) (hx : x ∈ J) : F ρ₀ x < 0 := by
      have hx' : x ∈ Ioo (-s) s := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx₀ : 0 < x := (by positivity : 0 < s/4).trans_le hx.1
      rw [hf_pair ρ₀ x hx', hφone ρ₀ hρ₀ le_rfl x hx, mul_one]
      exact mul_neg_of_pos_of_neg hx₀ (sub_neg.mpr (hNstrict x hx₀ hx'))
    have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict J] (fun x => -F ρ₀ x) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (neg_pos.mpr (hxneg x hx)).le
    have hm : 0 < (volume : Measure ℝ).restrict J (Function.support fun x => -F ρ₀ x) := by
      have hJm : 0 < (volume : Measure ℝ).restrict J J := by
        rw [Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact hJm.trans_le (measure_mono fun x hx => (neg_pos.mpr (hxneg x hx)).ne')
    have H := (integral_pos_iff_support_of_nonneg_ae hn hfi.neg).2 hm
    rw [integral_neg] at H
    exact neg_pos.mp H
  have hFlux_le : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), energyVariation p (W ρ) ≤ C := by
    filter_upwards [Ioc_mem_nhdsGT hρ₀] with ρ ht
    rw [(hFlux ρ ht.1).1, (integral_pair_reflection (hFlux ρ ht.1).2).2]
    change (∫ x in Icc (0 : ℝ) 1, F ρ x) ≤ ∫ x in J, F ρ₀ x
    rw [← setIntegral_congr_fun measurableSet_Icc (fun x hx => hEqJ ρ ht.1 ht.2 x hx)]
    have hN : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Icc (0 : ℝ) 1), 0 ≤ -F ρ x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact neg_nonneg.mpr (hFle ρ x hx.1)
    have hh := setIntegral_mono_set (hFI ρ ht.1).neg hN (Eventually.of_forall fun x hx => hJ hx)
    simp only [Pi.neg_apply, integral_neg, neg_le_neg_iff] at hh
    exact hh
  have hca := p.corner_energy h hU ha
  have hhrot := triangle_rotate_vertices ((-r : ℝ) : ℂ) (r : ℂ) c
  have hUb : HarmonicOnNhd U (exterior (hypTriangle (r : ℂ) c ((-r : ℝ) : ℂ))) := by
    rw [← hhrot]
    exact hU
  have hcb := (p.relabel hhrot).corner_energy (triangle_isTriangle_rotate h)
    hUb (by simpa only [DirichletLimit.relabel_value] using ha)
  rw [DirichletLimit.relabel_grad] at hcb
  have hA : kleinToPoincare ((-r : ℝ) : ℂ) = a := by
    rw [kleinToPoincare_real, neg_sq, neg_div, ← baseRadius]
  have hB : kleinToPoincare (r : ℂ) = b := kleinToPoincare_real _
  rw [hA] at hca
  rw [hB] at hcb
  have hlim := vertex_cut_variations_tendsto p hV hVS hca hcb
  exact (le_of_tendsto hlim hFlux_le).trans_lt hC

end

private theorem tilt_hull_mono {r : ℝ} (hr : 0 < r) {c : ℂ} {t m M : ℝ}
    (ht : 0 ≤ t) (hm : m ≤ M)
    (hl : 0 < c.im + t * (c.re - m)) (hq : 0 < c.im + t * (c.re - M))
    (hD : ∀ x ∈ Icc (-r) r, 0 < c.im - t * (x - c.re)) :
    convexHull ℝ {fanLeft r c t M,fanRight r c t M,c} ⊆
      convexHull ℝ {fanLeft r c t m,fanRight r c t m,c} := by
  intro z hz
  obtain ⟨x,hx,s,hs,he⟩ := (mem_tilted_hull_iff hr c t M hq hD).1 hz
  have hS : tiltedScale c t M x ≤ tiltedScale c t m x := by
    unfold tiltedScale
    apply div_le_div_of_nonneg_right _ (hD x hx).le
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hm c.re) ht) c.im
  exact (mem_tilted_hull_iff hr c t m hl hD).2 ⟨x,hx,s,⟨hs.1,hs.2.trans hS⟩,he⟩

private abbrev CapacityImprovement (K : Set ℂ) : Prop :=
  ∃ a b c : ℂ, IsTriangle a b c ∧ hypArea (hypTriangle a b c) = hypArea K ∧
    cap (hypTriangle a b c) < cap K

private theorem areaAtTilt_opposite_sign {r : ℝ} (hr : 0 < r) {c : ℂ}
    (hci : 0 < c.im) (T : TiltChart r c) {m : ℝ} (hm : m ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), m * (areaAtTilt r c m t - hypArea (symmetricTriangle r c)) < 0 := by
  have hR := T.lower_upper.trans T.upper_one
  obtain ⟨Q,hQ,hQ0,hQe⟩ := areaAtTilt_first_order hr T.base_small hR hci T.apex_small m
  have hI := (boundedKleinDensity_base_integral hr T.base_small hR).1
  have hneg : m * Q 0 < 0 := by
    rw [hQ0]
    nlinarith only [mul_pos (sq_pos_of_ne_zero hm) hI]
  have hloc : ∀ᶠ t : ℝ in 𝓝 0, m * Q t < 0 :=
    (continuous_const.mul hQ).continuousAt (Iio_mem_nhds hneg)
  filter_upwards [nhdsWithin_le_nhds hQe, nhdsWithin_le_nhds hloc, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with
    t he hq ht
  have hzero : areaAtTilt r c m 0 = hypArea (symmetricTriangle r c) := by
    rw [areaAtTilt, fanLeft_zero hci.ne', fanRight_zero hci.ne']
  rw [he, hzero, add_sub_cancel_left]
  simpa only [mul_left_comm m t] using mul_neg_of_pos_of_neg ht hq

private theorem continuousOn_areaAtTilt {r : ℝ} {c : ℂ} {t : ℝ} {J : Set ℝ}
    (hV : MapsTo (fun m => (fanLeft r c t m, fanRight r c t m, c)) J vertexDisk) :
    ContinuousOn (fun m => areaAtTilt r c m t) J := by
  have hc (x : ℝ) : Continuous (fun m => fanPoint c x (tiltedScale c t m x)) := by
    unfold fanPoint tiltedScale
    fun_prop
  have hv : Continuous (fun m => (fanLeft r c t m, fanRight r c t m, c)) :=
    (hc (-r)).prodMk ((hc r).prodMk continuous_const)
  change ContinuousOn ((fun q : ℂ × ℂ × ℂ => hypArea (hypTriangle q.1 q.2.1 q.2.2)) ∘
    fun m => (fanLeft r c t m, fanRight r c t m, c)) J
  exact continuousOn_area_triangles.comp hv.continuousOn hV

set_option maxHeartbeats 1100000 in
private theorem restore_area_between_tilts {r : ℝ} (hr : 0 < r) {c : ℂ}
    (h : IsTriangle ((-r : ℝ) : ℂ) (r : ℂ) c) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hVD : (fanLeft r c t (-ε),fanRight r c t (-ε),c) ∈ vertexDisk)
    (hN : 0 < c.im + t * (c.re - ε))
    (hD : ∀ x ∈ Icc (-r) r, 0 < c.im - t * (x-c.re))
    (hAl : areaAtTilt r c ε t < hypArea (symmetricTriangle r c))
    (hAr : hypArea (symmetricTriangle r c) < areaAtTilt r c (-ε) t)
    (hCap : cap (hypTriangle (fanLeft r c t (-ε)) (fanRight r c t (-ε)) c) <
      cap (symmetricTriangle r c)) :
    CapacityImprovement (symmetricTriangle r c) := by
  let A := hypArea (symmetricTriangle r c)
  let J := Icc (-ε) ε
  have hN' (m : ℝ) (hm : m ≤ ε) : 0 < c.im + t * (c.re - m) :=
    hN.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left hm c.re) ht.le) c.im)
  have hSub (m : ℝ) (hm : m ∈ J) :
      convexHull ℝ {fanLeft r c t m,fanRight r c t m,c} ⊆
        convexHull ℝ {fanLeft r c t (-ε),fanRight r c t (-ε),c} :=
    tilt_hull_mono hr ht.le hm.1 (hN' (-ε) (by linarith)) (hN' m hm.2) hD
  have hDl : ‖fanLeft r c t (-ε)‖ < 1 := by simpa [vertexDisk, Metric.mem_ball] using hVD.1
  have hDr : ‖fanRight r c t (-ε)‖ < 1 := by simpa [vertexDisk, Metric.mem_ball] using hVD.2.1
  have hV : MapsTo (fun m => (fanLeft r c t m, fanRight r c t m, c)) J vertexDisk := by
    intro m hm
    let S : Set ℂ := {fanLeft r c t m, fanRight r c t m, c}
    have hLeft : fanLeft r c t m ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hRight : fanRight r c t m ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hL := kleinHull_in_disk hDl hDr h.2.2.1 (hSub m hm hLeft)
    have hR := kleinHull_in_disk hDl hDr h.2.2.1 (hSub m hm hRight)
    simpa [vertexDisk, Metric.mem_ball] using And.intro hL (And.intro hR h.2.2.1)
  have hCont : ContinuousOn (fun m => areaAtTilt r c m t) J := continuousOn_areaAtTilt hV
  have hdom : A ∈ (fun m => areaAtTilt r c m t) '' J :=
    intermediate_value_Icc' (show -ε ≤ ε by linarith) hCont ⟨hAl.le,hAr.le⟩
  obtain ⟨m,hm,hEq⟩ := hdom
  let a' := fanLeft r c t m
  let b' := fanRight r c t m
  have hmD := hV hm
  have hm₁ : ‖a'‖ < 1 := by simpa [a',vertexDisk, Metric.mem_ball] using hmD.1
  have hm₂ : ‖b'‖ < 1 := by simpa [b',vertexDisk, Metric.mem_ball] using hmD.2.1
  have hAE : hypArea (hypTriangle a' b' c) = A := hEq
  have hNew : IsTriangle a' b' c :=
    triangle_of_area_pos hm₁ hm₂ h.2.2.1 (hAE.symm ▸ hypArea_triangle_pos h)
  have hi : hypTriangle a' b' c ⊆ hypTriangle (fanLeft r c t (-ε)) (fanRight r c t (-ε)) c :=
    image_mono (hSub m hm)
  exact ⟨a',b',c,hNew,hAE,(cap_mono_compact hi (hypTriangle_compact _ _ _)
    (hypTriangle_in_disk hDl hDr h.2.2.1)).trans_lt hCap⟩

set_option maxHeartbeats 800000 in
private theorem strict_better_normalized {r : ℝ} (hr : 0 < r) {c : ℂ}
    (h : IsTriangle ((-r : ℝ) : ℂ) (r : ℂ) c) (hci : 0 < c.im) (hcr : 0 < c.re) :
    CapacityImprovement (symmetricTriangle r c) := by
  have hr₁ : r < 1 := by
    simpa only [norm_realCast hr.le] using h.2.1
  obtain ⟨T⟩ := TiltChart.exists hr hr₁ h.2.2.1
  obtain ⟨p⟩ := dirichletLimit_exists (hypTriangle_compact _ _ _) (hypTriangle_in_disk h.1 h.2.1 h.2.2.1)
  have hNeg := tilt_energy_negative hr h hci hcr T p
  let V := fun m => tiltVelocity T.P T.χ c m
  let W := V 1 - V 0
  have hP : ContDiff ℝ 2 T.P := T.P_smooth.of_le (by norm_num)
  have hV (m : ℝ) : ContDiff ℝ 1 (V m) := tiltVelocity_smooth hP T.χ_smooth c m
  have hVS (m : ℝ) : tsupport (V m) ⊆ unitDisk :=
    (tsupport_scalar_mul_subset T.χ _).trans T.χ_support
  have hW : ContDiff ℝ 1 W := (hV 1).sub (hV 0)
  have hWS : tsupport W ⊆ unitDisk := by
    refine (show tsupport W ⊆ tsupport T.χ from closure_mono (fun z hz hzχ => ?_)).trans T.χ_support
    exact hz (by simp [W, V, tiltVelocity, hzχ])
  have hE (m : ℝ) : energyVariation p (V m) =
      energyVariation p (V 0) + m * energyVariation p W := by
    change energyVariation p (tiltVelocity T.P T.χ c m) = _
    rw [tiltVelocity_affine]
    have hS : tsupport (m • W) ⊆ unitDisk := by
      refine (show tsupport (m • W) ⊆ tsupport W from closure_mono
        (fun z hz h => hz (by simp [h]))).trans hWS
    change energyVariation p (V 0 + fun z => m • W z) = _
    rw [energyVariation_add p (hV 0) (hW.const_smul m) (hVS 0) hS]
    exact congrArg (energyVariation p (V 0) + ·)
      (energyVariation_smul p (hW.differentiable one_ne_zero) m)
  have hEcont : Continuous (fun m => energyVariation p (V m)) := by
    rw [funext hE]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hEe : ∀ᶠ m : ℝ in 𝓝 (0 : ℝ), energyVariation p (V m) < 0 :=
    hEcont.continuousAt (Iio_mem_nhds hNeg)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hEe
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hεE : energyVariation p (V (-ε)) < 0 := hδ' (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε]
    exact half_lt_self hδ)
  have hPR := T.P_eq.mono (Metric.closedBall_subset_closedBall T.lower_upper.le)
  obtain ⟨F,hF,hF0,hFS,hTime,hMap⟩ := tilt_deformation hr hci T.base_small T.apex_small
    (T.lower_upper.trans T.upper_one) hP hPR T.χ_smooth T.χ_support T.χ_one (-ε)
  have hImp := eventual_capacity_lt p hF hF0 hFS (hV (-ε)) (hVS (-ε)) hTime
    (nhdsWithin_le_nhds hMap) hεE
  have hHi := areaAtTilt_opposite_sign hr hci T (neg_ne_zero.mpr hε.ne')
  have hLo := areaAtTilt_opposite_sign hr hci T hε.ne'
  have hN : ∀ᶠ t in 𝓝 (0 : ℝ), (fanLeft r c t (-ε),fanRight r c t (-ε),c) ∈ vertexDisk := by
    filter_upwards [tilt_vertices_eventually_inside hr hr₁ hci.ne' (-ε)] with t ht
    simpa [vertexDisk, Metric.mem_ball] using And.intro ht.1 (And.intro ht.2 h.2.2.1)
  have H : ∀ᶠ t in 𝓝[>] (0 : ℝ), CapacityImprovement (symmetricTriangle r c) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), nhdsWithin_le_nhds hN,
      nhdsWithin_le_nhds (tilt_denominators hr hci ε), hLo, hHi, hImp] with t ht hVD hPos hlo hhi htC
    refine restore_area_between_tilts hr h ht hε hVD hPos.1 hPos.2 ?_ ?_ htC
    · by_contra! hn
      exact hlo.not_ge (mul_nonneg hε.le (sub_nonneg.mpr hn))
    · by_contra! hn
      exact hhi.not_ge (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hε.le) (sub_nonpos.mpr hn))
  obtain ⟨_, h⟩ := H.exists
  exact h


private theorem DiskIso.exists_symmetric_pair {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : a ≠ b) :
    ∃ f : DiskIso, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ f.map a = ((-r : ℝ) : ℂ) ∧ f.map b = (r : ℂ) := by
  obtain ⟨f,r,hr,hr₁,hfa,hfb⟩ := DiskIso.exists_normalized_pair ha hb hab
  let q := baseRadius r
  have hq := baseRadius_properties hr hr₁
  let m := baseRadius q
  have hm := baseRadius_properties hq.1 hq.2.1
  have hmC : ‖(m : ℂ)‖ < 1 := by
    rw [norm_realCast (show 0 ≤ m from hm.1.le)]
    exact hm.2.1
  have hrC : ‖(r : ℂ)‖ < 1 := by
    simpa only [norm_realCast hr.le] using hr₁
  have hqP : kleinToPoincare (r : ℂ) = (q : ℂ) := kleinToPoincare_real _
  have hPQ : poincareToKlein (m : ℂ) = (q : ℂ) := by rw [poincareToKlein_real, hm.2.2]
  have hPQneg : poincareToKlein ((-m : ℝ) : ℂ) = ((-q : ℝ) : ℂ) := by
    rw [poincareToKlein_real, neg_sq, mul_neg, neg_div, hm.2.2]
  let g := (DiskIso.translate (m : ℂ) hmC).comp f
  refine ⟨g,q,hq.1,hq.2.1,?_,?_⟩
  · change kleinMove (m : ℂ) (f.map a) = ((-q : ℝ) : ℂ)
    rw [hfa]
    have h := klein_move_commutes hmC (show ‖(0 : ℂ)‖ < 1 by simp)
    rw [show poincareToKlein 0 = 0 by simp [poincareToKlein],
      show diskMove (m : ℂ) 0 = ((-m : ℝ) : ℂ) by simp [diskMove], hPQneg] at h
    exact h.symm
  · change kleinMove (m : ℂ) (f.map b) = (q : ℂ)
    rw [hfb]
    have hmEq : diskMove (m : ℂ) (q : ℂ) = (m : ℂ) := by
      have hD : (1 : ℂ) - conj (m : ℂ) * (q : ℂ) ≠ 0 := diskMove_denom_ne hmC
        (by rw [norm_realCast (show 0 ≤ q from hq.1.le)]; exact hq.2.1)
      apply (div_eq_iff hD).2
      rw [Complex.conj_ofReal]
      have hh := (div_eq_iff (show 1 + m ^ 2 ≠ 0 by positivity)).1 hm.2.2
      exact_mod_cast (show q - m = m * (1 - m * q) by nlinarith only [hh])
    have h := klein_move_commutes hmC (kleinToPoincare_in_disk hrC)
    rw [klein_inverse_left hrC, hqP, hmEq, hPQ] at h
    exact h.symm

private noncomputable def mirrorIso : DiskIso :=
  (DiskIso.rotate (-1) (by simp)).comp DiskIso.reflect

private theorem mirrorIso_map (z : ℂ) : mirrorIso.map z = mirror z := by
  change -1 * conj z = mirror z
  rw [mirror_eq, neg_one_mul]

private theorem IsTriangle.base_apex_im_ne {r : ℝ} (hr : 0 < r) {c : ℂ}
    (h : IsTriangle ((-r : ℝ) : ℂ) (r : ℂ) c) : c.im ≠ 0 := by
  intro hci
  apply h.2.2.2
  apply (triangleLinear_det_zero_iff _ _ _).1
  rw [triangleLinear_det]
  simp [hci]

private theorem strict_better_symmetric_base {r : ℝ} (hr : 0 < r) {c : ℂ}
    (h : IsTriangle ((-r : ℝ) : ℂ) (r : ℂ) c) (hcr : c.re ≠ 0) :
    CapacityImprovement (symmetricTriangle r c) := by
  have hposY {d : ℂ} (h : IsTriangle ((-r : ℝ) : ℂ) (r : ℂ) d) (hdi : 0 < d.im) (hdr : d.re ≠ 0) :
      CapacityImprovement (symmetricTriangle r d) := by
    rcases lt_or_gt_of_ne hdr with hn | hp
    · let l : ℂ := (-r : ℝ)
      let q : ℂ := r
      let d' := mirror d
      have hl : mirrorIso.map l = q := by simp [mirrorIso_map, mirror_eq, l, q]
      have hq : mirrorIso.map q = l := by simp [mirrorIso_map, mirror_eq, l, q]
      have htri := mirrorIso.isTriangle h
      have hA := mirrorIso.area l q d h.1 h.2.1 h.2.2.1
      have hC := mirrorIso.cap_eq l q d h.1 h.2.1 h.2.2.1
      change IsTriangle (mirrorIso.map l) (mirrorIso.map q) (mirrorIso.map d) at htri
      rw [hl,hq,mirrorIso_map] at htri hA hC
      rw [← triangle_swap_first_second l q d'] at hA hC
      have ht : IsTriangle l q d' := by
        refine ⟨htri.2.1,htri.1,htri.2.2.1,?_⟩
        have he : ({l,q,d'} : Set ℂ) = {q,l,d'} := by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [he]
        exact htri.2.2.2
      obtain ⟨a',b',c',hh,ha,hc⟩ := strict_better_normalized hr ht hdi (neg_pos.mpr hn)
      exact ⟨a',b',c',hh,ha.trans hA,hc.trans_eq hC⟩
    · exact strict_better_normalized hr h hdi hp
  rcases lt_or_gt_of_ne (IsTriangle.base_apex_im_ne hr h) with hn | hp
  · let l : ℂ := (-r : ℝ)
    let q : ℂ := r
    have hl : DiskIso.reflect.map l = l := by simp [DiskIso.reflect,l]
    have hq : DiskIso.reflect.map q = q := by simp [DiskIso.reflect,q]
    have htri := DiskIso.reflect.isTriangle h
    change IsTriangle (DiskIso.reflect.map l) (DiskIso.reflect.map q) (DiskIso.reflect.map c) at htri
    have hA := DiskIso.reflect.area l q c h.1 h.2.1 h.2.2.1
    have hC := DiskIso.reflect.cap_eq l q c h.1 h.2.1 h.2.2.1
    rw [hl,hq] at htri hA hC
    obtain ⟨a',b',c',hh,ha,hc⟩ := hposY htri (by simpa [DiskIso.reflect] using neg_pos.mpr hn)
      (by simpa [DiskIso.reflect] using hcr)
    exact ⟨a',b',c',hh,ha.trans hA,hc.trans_eq hC⟩
  · exact hposY h hp hcr

private theorem minimizing_triangle_sides {a b c : ℂ} (h : IsTriangle a b c)
    (hm : ∀ x y z, IsTriangle x y z → hypArea (hypTriangle x y z) = hypArea (hypTriangle a b c) →
      cap (hypTriangle a b c) ≤ cap (hypTriangle x y z)) :
    delta (kleinToPoincare a) (kleinToPoincare c) =
      delta (kleinToPoincare b) (kleinToPoincare c) := by
  obtain ⟨f,r,hr,hr₁,ha,hb⟩ := DiskIso.exists_symmetric_pair h.1 h.2.1 (triangle_vertex_ne h)
  let d := f.map c
  have ht := f.isTriangle h
  rw [ha,hb] at ht
  have hA := f.area a b c h.1 h.2.1 h.2.2.1
  have hC := f.cap_eq a b c h.1 h.2.1 h.2.2.1
  rw [ha,hb] at hA hC
  have hd : d.re = 0 := by
    by_contra hn
    obtain ⟨a',b',c',h',hA',hC'⟩ := strict_better_symmetric_base hr ht hn
    exact ((hm a' b' c' h' (hA'.trans hA)).trans_lt (hC'.trans_eq hC)).false
  have hl : mirrorIso.map ((-r : ℝ) : ℂ) = (r : ℂ) := by simp [mirrorIso_map, mirror_eq]
  have hc : mirrorIso.map d = d := by
    rw [mirrorIso_map]
    exact Complex.ext (by simp [mirror,hd]) rfl
  have hδ := mirrorIso.delta_eq ((-r : ℝ) : ℂ) d ht.1 ht.2.2.1
  have hf₁ := f.delta_eq a c h.1 h.2.2.1
  have hf₂ := f.delta_eq b c h.2.1 h.2.2.1
  rw [ha] at hf₁
  rw [hb] at hf₂
  rw [hl,hc] at hδ
  exact hf₁.symm.trans (hδ.symm.trans hf₂)

private theorem minimizing_triangle_equilateral {a b c : ℂ} (h : IsTriangle a b c)
    (hm : ∀ x y z, IsTriangle x y z → hypArea (hypTriangle x y z) = hypArea (hypTriangle a b c) →
      cap (hypTriangle a b c) ≤ cap (hypTriangle x y z)) : IsEquilateral a b c := by
  have h₁ := minimizing_triangle_sides h hm
  have hAB := triangle_rotate_vertices a b c
  have h₂ := minimizing_triangle_sides (triangle_isTriangle_rotate h) (by simpa only [← hAB] using hm)
  unfold IsEquilateral
  rw [delta_symm (kleinToPoincare c) (kleinToPoincare a)]
  rw [delta_symm (kleinToPoincare b) (kleinToPoincare a),
    delta_symm (kleinToPoincare c) (kleinToPoincare a)] at h₂
  exact ⟨h₂.trans h₁,h₁.symm⟩

private theorem hyperbolic_triangle_capacity :
    ∀ a b c a' b' c' : ℂ, IsTriangle a b c → IsTriangle a' b' c' →
    IsEquilateral a' b' c' → hypArea (hypTriangle a' b' c') = hypArea (hypTriangle a b c) →
    cap (hypTriangle a' b' c') ≤ cap (hypTriangle a b c) := by
  intro a b c a' b' c' h h' he hArea
  obtain ⟨x,y,z,hxyz,hA,hM⟩ := capacity_fixed_area_minimum capacity_lowerSemicontinuous h
  have hEq := minimizing_triangle_equilateral hxyz (fun u v w hu hv => hM u v w hu (hv.trans hA))
  have hCap := equilateral_same_area_capacity h' hxyz he hEq (hArea.trans hA.symm)
  rw [hCap]
  exact hM a b c h rfl


end OMA.HyperbolicCapacity


theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09704.main :=
  OMA.HyperbolicCapacity.hyperbolic_triangle_capacity
